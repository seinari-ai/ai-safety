import Std

/-!
Finite signed-incidence elimination. Each row is set equal to zero. `Odd` is a
syntactic witness: XOR input rows so that every vertex occurs evenly and the
constant occurs oddly. The solver returns an assignment or such a
witness. No basis, universe enumeration, or field oracle is supplied.
-/
namespace ELK

variable {V : Type}

inductive Row (V : Type) where
  | bit (b : Bool)
  | var (v : V)
  | add (r s : Row V)
  deriving Repr, DecidableEq

namespace Row

def eval (a : V → Bool) : Row V → Bool
  | .bit b => b
  | .var v => a v
  | .add r s => eval a r ^^ eval a s

def vars : Row V → List V
  | .bit _ => []
  | .var v => [v]
  | .add r s => vars r ++ vars s

variable [DecidableEq V]

def coeff (v : V) : Row V → Bool
  | .bit _ => false
  | .var w => decide (w = v)
  | .add r s => coeff v r ^^ coeff v s

theorem mem_vars (r : Row V) (v : V) (h : r.coeff v = true) : v ∈ r.vars := by
  induction r with
  | bit => simp [coeff] at h
  | var => simp [coeff] at h; simp [vars, h]
  | add r s hr hs =>
    simp only [vars, List.mem_append]
    by_cases e : r.coeff v = true
    · exact .inl (hr e)
    · exact .inr (hs (by simpa [coeff, Bool.not_eq_true _ ▸ e] using h))

def flip (a : V → Bool) (v : V) : V → Bool := fun w => if w = v then !a w else a w

private theorem interchange (a b c d : Bool) :
    ((a ^^ b) ^^ (c ^^ d)) = ((a ^^ c) ^^ (b ^^ d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

theorem eval_flip (a : V → Bool) (v : V) (r : Row V) :
    r.eval (flip a v) = (r.eval a ^^ r.coeff v) := by
  induction r with
  | bit => simp [eval, coeff]
  | var w => by_cases h : w = v <;> simp [eval, flip, coeff, h]
  | add r s hr hs => simp only [eval, coeff, hr, hs]; exact interchange ..

omit [DecidableEq V] in
private theorem agree (r : Row V) (a b : V → Bool)
    (h : ∀ v ∈ r.vars, a v = b v) : r.eval a = r.eval b := by
  induction r with
  | bit => rfl
  | var v => exact h v (by simp [vars])
  | add r s hr hs =>
    rw [eval, eval, hr (fun v hv => h v (List.mem_append_left _ hv)),
      hs (fun v hv => h v (List.mem_append_right _ hv))]

theorem constant (r : Row V) (hc : ∀ v, r.coeff v = false) (a b : V → Bool) :
    r.eval a = r.eval b := by
  suffices aux : ∀ vs : List V, (∀ v ∈ r.vars, v ∉ vs → a v = b v) → r.eval a = r.eval b by
    exact aux r.vars (fun _ h hn => False.elim (hn h))
  intro vs
  induction vs generalizing a with
  | nil => exact fun h => agree r a b (fun v hv => h v hv (by simp))
  | cons v vs ih =>
    intro h
    by_cases e : a v = b v
    · apply ih
      intro w hw hn
      by_cases eq : w = v
      · exact eq ▸ e
      · exact h w hw (by simp [eq, hn])
    · have he : r.eval (flip a v) = r.eval a := by simp [eval_flip, hc]
      rw [← he]
      apply ih
      intro w hw hn
      by_cases eq : w = v
      · subst w; simp [flip, Bool.eq_not_of_ne e]
      · simpa [flip, eq] using h w hw (by simp [eq, hn])

end Row

open Row

def Sat (rows : List (Row V)) (a : V → Bool) : Prop := ∀ r ∈ rows, r.eval a = false

inductive Derived (rows : List (Row V)) : Row V → Prop where
  | input {r} (h : r ∈ rows) : Derived rows r
  | sum {r s} (hr : Derived rows r) (hs : Derived rows s) : Derived rows (.add r s)

theorem Derived.sound {rows : List (Row V)} {r : Row V} (hd : Derived rows r)
    {a : V → Bool} (ha : Sat rows a) : r.eval a = false := by
  induction hd with
  | input h => exact ha _ h
  | sum _ _ hr hs => simp [eval, hr, hs]

theorem Derived.substRows {rs ss : List (Row V)} {r : Row V} (hd : Derived ss r)
    (h : ∀ s ∈ ss, Derived rs s) : Derived rs r := by
  induction hd with
  | input hs => exact h _ hs
  | sum _ _ hr hs => exact .sum hr hs

variable [DecidableEq V]

def Odd (rows : List (Row V)) : Prop :=
  ∃ r, Derived rows r ∧ r.eval (fun _ => false) = true ∧ ∀ v, r.coeff v = false

theorem Odd.no_solution {rows : List (Row V)} (ho : Odd rows) {a} (ha : Sat rows a) : False := by
  obtain ⟨r, hd, h, hc⟩ := ho
  rw [r.constant hc _ a, hd.sound ha] at h
  contradiction

namespace Elim

def clear (v : V) (p r : Row V) : Row V := if r.coeff v then .add r p else r

def repair (v : V) (p : Row V) (a : V → Bool) : V → Bool :=
  if p.eval a then flip a v else a

theorem restore (v : V) (p r : Row V) (a : V → Bool)
    (h : (clear v p r).eval a = false) : r.eval (repair v p a) = false := by
  cases he : r.coeff v <;> cases hp : p.eval a <;>
    simp [clear, he, eval, hp, repair, eval_flip] at h ⊢ <;> assumption

def run : List V → List (Row V) → Except (Row V) (V → Bool)
  | [], rows =>
    match rows.find? (fun r => r.eval (fun _ => false)) with
    | some r => .error r
    | none => .ok (fun _ => false)
  | v :: vs, rows =>
    match rows.find? (fun r => r.coeff v) with
    | none => run vs rows
    | some p => (run vs (rows.map (clear v p))).map (repair v p)

def Covers (vs : List V) (rows : List (Row V)) : Prop :=
  ∀ r ∈ rows, ∀ v, r.coeff v = true → v ∈ vs

private theorem smaller {v : V} {vs : List V} {rows : List (Row V)} {p : Row V}
    (h : Covers (v :: vs) rows) (hp : p ∈ rows) (hc : p.coeff v = true) :
    Covers vs (rows.map (clear v p)) := by
  intro s hs w hw
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hs
  apply Classical.byContradiction
  intro hn
  by_cases hwv : w = v
  · subst w; cases e : r.coeff v <;> simp [clear, e, coeff, hc] at hw
  · have zero : ∀ t ∈ rows, t.coeff w = false := by
      intro t ht
      exact Bool.not_eq_true _ ▸ fun he => (show w ∉ v :: vs by simp [hwv, hn]) (h t ht w he)
    cases e : r.coeff v <;> simp [clear, e, coeff, zero r hr, zero p hp] at hw

theorem spec (vs : List V) (rows : List (Row V)) (h : Covers vs rows) :
    match run vs rows with
    | .ok a => Sat rows a
    | .error r => Derived rows r ∧ r.eval (fun _ => false) = true ∧ ∀ v, r.coeff v = false := by
  induction vs generalizing rows with
  | nil =>
    rw [run]
    cases he : rows.find? (fun r => r.eval (fun _ => false)) with
    | none => exact fun r hr => Bool.not_eq_true _ ▸ List.find?_eq_none.mp he r hr
    | some r =>
      have hm := List.mem_of_find?_eq_some he
      exact ⟨.input hm, List.find?_some he,
        fun v => by cases e : r.coeff v; rfl; exact (List.not_mem_nil (h r hm v e)).elim⟩
  | cons v vs ih =>
    rw [run]
    cases hf : rows.find? (fun r => r.coeff v) with
    | none =>
      apply ih
      intro r hr w hw
      rcases List.mem_cons.mp (h r hr w hw) with h' | h'
      · subst w; exact (List.find?_eq_none.mp hf r hr hw).elim
      · exact h'
    | some p =>
      have hp := List.mem_of_find?_eq_some hf
      have hi := ih _ (smaller h hp (List.find?_some hf))
      cases hr : run vs (rows.map (clear v p)) with
      | error r =>
        rw [hr] at hi
        simp only [hr, Except.map]
        obtain ⟨hd, hb, hc⟩ := hi
        refine ⟨hd.substRows ?_, hb, hc⟩
        intro s hs
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        unfold clear
        split
        · exact .sum (.input ht) (.input hp)
        · exact .input ht
      | ok a =>
        rw [hr] at hi
        simp only [hr, Except.map]
        exact fun r hm => restore v p r a ((show Sat _ a from hi) _ (List.mem_map_of_mem hm))

end Elim

def certify (rows : List (Row V)) : Except (Row V) (V → Bool) :=
  Elim.run ((rows.flatMap Row.vars).eraseDups) rows

theorem certify_spec (rows : List (Row V)) :
    match certify rows with
    | .ok a => Sat rows a
    | .error r => Derived rows r ∧ r.eval (fun _ => false) = true ∧ ∀ v, r.coeff v = false := by
  apply Elim.spec
  intro r hr v hv
  simpa using (show v ∈ rows.flatMap Row.vars from List.mem_flatMap.mpr ⟨r, hr, r.mem_vars v hv⟩)

def solve (rows : List (Row V)) : Option (V → Bool) := (certify rows).toOption

theorem solve_some {rows : List (Row V)} {a} (h : solve rows = some a) : Sat rows a := by
  have hs := certify_spec rows
  unfold solve at h
  cases he : certify rows <;> rw [he] at hs h
  · contradiction
  · cases h; exact hs

theorem solve_none_iff (rows : List (Row V)) : solve rows = none ↔ Odd rows := by
  constructor
  · intro h
    have hs := certify_spec rows
    unfold solve at h
    cases he : certify rows <;> rw [he] at hs h
    · exact ⟨_, hs⟩
    · contradiction
  · intro h; cases he : solve rows with
    | none => rfl
    | some a => exact (h.no_solution (solve_some he)).elim

theorem odd_iff (rows : List (Row V)) : Odd rows ↔ ¬ ∃ a, Sat rows a := by
  refine ⟨fun ho ⟨_, ha⟩ => ho.no_solution ha, fun h => ?_⟩
  cases he : solve rows with
  | none => exact (solve_none_iff _).mp he
  | some a => exact (h ⟨a, solve_some he⟩).elim

theorem solve_iff (rows : List (Row V)) : (solve rows).isSome = true ↔ ∃ a, Sat rows a := by
  rw [← Option.ne_none_iff_isSome, Ne, solve_none_iff, odd_iff, Classical.not_not]

/-- Inspect the returned data without running elimination. A leaf may be a
whole input row, even if that row itself is an addition. -/
def derives (rows : List (Row V)) : Row V → Bool
  | .add a b => decide (.add a b ∈ rows) || (derives rows a && derives rows b)
  | r => decide (r ∈ rows)

theorem derives_iff (rows : List (Row V)) (r : Row V) : derives rows r = true ↔ Derived rows r := by
  constructor
  · induction r with
    | bit | var => intro h; exact .input (by simpa [derives] using h)
    | add a b ia ib =>
      simp only [derives,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true]
      exact fun h => h.elim Derived.input (fun e => .sum (ia e.1) (ib e.2))
  · intro h; induction h with
    | @input r h => cases r <;> simp [derives,h]
    | sum _ _ ia ib => simp [derives,ia,ib]

def check (rows : List (Row V)) (r : Row V) :=
  derives rows r && r.eval (fun _ => false) && r.vars.all (fun v => !r.coeff v)

theorem check_iff (rows : List (Row V)) (r : Row V) : check rows r = true ↔
    Derived rows r ∧ r.eval (fun _ => false) = true ∧ ∀ v, r.coeff v = false := by
  simp only [check,Bool.and_eq_true,derives_iff,List.all_eq_true,Bool.not_eq_true',and_assoc]
  refine ⟨fun ⟨hd,hb,hc⟩ => ⟨hd,hb,fun v => ?_⟩,fun ⟨hd,hb,hc⟩ => ⟨hd,hb,fun v _ => hc v⟩⟩
  cases e : r.coeff v with
  | false => rfl
  | true => exact e.symm.trans (hc v (r.mem_vars v e))

end ELK
