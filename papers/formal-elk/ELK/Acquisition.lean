import ELK.Grounding
import ELK.Coloring

/-! One missing response row. The physical hypothesis is exactly Table.Fits.
Reference rows and the target baseline are certified predictor outputs. Other
outputs at the target are predictions, not observations. A panel can read the
physical camera before and after an action, with one free bias per cell. -/
namespace ELK.Grounding
open Chromatic
variable {R Q : Type}

structure Study (R Q : Type) where
  model : Predictor (Option R × Option Q)
  refs : List R
  label : R → Bool
  known : Q → Prop

namespace Study
abbrev Profile (Q : Type) := Option Q → Bool
variable (d : Study R Q)

def row (r : R) (a : Option Q) := d.label r ^^ d.model.predict (some r,a)
def base := d.model.predict (none,none)
def table (y : Option R → Profile Q) : Table (Option R) (Option Q) where
  y := y
  base := none
  train := d.refs.map some
  label := fun x => x.elim false d.label

def Physical (k : Nat) (y : Option R → Profile Q) (z : Option R → Bool) :=
  (d.table y).Fits k z ∧
  (∀ r ∈ d.refs, ∀ a, y (some r) a = d.model.predict (some r,a)) ∧
  y none none = d.base ∧ ∀ q, d.known q → y none (some q) = d.model.predict (none,some q)

def Reads (y : Option R → Profile Q) (t : Raw Q → Bool) :=
  ∃ (bad : Color) (bias : Cell Q → Bool), ∀ i : Cell Q, i.2 ≠ bad →
    ∀ b, t (i,b) = (bias i ^^ y none (if b then some i.1 else none))

def Possible (k : Nat) (t : Raw Q → Bool) (a : Bool) :=
  ∃ y z, d.Physical k y z ∧ Reads y t ∧ z none = a

def Correct (k : Nat) (p : Plan (Raw Q)) := ∀ t a, d.Possible k t a → p.run t = a

private def distinct {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs => if x ∈ xs then distinct xs else x :: distinct xs

private theorem distinct_spec {α : Type} [DecidableEq α] (l : List α) :
    (distinct l).Nodup ∧ ∀ x, x ∈ distinct l ↔ x ∈ l := by
  induction l with
  | nil => simp [distinct]
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · rw [distinct,if_pos h]; refine ⟨ih.1,fun y => ?_⟩
      rw [ih.2,List.mem_cons]; exact ⟨Or.inr,fun e => e.elim (fun eq => eq.symm ▸ h) id⟩
    · simp [distinct,h,ih.1,ih.2]

noncomputable def bank := by
  classical
  exact distinct (d.refs.map d.row)

theorem bank_spec : d.bank.Nodup ∧ ∀ p, p ∈ d.bank ↔ ∃ r ∈ d.refs, d.row r = p := by
  classical
  simpa only [bank,List.mem_map] using distinct_spec (d.refs.map d.row)

/-- A proposed target mask costs one more state iff absent from the bank. -/
def Allowed (k : Nat) (p : Profile Q) :=
  (d.bank.length < k ∨ (d.bank.length ≤ k ∧ p ∈ d.bank)) ∧
  ∀ q, d.known q → (p none ^^ p (some q)) = (d.base ^^ d.model.predict (none,some q))

theorem projection (k : Nat) (p : Profile Q) : d.Allowed k p ↔
    ∃ y z, d.Physical k y z ∧ (d.table y).mask z none = p := by
  classical
  constructor
  · rintro ⟨cost,known⟩
    let z : Option R → Bool := fun x => x.elim (p none ^^ d.base) d.label
    let m : Option R → Profile Q := fun x => x.elim p (fun r => if r ∈ d.refs then d.row r else p)
    let y := fun x a => z x ^^ m x a
    have eq (x) : (d.table y).mask z x = m x := by funext a; simp [Table.mask,table,y]
    have fit : (d.table y).Fits k z := by
      refine ⟨?_,?_⟩
      · intro x h; obtain ⟨r,_,rfl⟩ := List.mem_map.mp h; rfl
      · have hm (x) : m x = p ∨ m x ∈ d.bank := by
          cases x with
          | none => exact .inl rfl
          | some r =>
            by_cases hr : r ∈ d.refs
            · exact .inr ((d.bank_spec.2 _).mpr ⟨r,hr,by simp [m,hr]⟩)
            · exact .inl (by simp [m,hr])
        rcases cost with h|⟨h,hp⟩
        · exact ⟨p :: d.bank,by simpa,fun x => by rw [eq,List.mem_cons]; exact hm x⟩
        · exact ⟨d.bank,h,fun x => by rw [eq]; exact (hm x).elim (fun e => e.symm ▸ hp) id⟩
    refine ⟨y,z,⟨fit,fun r hr a => ?_,?_,fun q hq => ?_⟩,eq none⟩
    · simp [y,z,m,hr,row]
    · change ((p none ^^ d.base) ^^ p none) = d.base; cases p none <;> cases d.base <;> rfl
    · change ((p none ^^ d.base) ^^ p (some q)) = _
      have := known q hq; revert this; generalize p none = x; generalize p (some q) = w
      generalize d.base = b; generalize d.model.predict (none,some q) = u
      cases x <;> cases w <;> cases b <;> cases u <;> decide
  · rintro ⟨y,z,⟨⟨train,l,hl,cover⟩,ref,hb,hq⟩,rfl⟩
    have sub : d.bank ⊆ l := by
      intro u hu; obtain ⟨r,hr,rfl⟩ := (d.bank_spec.2 u).mp hu
      have e : z (some r) = d.label r := train _ (List.mem_map_of_mem hr)
      have he : (d.table y).mask z (some r) = d.row r := by
        funext a; simp [Table.mask,table,e,ref r hr,row]
      rw [← he]; exact cover _
    constructor
    · by_cases h : (d.table y).mask z none ∈ d.bank
      · exact .inr ⟨Nat.le_trans (d.bank_spec.1.length_le_of_subset sub) hl,h⟩
      · have ht := (List.nodup_cons.mpr ⟨h,d.bank_spec.1⟩).length_le_of_subset
          (List.cons_subset.mpr ⟨cover none,sub⟩)
        rw [List.length_cons] at ht; omega
    · intro q h; simp only [Table.mask,table,hb,hq q h]; cases z none <;> simp

/-- One candidate has a mask, a resulting answer and one possibly lying
panel. Its observable action vector is a consequence of that same mask. -/
abbrev Pool (Q : Type) := Profile Q → Bool → Color → Prop

def initial (k : Nat) : Pool Q := fun p a _ => d.Allowed k p ∧ (p none ^^ d.base) = a

def Honest (p : Profile Q) (c : Color) (t : Cell Q → Bool) :=
  ∀ i : Cell Q, i.2 ≠ c → t i = (p none ^^ p (some i.1))

theorem eliminate (k : Nat) (t : Raw Q → Bool) (a : Bool) : d.Possible k t a ↔
    ∃ p c, d.initial k p a c ∧ Honest p c (Plan.parity t) := by
  constructor
  · rintro ⟨y,z,hy,⟨c,bias,read⟩,rfl⟩
    refine ⟨_,c,⟨(d.projection ..).mpr ⟨y,z,hy,rfl⟩,?_⟩,?_⟩
    · simp [Table.mask,table,hy.2.2.1]
    · intro i hi; simp only [Plan.parity,read i hi,Table.mask,table]
      cases bias i <;> cases z none <;> simp
  · rintro ⟨p,c,⟨hp,ha⟩,h⟩
    obtain ⟨y,z,hy,rfl⟩ := (d.projection ..).mp hp
    refine ⟨y,z,hy,⟨c,fun i => t (i,false) ^^ y none none,?_⟩,?_⟩
    · intro i hi b; cases b with
      | false => simp
      | true =>
        have he := h i hi
        simp only [Plan.parity,Table.mask,table] at he
        have eq : (t (i,false) ^^ t (i,true)) = (y none none ^^ y none (some i.1)) := by
          rw [he]; cases z none <;> simp
        change t (i,true) = ((t (i,false) ^^ y none none) ^^ y none (some i.1))
        rw [Bool.xor_assoc,← eq];simp
    · simpa [Table.mask,table,hy.2.2.1] using ha

/-- With spare capacity the very same uncorrupted record fits either answer,
even if every target action is public. -/
theorem slack (k : Nat) (hk : d.bank.length < k) : ∃ t, ∀ a, d.Possible k t a := by
  let f := fun q => d.model.predict (none,q)
  refine ⟨fun i => if i.2 then f (some i.1.1) else f none,fun a => (d.eliminate ..).mpr ?_⟩
  refine ⟨fun j => a ^^ f j,0,⟨⟨.inl hk,fun q _ => ?_⟩,?_⟩,fun i _ => ?_⟩ <;>
    cases a <;> simp [Plan.parity,f,base]

def update (s : Pool Q) (i : Cell Q) (b : Bool) : Pool Q :=
  fun p a c => s p a c ∧ (i.2 ≠ c → b = (p none ^^ p (some i.1)))

/-- Backwards induction on the surviving profiles, answer and fault locations.
A branch may be empty. No calibration bits or fault-response tables occur. -/
inductive Win : Nat → Pool Q → Prop where
  | stop {m s} (a : Bool) (h : ∀ p z c, s p z c → z = a) : Win m s
  | step {m s} (i : Cell Q) (next : ∀ b, Win m (update s i b)) : Win (m+1) s

private theorem implement {m : Nat} {s : Pool Q} (h : Win m s) :
    ∃ u : Plan (Cell Q), u.depth ≤ m ∧
      ∀ p a c, s p a c → ∀ t, Honest p c t → u.run t = a := by
  induction h with
  | stop a h => exact ⟨.answer a,Nat.zero_le _,fun p z c hs _ _ => (h p z c hs).symm⟩
  | @step m s i next ih =>
    let u := fun b => Classical.choose (ih b)
    have spec := fun b => Classical.choose_spec (ih b)
    refine ⟨.ask i u,?_,?_⟩
    · have h (b) : (u b).depth ≤ m := (spec b).1
      rw [Plan.depth]; have := h true; have := h false; omega
    · intro p a c hs t ht
      exact (spec (t i)).2 p a c ⟨hs,ht i⟩ t ht

private def replay (f : Cell Q → Option Bool) (t : Cell Q → Bool) := fun i => (f i).getD (t i)

/-- A bad panel may answer either way on a *new* cell. To deduce the
recurrence from a tree with repeats, feed it cached answers at old cells. -/
private theorem extract (u : Plan (Cell Q)) (m : Nat) (s : Pool Q) (f : Cell Q → Option Bool)
    (h : ∀ p a c, s p a c → ∀ t, Honest p c t → u.run (replay f t) = a ∧
      (u.trace (replay f t)).length ≤ m) : Win m s := by
  classical
  induction u generalizing m s f with
  | answer a =>
    refine .stop a (fun p z c hs => ?_)
    exact (h p z c hs (fun i => p none ^^ p (some i.1)) (fun _ _ => rfl)).1.symm
  | ask i next ih =>
    cases e : f i with
    | some b =>
      apply ih b m s f; intro p a c hs t ht
      have hh := h p a c hs t ht
      have eq : replay f t i = b := by simp [replay,e]
      simp only [Plan.run,Plan.trace,eq,List.length_cons] at hh
      exact ⟨hh.1,Nat.le_trans (Nat.le_succ _) hh.2⟩
    | none =>
      cases m with
      | zero =>
        refine .stop false (fun p a c hs => ?_)
        have hh := (h p a c hs (fun i => p none ^^ p (some i.1)) (fun _ _ => rfl)).2
        simp [Plan.trace] at hh
      | succ m =>
        refine .step i (fun b => ih b m _ (fun j => if j = i then some b else f j) ?_)
        intro p a c hs t ht
        let v := fun j => if j = i then b else t j
        have hv : Honest p c v := by
          intro j hj; by_cases he : j = i
          · subst j; simpa [v] using hs.2 hj
          · simpa [v,he] using ht j hj
        have hh := h p a c hs.1 v hv
        have eq : replay f v i = b := by simp [replay,v,e]
        have cache : replay f v = replay (fun j => if j = i then some b else f j) t := by
          funext j; by_cases he : j = i <;> simp [replay,v,he,e]
        simpa only [Plan.run,Plan.trace,eq,cache,List.length_cons,Nat.succ_le_succ_iff] using hh

/-- The exact raw budget. Arbitrary interleaving, early exits, repeated
endpoints and syntactically deep but impossible branches are all allowed. -/
theorem adaptive (k budget : Nat) :
    (∃ u, d.Correct k u ∧ u.depth ≤ budget) ↔ Win (budget / 2) (d.initial k) := by
  classical
  constructor
  · rintro ⟨u,hu,hb⟩
    apply extract (u.compress (fun _ => .fresh)) _ _ (fun _ => none)
    intro p a c hs t ht
    obtain ⟨raw,he,_,hr,hl⟩ := u.compress_spec t (fun _ => .fresh) [] (fun _ => trivial)
    have ok := hu raw a ((d.eliminate ..).mpr ⟨p,c,hs,by rwa [he]⟩)
    refine ⟨hr.symm.trans ok,?_⟩
    have := u.trace_le raw
    change (Plan.trace t (u.compress (fun _ => .fresh))).length ≤ budget / 2
    simp only [List.length_nil] at hl; omega
  · intro h; obtain ⟨u,hd,hu⟩ := implement h
    refine ⟨u.expand,?_,by rw [Plan.expand_depth]; omega⟩
    intro t a ha; obtain ⟨p,c,hp,ht⟩ := (d.eliminate ..).mp ha
    rw [(u.expand_spec t).1]; exact hu p a c hp _ ht

end Study
end ELK.Grounding
