import ELK.Queries

/-! Panel faults. Each cell is a comparison on a fresh two-use uncalibrated
channel. A single incident can compromise an entire panel across all tests.
We count actual paths on fixed tapes, including repeated requests. -/
namespace ELK
namespace Plan
variable {I : Type}

def trace (t : I → Bool) : Plan I → List I
  | .answer _ => []
  | .ask i next => i :: (next (t i)).trace t

theorem trace_le (t : I → Bool) (p : Plan I) : (p.trace t).length ≤ p.depth := by
  induction p with
  | answer => exact Nat.le_refl _
  | ask i next ih =>
    simp only [trace, List.length_cons, depth]
    have h := ih (t i); cases t i <;> simp_all <;> omega

/-- Doubling queries is always sufficient for raw endpoints. -/
def expand : Plan I → Plan (I × Bool)
  | .answer z => .answer z
  | .ask i next => .ask (i,false) fun a => .ask (i,true) fun b => expand (next (a ^^ b))

theorem expand_depth (p : Plan I) : p.expand.depth = 2*p.depth := by
  induction p with
  | answer => rfl
  | ask i next ih => simp [expand,depth,ih]; omega

def parity (t : I × Bool → Bool) (i : I) := t (i,false) ^^ t (i,true)

theorem expand_spec (p : Plan I) (t : I × Bool → Bool) :
    p.expand.run t = p.run (parity t) ∧
    (p.expand.trace t).length = 2*(p.trace (parity t)).length := by
  induction p with
  | answer => exact ⟨rfl,rfl⟩
  | ask i next ih =>
    simp only [expand,run,trace,List.length_cons]
    refine ⟨(ih (parity t i)).1, ?_⟩
    have h := (ih (parity t i)).2; unfold parity at *; omega

/-- For the converse, a pending channel has one revealed endpoint, equal to
zero. Commit its parity on the second request, even when the endpoint repeats.
Already committed channels can safely be opened again in the simulation if
we remember their original orientation. Instead memoize their complete bits. -/
inductive Cell where
  | fresh | pending (first : Bool) | fixed (read : Bool → Bool)

variable [DecidableEq I]

def put (s : I → Cell) (i : I) (c : Cell) := fun j => if j = i then c else s j

def compress (s : I → Cell) : Plan (I × Bool) → Plan I
  | .answer z => .answer z
  | .ask (i,b) next => match s i with
    | .fresh => compress (put s i (.pending b)) (next false)
    | .pending a => .ask i fun z =>
      let f := fun x => (x ^^ a) && z
      compress (put s i (.fixed f)) (next (f b))
    | .fixed f => compress s (next (f b))

omit [DecidableEq I] in
def Ready (s : I → Cell) (t : I → Bool) (l : List I) := ∀ i, match s i with
  | .pending _ => i ∈ l
  | .fixed f => (f false ^^ f true) = t i
  | .fresh => True

omit [DecidableEq I] in
def Ext (s : I → Cell) (u : I × Bool → Bool) := ∀ i, match s i with
  | .pending a => u (i,a) = false
  | .fixed f => ∀ b, u (i,b) = f b
  | .fresh => True

private theorem revert_put {s : I → Cell} {i : I} {c : Cell} {u : I × Bool → Bool}
    (h : Ext (put s i c) u) (hi : match s i with
      | .pending a => u (i,a) = false | .fixed f => ∀ b, u (i,b) = f b | .fresh => True) : Ext s u := by
  intro j; by_cases e : j = i
  · subst j; exact hi
  · simpa [put,e] using h j

theorem compress_spec (p : Plan (I × Bool)) (t : I → Bool) (s : I → Cell) (l : List I)
    (h : Ready s t l) : ∃ u, parity u = t ∧ Ext s u ∧ p.run u = (compress s p).run t ∧
      2*((compress s p).trace t).length ≤ (p.trace u).length + l.length := by
  induction p generalizing s l with
  | answer z =>
    let u := fun (i,b) => match s i with
      | .fixed f => f b | .pending a => (b ^^ a) && t i | .fresh => b && t i
    refine ⟨u, ?_, ?_, rfl, Nat.zero_le _⟩
    · funext i; have hi := h i; cases e : s i with
      | fixed f => simpa [parity,u,e] using hi
      | pending a => cases a <;> simp [parity,u,e]
      | fresh => simp [parity,u,e]
    · intro i; cases e : s i <;> simp [u,e]
  | ask ib next ih =>
    obtain ⟨i,b⟩ := ib
    have hi := h i
    simp only [compress]
    cases e : s i with
    | fresh =>
      have hr : Ready (put s i (.pending b)) t (i::l) := by
        intro j; by_cases ej : j = i
        · simp [put,ej]
        · have hj := h j; cases es : s j <;> simp [put,ej,es] at hj ⊢ <;> simp_all
      obtain ⟨u,hu,hs,he,hl⟩ := ih false _ _ hr
      have ha : u (i,b) = false := by simpa [put] using hs i
      refine ⟨u,hu,revert_put hs (by rw [e];trivial),?_,?_⟩
      · simpa only [run,ha] using he
      · simp only [trace,ha,List.length_cons] at *; omega
    | fixed f =>
      obtain ⟨u,hu,hs,he,hl⟩ := ih (f b) _ _ h
      have ha := hs i; rw [e] at ha
      exact ⟨u,hu,hs,by simpa only [run,ha b] using he,
        by simp only [trace,ha b,List.length_cons]; omega⟩
    | pending a =>
      rw [e] at hi
      have hm : i ∈ l := hi
      let f := fun x => (x ^^ a) && t i
      have hr : Ready (put s i (.fixed f)) t (l.erase i) := by
        intro j; by_cases ej : j = i
        · cases a <;> simp [put,ej,f]
        · simpa [put,ej,List.mem_erase_of_ne ej] using h j
      obtain ⟨u,hu,hs,he,hl⟩ := ih (f b) _ _ hr
      have ha : ∀ x, u (i,x) = f x := by simpa [put] using hs i
      refine ⟨u,hu,revert_put hs (by simp [e,ha,f]),?_,?_⟩
      · simp only [run,ha,he]; rfl
      · rw [List.length_erase_of_mem hm] at hl
        have hn : l.length ≠ 0 := by intro eq; simp [List.length_eq_zero_iff.mp eq] at hm
        simp only [trace,ha,List.length_cons]; change 2 * (((compress (put s i (.fixed f)) (next (f b))).trace t).length + 1) ≤ _
        omega
end Plan

namespace Panels
variable {Q W : Type}
abbrev Cell (Q : Type) := Q × Nat
abbrev Tape (Q : Type) := Cell Q → Bool

def clean (v : Q → Bool) : Tape Q := fun i => v i.1

def Sparse (v : Q → Bool) (e : Nat) (t : Tape Q) :=
  ∃ l : List (Cell Q), l.length ≤ e ∧ ∀ i, i ∉ l → t i = clean v i

/-- At least 2r+1-e reliable panels in the first 2r+1. All errors in a
panel can be perfectly correlated, and no fault labels are public. -/
def Shared (v : Q → Bool) (r e : Nat) (t : Tape Q) :=
  ∃ g : List Nat, g.Nodup ∧ g ⊆ List.range (2*r+1) ∧ 2*r+1 ≤ g.length + e ∧
    ∀ j ∈ g, ∀ q, t (q,j) = v q

/-- Stop at a quorum, expel dissenters, retain silent and agreeing panels. -/
def poll (q : Q) (r : Nat) (k : Bool → List Nat → Plan (Cell Q)) :
    List Nat → List Nat → List Nat → Plan (Cell Q)
  | [], _, _ => .answer false
  | j::js, a, b => .ask (q,j) fun z =>
    if z then if b.length = r then k true (j::b ++ js) else poll q r k js a (j::b)
    else if a.length = r then k false (j::a ++ js) else poll q r k js (j::a) b

/-- `a` is the list of votes already agreeing with the ideal bit, `b` the
other votes. In particular every reliable panel is still in a or js. -/
private theorem poll_spec (t : Tape Q) (q : Q) (r : Nat) (z : Bool) (g : List Nat)
    (ok : ∀ j ∈ g, t (q,j) = z) (k : Bool → List Nat → Plan (Cell Q))
    (out : Bool) (budget : Nat)
    (next : ∀ l : List Nat, l.Nodup → g ⊆ l → l.length ≤ 2*r+1 →
      (k z l).run t = out ∧ ((k z l).trace t).length + g.length ≤ budget + l.length)
    (hg : g.Nodup) (big : r < g.length) (js a b : List Nat)
    (ha : a.length ≤ r) (hb : b.length ≤ r) (nd : (a ++ b ++ js).Nodup)
    (sub : g ⊆ a ++ js) (size : a.length + b.length + js.length ≤ 2*r+1) :
    let p := poll q r k js (if z then b else a) (if z then a else b)
    p.run t = out ∧ (p.trace t).length + g.length ≤ budget + (r+1) + js.length := by
  induction js generalizing a b with
  | nil => have h := hg.length_le_of_subset sub; simp at h; omega
  | cons j js ih =>
    simp only [List.length_cons] at size
    have nd₁ : (j::(a ++ b ++ js)).Nodup := by
      exact List.perm_middle.nodup_iff.mp nd
    by_cases he : t (q,j) = z
    · have sub' : g ⊆ (j::a) ++ js := by
        intro i hi; have h := sub hi; simp at h ⊢; exact or_left_comm.mp h
      have nd' : ((j::a) ++ b ++ js).Nodup := nd₁
      by_cases eq : a.length = r
      · have nd₂ : ((j::a) ++ js).Nodup := by
          rw [List.nodup_append] at nd' ⊢
          exact ⟨(List.nodup_append.mp nd'.1).1,nd'.2.1,
            fun i hi => nd'.2.2 i (List.mem_append_left _ hi)⟩
        have h := next _ nd₂ sub' (by simp; omega)
        cases z <;> simp [poll,Plan.run,Plan.trace,he,eq] at h ⊢ <;> exact ⟨h.1, by omega⟩
      · have h := ih (j::a) b (by simp;omega) hb nd' sub' (by simp;omega)
        cases z <;> simp [poll,Plan.run,Plan.trace,he,eq] at h ⊢ <;> exact ⟨h.1, by omega⟩
    · have nj : j ∉ g := fun h => he (ok j h)
      have sub' : g ⊆ a ++ js := by
        intro i hi; have h := sub hi; have ne : i ≠ j := fun e => nj (e ▸ hi)
        simpa [ne] using h
      have lt : b.length < r := by
        have h := hg.length_le_of_subset sub'; simp at h; omega
      have nd' : (a ++ (j::b) ++ js).Nodup := by
        rw [List.append_assoc, List.cons_append, List.perm_middle.nodup_iff, ← List.append_assoc]; exact nd₁
      have h := ih a (j::b) ha (by simp;omega) nd' sub' (by simp;omega)
      cases z <;> simp [poll,Plan.run,Plan.trace,he, Nat.ne_of_lt lt] at h ⊢ <;> exact ⟨h.1, by omega⟩

/-- The same panels are reused across arbitrary branches of a noiseless tree. -/
def lift (r : Nat) : Plan Q → List Nat → Plan (Cell Q)
  | .answer z, _ => .answer z
  | .ask q next, js => poll q r (fun z => lift r (next z)) js [] []

theorem simulate (p : Plan Q) (v : Q → Bool) (t : Tape Q) {e r : Nat}
    (le : e ≤ r) (h : Shared v r e t) :
    let a := lift r p (List.range (2*r+1))
    a.run t = p.run v ∧ (a.trace t).length ≤ (p.trace v).length * (r+1) + e := by
  obtain ⟨g,hg,hsub,hsize,hok⟩ := h
  have aux : ∀ l : List Nat, l.Nodup → g ⊆ l → l.length ≤ 2*r+1 →
      (lift r p l).run t = p.run v ∧ ((lift r p l).trace t).length + g.length ≤
        (p.trace v).length * (r+1) + l.length := by
    induction p with
    | answer => intro l _ hl _; simpa [lift,Plan.run,Plan.trace] using hg.length_le_of_subset hl
    | ask q next ih =>
      intro l hn hl hs
      simpa only [lift, Plan.run, Plan.trace, List.length_cons, Nat.succ_mul, ite_self,
        List.nil_append, List.length_nil, Nat.zero_add] using
        poll_spec t q r (v q) g (fun j hj => hok j hj q) (fun z => lift r (next z)) _ _
          (ih (v q)) hg (by omega) l [] [] (by simp) (by simp) (by simpa using hn)
          (by simpa using hl) (by simpa using hs)
  obtain ⟨ha,hb⟩ := aux _ List.nodup_range hsub (by simp)
  rw [List.length_range] at hb
  exact ⟨ha,by omega⟩

end Panels
end ELK
