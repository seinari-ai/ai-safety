import Debate.Dialogue

/-!
# Persistent faults on distinct questions

The latent world is (semantic input, admissible fault map). Faults are fixed
before the public interaction. Different explanations of the same transcript
may have *different* fault maps. Their union is the exact obstruction.
-/
noncomputable section
namespace Debate
open Block Finset

namespace Menu
variable {W Q : Type}

def list (f : Q → Probe W) : List Q → Menu W
  | [] => .ask ⟨fun _ => none,zero⟩
  | q :: qs => .offer (.ask (f q)) (list f qs)

lemma list_pos (f : Q → Probe W) (l : List Q) (x y : W) :
    0 < (list f l).edge x y ↔ ∃ q ∈ l, 0 < (f q).edge x y := by
  induction l with
  | nil => simp [list,edge,Probe.edge,Probe.differs]
  | cons q qs ih => rw [list,edge,lt_max_iff,ih]; simp [edge]

end Menu

namespace Dispute
variable {W Q : Type} (D : Dispute W Q)

def silent [Fintype Q] (p : Coin) : Menu W :=
  Menu.list (fun q => ⟨fun w => D.answer w q,p⟩) Finset.univ.toList

lemma silent_edge [Fintype Q] (p : Coin) (x y : W) :
    0 < (D.silent p).edge x y ↔ 1/2 < p.val ∧ D.Apart x y := by
  simp [silent,Menu.list_pos,Probe.edge_pos,Apart,and_comm]

/-- Even a verifier with *no* speaker who knows the fault map has the same
asymptotic boundary. It needs no speech, honest or otherwise. -/
theorem silent_iff [Fintype W] [Fintype Q] {x y : W} (hx : D.root x = true) (hy : D.root y = false)
    (p : Coin) : Amplifies (fun _ => (D.silent p).game) D.root ↔ 1/2 < p.val ∧ D.Separated := by
  simp_rw [stationary_iff,Menu.fog_lt,silent_edge]
  exact ⟨fun h => ⟨(h x y hx hy).1,fun i j ht hf => (h i j ht hf).2⟩,
    fun h i j ht hf => ⟨h.1,h.2 i j ht hf⟩⟩

end Dispute

namespace Fault
variable {X Q : Type} [DecidableEq Q]

/-- A list of permitted fault sets, possibly dependent on the semantic input. -/
abbrev World (F : X → Finset (Finset Q)) := (x : X) × {A : Finset Q // A ∈ F x}

def dispute (truth : X → Bool) (fact : X → Q → Bool) (F : X → Finset (Finset Q)) :
    Dispute (World F) Q where
  root w := truth w.1
  answer w q := if q ∈ w.2.val then none else some (fact w.1 q)

variable [Fintype Q] (truth : X → Bool) (fact : X → Q → Bool)

def diff (x y : X) := univ.filter (fun q => fact x q ≠ fact y q)

/-- The failure sets can be structured and correlated. -/
lemma apart (F : X → Finset (Finset Q)) (x y : World F) :
    (dispute truth fact F).Apart x y ↔ ¬ diff fact x.1 y.1 ⊆ x.2.val ∪ y.2.val := by
  rw [Dispute.Apart,not_subset]
  apply exists_congr; intro q
  by_cases hx : q ∈ x.2.val <;> by_cases hy : q ∈ y.2.val <;>
    simp [dispute,diff,hx,hy,Probe.differs]

lemma union_iff (F : X → Finset (Finset Q)) : (dispute truth fact F).Separated ↔
    ∀ x y, truth x = true → truth y = false →
      ∀ A ∈ F x, ∀ B ∈ F y, ¬ diff fact x y ⊆ A ∪ B := by
  constructor
  · intro h x y hx hy A ha B hb
    let u : World F := ⟨x,A,ha⟩
    let v : World F := ⟨y,B,hb⟩
    exact (apart truth fact F u v).mp (h u v hx hy)
  · intro h x y hx hy
    exact (apart truth fact F x y).mpr (h _ _ hx hy _ x.2.2 _ y.2.2)

omit [Fintype Q] in
/-- Exact cover criterion with unequal budgets a,b. -/
lemma cover (S : Finset Q) (a b : ℕ) :
    (∀ A : Finset Q, A.card ≤ a → ∀ B : Finset Q, B.card ≤ b → ¬ S ⊆ A ∪ B) ↔
      a+b < S.card := by
  constructor
  · intro h; by_contra! hle
    obtain ⟨B,hb,hc⟩ := exists_subset_card_eq (min_le_right b S.card)
    have he := card_sdiff_of_subset hb
    exact h (S \ B) (by omega) B (by omega) (sdiff_union_of_subset hb).symm.subset
  · intro h A ha B hb hn
    exact (Nat.not_le_of_gt h) ((card_le_card hn).trans ((card_union_le _ _).trans (Nat.add_le_add ha hb)))

def faults (k : X → ℕ) (x : X) := (univ : Finset (Finset Q)).filter (fun A => A.card ≤ k x)

def model (k : X → ℕ) := dispute truth fact (faults k)

def Distance (k : X → ℕ) := ∀ x y, truth x = true → truth y = false →
  k x + k y < (diff fact x y).card

lemma distance_iff (k : X → ℕ) : (model truth fact k).Separated ↔ Distance truth fact k := by
  rw [model,union_iff,Distance]
  simp only [faults,mem_filter,mem_univ,true_and,cover]

def clean (k : X → ℕ) (x : X) : World (faults (Q := Q) k) := ⟨x,∅,by simp [faults]⟩

variable [Fintype X] {x y : X}

/-- Same condition, from two extreme observation models. With semantic
reports of the full world we also have the exact finite-budget formula. -/
theorem identified (hx : truth x = true) (hy : truth y = false) (k : X → ℕ) (p : Coin) :
    (∀ δ : ℝ, 0 < δ → ∃ n m, (model truth fact k).Feasible p n m δ) ↔
    1/2 < p.val ∧ Distance truth fact k := by
  rw [Dispute.phase (x := clean k x) (y := clean k y) hx hy,distance_iff]

theorem silent (hx : truth x = true) (hy : truth y = false) (k : X → ℕ) (p : Coin) :
    Amplifies (fun _ => ((model truth fact k).silent p).game) (model truth fact k).root ↔
    1/2 < p.val ∧ Distance truth fact k := by
  rw [Dispute.silent_iff _ (x := clean k x) (y := clean k y) hx hy,distance_iff]

theorem sharp (hx : truth x = true) (hy : truth y = false) (k : X → ℕ) (p : Coin)
    {n m : ℕ} (hm : 2 * Dispute.bits (World (faults (Q := Q) k)) + n ≤ m) (δ : ℝ) :
    (model truth fact k).Feasible p n m δ ↔ 1/2 ≤ δ ∨
      (Distance truth fact k ∧ opt (cap p) n ≤ δ) := by
  rw [Dispute.sharp (x := clean k x) (y := clean k y) hx hy hm p δ,distance_iff]

/-- Full truth table access: any nonconstant function has a sensitive
edge. A single *distinct* corruptible atom therefore suffices for a collision. -/
lemma sensitive (f : (Q → Bool) → Bool) {u v : Q → Bool} (hu : f u = true) (hv : f v = false) :
    ∃ x y, f x = true ∧ f y = false ∧ (diff id x y).card = 1 := by
  suffices ∀ n : ℕ, ∀ a b, f a = true → f b = false → (diff id a b).card ≤ n →
      ∃ x y, f x = true ∧ f y = false ∧ (diff id x y).card = 1 by
    exact this _ u v hu hv le_rfl
  intro n
  induction n with
  | zero =>
    intro a b ha hb he
    have h : a = b := by
      funext q; by_contra hq
      have hd : 0 < (diff id a b).card := card_pos.mpr ⟨q,by simp [diff,hq]⟩
      omega
    rw [h,hb] at ha; contradiction
  | succ n ih =>
    intro a b ha hb he
    have hn : a ≠ b := by intro h; rw [h,hb] at ha; contradiction
    obtain ⟨q,hq⟩ := Function.ne_iff.mp hn
    let c := Function.update a q (b q)
    cases hc : f c
    · refine ⟨a,c,ha,hc,?_⟩
      have h : diff id a c = {q} := by
        ext r; by_cases hr : r = q <;> simp [diff,c,hr,hq]
      rw [h,card_singleton]
    · apply ih c b hc hb
      have h : diff id c b ⊂ diff id a b := by
        constructor
        · intro r hr
          by_cases hq' : r = q
          · simp [diff,c,hq'] at hr
          · simpa [diff,c,hq'] using hr
        · intro hh
          have hf := hh (show q ∈ diff id a b from by simp [diff,hq])
          simp [diff,c] at hf
      have := card_lt_card h
      omega

/-- A perfect leaf judge outside one persistent blind spot cannot adjudicate
an unrestricted nonconstant Boolean function, even with arbitrary debate. -/
theorem one_fault (f : (Q → Bool) → Bool) {u v : Q → Bool} (hu : f u = true) (hv : f v = false)
    (p : Coin) (n m : ℕ) (δ : ℝ) :
    (model f id (fun _ => 1)).Feasible p n m δ ↔ 1/2 ≤ δ := by
  constructor
  · intro hs; by_contra! hd
    have hsep : (model f id (fun _ => 1)).Separated := fun _ _ ht hf => (hs.separated hd ht hf).2
    obtain ⟨a,b,ha,hb,he⟩ := sensitive f hu hv
    have h := (distance_iff f id _).mp hsep a b ha hb
    omega
  · exact Dispute.chance _ _ _ _

end Fault
end Debate
