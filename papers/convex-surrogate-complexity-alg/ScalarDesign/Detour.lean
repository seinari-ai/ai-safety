import ScalarDesign.Order

/-!
Every code with a strict detour at excluded anchors realizes the matrix.
Covers both the scalar construction and the unconditional planar bound.
-/

open Set ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign.Faces

variable {A J U : Type*} {T : J → Triple A}

structure Code (T : J → Triple A) (U : Type*) where
  pt : A → U
  D : U → U → ℝ
  self : ∀ x, D x x = 0
  flip : ∀ x y, D x y = D y x
  tri : ∀ x y z, D x z ≤ D x y + D y z
  pos : ∀ x y, x ≠ y → 0 < D (pt x) (pt y)
  detour : ∀ j, D (pt (T j).x) (pt (T j).z) <
    D (pt (T j).x) (pt (T j).b) + D (pt (T j).b) (pt (T j).z)

namespace Code
variable (c : Code T U)

def loss (y : Atom A J) (u : U) := c.D (c.pt (owner T y)) u

theorem nonneg (x y : U) : 0 ≤ c.D x y := by
  linarith [c.self x,c.tri x y x,c.flip x y]

def decode (δ : ℝ) (u : U) : Option A :=
  if h : ∃ a, c.D (c.pt a) u < δ then some h.choose else none

theorem decoded {δ u a} (h : c.decode δ u = some a) : c.D (c.pt a) u < δ := by
  unfold decode at h
  split at h
  · next e => exact Option.some.inj h ▸ e.choose_spec
  contradiction

theorem near {δ u a} (hsep : ∀ x y, x ≠ y → 2 * δ ≤ c.D (c.pt x) (c.pt y))
    (h : c.D (c.pt a) u < δ) : c.decode δ u = some a := by
  have ex : ∃ x, c.D (c.pt x) u < δ := ⟨_,h⟩
  rw [decode,dif_pos ex]
  apply congrArg some
  by_contra hn
  linarith [hsep _ _ hn,ex.choose_spec,c.tri (c.pt ex.choose) u (c.pt a),c.flip u (c.pt a)]

theorem majority {δ : ℝ} (hd : 0 < δ)
    (hsep : ∀ x y, x ≠ y → 2 * δ ≤ c.D (c.pt x) (c.pt y))
    (x z : A) {p q : ℝ} (hq : 0 ≤ q) (hq' : q < p) :
    Gap (mix p q (c.D (c.pt x)) (c.D (c.pt z))) (c.decode δ) {some x} := by
  let R := mix p q (c.D (c.pt x)) (c.D (c.pt z))
  have hpq := sub_pos.mpr hq'
  have lower (u : U) : R (c.pt x) + (p-q) * c.D (c.pt x) u ≤ R u := by
    unfold R mix
    rw [c.self]
    have h := c.tri (c.pt z) u (c.pt x)
    rw [c.flip u (c.pt x)] at h
    linarith [mul_le_mul_of_nonneg_left h hq]
  refine Gap.of_excess (c.pt x) (fun v => ?_) (mul_pos hpq hd) (fun v hv => ?_)
  · exact (le_add_of_nonneg_right (mul_nonneg hpq.le (c.nonneg _ _))).trans (lower v)
  have he : δ ≤ c.D (c.pt x) v := le_of_not_gt fun hh => hv (c.near hsep hh)
  exact (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left he hpq.le)).trans (lower v)

theorem single {δ : ℝ} (hd : 0 < δ)
    (hsep : ∀ x y, x ≠ y → 2 * δ ≤ c.D (c.pt x) (c.pt y))
    (x : A) {p q : ℝ} (h : 0 < p+q) :
    Gap (mix p q (c.D (c.pt x)) (c.D (c.pt x))) (c.decode δ) {some x} := by
  have e : mix p q (c.D (c.pt x)) (c.D (c.pt x)) =
      mix (p+q) 0 (c.D (c.pt x)) (c.D (c.pt x)) := by ext; simp [mix,add_mul]
  rw [e]
  exact c.majority hd hsep x x le_rfl h

theorem midpoint {δ : ℝ} (hd : 0 < δ) (j : J)
    (hsep : 4 * δ ≤ c.D (c.pt (T j).x) (c.pt (T j).b) + c.D (c.pt (T j).b) (c.pt (T j).z)
      - c.D (c.pt (T j).x) (c.pt (T j).z)) {p : ℝ} (hp : 0 < p) :
    Gap (mix p p (c.D (c.pt (T j).x)) (c.D (c.pt (T j).z))) (c.decode δ)
      {a | a ≠ some (T j).b} := by
  let x := c.pt (T j).x
  let z := c.pt (T j).z
  let b := c.pt (T j).b
  change 4 * δ ≤ c.D x b + c.D b z - c.D x z at hsep
  refine Gap.of_excess x (fun v => ?_) (mul_pos hp hd) (fun v hv => ?_)
  · change p * c.D x x + p * c.D z x ≤ p * c.D x v + p * c.D z v
    rw [c.self]
    have ht := c.tri z v x
    rw [c.flip v x] at ht
    linarith [mul_le_mul_of_nonneg_left ht hp.le]
  have h : c.D b v < δ := c.decoded (by simpa using hv)
  have he : c.D x z + δ ≤ c.D x v + c.D z v := by
    linarith [c.tri x v b,c.tri b v z,c.flip v b,c.flip v z]
  change p * c.D x x + p * c.D z x + p * δ ≤ p * c.D x v + p * c.D z v
  rw [c.self,c.flip z x]
  linarith [mul_le_mul_of_nonneg_left he hp.le]

/-- A positive minimum on a finite range also handles an empty index set. -/
theorem margin {I : Type*} [Finite I] {g : I → ℝ} (h : ∀ i, 0 < g i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ g i := by
  obtain ⟨d,hd,he⟩ := (finite_range g).isCompact.exists_forall_le' continuous_id.continuousOn
    (a := (0 : ℝ)) (by rintro _ ⟨i,rfl⟩; exact h i)
  exact ⟨d,hd,fun i => he _ (mem_range_self i)⟩

theorem sound [Finite A] [Finite J] : ∃ f, Meets T c.loss f := by
  obtain ⟨a,ha,ha'⟩ := margin (fun s : {s : A × A // s.1 ≠ s.2} => c.pos _ _ s.property)
  obtain ⟨b,hb,hb'⟩ := margin (fun j => sub_pos.mpr (c.detour j))
  let δ := min (a/2) (b/4)
  have hd : 0 < δ := by unfold δ; positivity
  have sep (x y) (h : x ≠ y) : 2 * δ ≤ c.D (c.pt x) (c.pt y) := by
    have h' : a ≤ c.D (c.pt x) (c.pt y) := ha' ⟨(x,y),h⟩
    linarith [show δ ≤ a/2 from min_le_left _ _]
  refine ⟨c.decode δ,(meets_iff _ _ _).mpr ⟨fun x => ?_,fun j d p q _ _ hs =>
    c.single hd sep (endpt (T j) d) hs,fun j p q hp hq hs => ?_⟩⟩
  · have h := c.majority hd sep x x le_rfl zero_lt_one
    have e : mix 1 0 (c.D (c.pt x)) (c.D (c.pt x)) = c.D (c.pt x) := by ext; simp [mix]
    rw [e] at h
    exact h
  unfold mask
  split
  · next h => exact c.majority hd sep _ _ hq h
  next hn =>
    split
    · next h =>
      have swap (F G : U → ℝ) : mix p q F G = mix q p G F := by
        ext; simp [mix,add_comm]
      rw [swap]
      exact c.majority hd sep _ _ hp h
    next hn' =>
      have e := le_antisymm (not_lt.mp hn) (not_lt.mp hn')
      subst q
      exact c.midpoint hd j (by linarith [hb' j,show δ ≤ b/4 from min_le_right _ _])
        (by linarith)

end Code
end ScalarDesign.Faces
