import Approx.Law

/-!
# A necessary width bound for arbitrary convex surrogates

Every flat through an interior tie meets a pair of opposite boundary points
in each tangent direction it contains. A single decision must serve both
ends. Keep their two distances to the center distinct.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports.Approx
open Rewards

variable {A Y E : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : A → Vector Y →ₗ[ℝ] ℝ} {ε : ℝ}

/-- For a full experiment the central report may be a minimizing sequence.
Pairwise compatibility suffices for the two-end test. -/
theorem balance {Γ : Simplex Y → Set A} (hc : Via (laws Y) Γ E)
    (p : Simplex Y) (hp : ∀ y, 0 < p.val y) :
    ∃ H : Vector Y →ₗ[ℝ] Dual ℝ E, H p.val = 0 ∧ ∀ q r : Simplex Y,
      H q.val = 0 → H r.val = 0 → ∃ a, a ∈ Γ q ∧ a ∈ Γ r := by
  obtain ⟨S,L,ψ,hL,he⟩ := hc
  have hf : FiniteRisk (Domain.within S L) p.val :=
    he.elim (fun h => (h p).1.choose_spec.finiteRisk) (fun h => (h p).1)
  obtain ⟨D,hD,hz,hc⟩ := Domain.support hL hp hf
  let F : Flat (Subtype.val : S → E) (Domain.within S L) p.val := ⟨D,hD,hz,hc⟩
  refine ⟨D.price,hz,fun q r hq hr => ?_⟩
  have hs (q : Simplex Y) : Supported q.val p.val := fun y hy => ((hp y).ne' hy).elim
  rcases he with he|he
  · obtain ⟨u,hu⟩ := (he p).1
    have hm (q : Simplex Y) (h : D.price q.val = 0) : ψ u ∈ Γ q :=
      (he q).2 u (F.transfer p.property.1 p.property.1 q.property.1 (hs p) (hs q) hz h hu)
    exact ⟨ψ u,hm q hq,hm r hr⟩
  obtain ⟨a,ha⟩ := F.compatible p.property.1 (fun i => i.property.1) he {q,r}
    (fun i _ => hs i) (by simp [laws,show F.plane = D from rfl,hq,hr])
  exact ⟨a,ha q (by simp),ha r (by simp)⟩

/-- Interior tie need not be uniform. A shift by `x` is feasible after
multiplying the center by `s`. Compare with the other end at scale `t`. -/
theorem width_at (hc : Via (laws Y) (fun i => near R ε i.val) E)
    (p : Simplex Y) (hp : ∀ y, 0 < p.val y) (ht : tied R p.val) :
    ∃ H : Vector Y →ₗ[ℝ] Dual ℝ E, H p.val = 0 ∧
      ∀ x, H x = 0 → (∑ y, x y) = 0 → ∀ s t : ℝ, 0 < s → 0 < t →
      (∀ y, -(s * p.val y) ≤ x y) → (∀ y, x y ≤ t * p.val y) →
      ∀ a b, |R a x - R b x| ≤ (s+t) * ε := by
  obtain ⟨H,hH,h⟩ := balance hc p hp
  refine ⟨H,hH,fun x hx hsum s t hs ht' hlo hhi => ?_⟩
  have step (z : Vector Y) (hz : ∑ y, z y = 0) (s : ℝ) (hs : 0 < s)
      (hlo : ∀ y, -(s*p.val y) ≤ z y) : p.val + s⁻¹ • z ∈
      {q : Vector Y | (∀ y, 0 ≤ q y) ∧ (∑ y, q y) = 1} := by
    refine ⟨fun y => ?_,by simp [Finset.sum_add_distrib,← Finset.mul_sum,hz,p.property.2]⟩
    change 0 ≤ p.val y + s⁻¹ * z y
    rw [← div_eq_inv_mul,add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ hs,neg_mul,mul_comm]
    exact hlo y
  let q : Simplex Y := ⟨_,step x hsum s hs hlo⟩
  let r : Simplex Y := ⟨_,step (-x) (by simp [hsum]) t ht' (fun y => neg_le_neg (hhi y))⟩
  obtain ⟨c,hq,hr⟩ := h q r (by simp [q,hH,hx]) (by simp [r,hH,hx])
  have hedge (a : A) : R a x - R c x ≤ s * ε ∧ R c x - R a x ≤ t * ε := by
    have hu := hq a
    have hv := hr a
    simp only [q,r,map_add,map_neg,map_smul,smul_eq_mul,ht a c,add_sub_add_left_eq_sub,
      ← div_eq_inv_mul,← sub_div,div_le_iff₀ hs,div_le_iff₀ ht'] at hu hv
    constructor <;> linarith
  intro a b
  apply abs_sub_le_iff.mpr
  constructor <;> linarith [(hedge a).1,(hedge a).2,(hedge b).1,(hedge b).2]

variable [Nonempty Y]

def uniform (Y : Type*) [Fintype Y] [Nonempty Y] : Simplex Y := by
  have hn : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  exact ⟨fun _ => (Fintype.card Y : ℝ)⁻¹,fun _ => (inv_pos.mpr hn).le,by simp [hn.ne']⟩

theorem uniform_pos (y : Y) : 0 < (uniform Y).val y :=
  inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

theorem uniform_tie (ht : tied R (fun _ => 1)) : tied R (uniform Y).val := by
  have he : (uniform Y).val = (Fintype.card Y : ℝ)⁻¹ • (fun _ => 1 : Vector Y) := by
    ext y; simp [uniform]
  exact fun a b => by rw [he,map_smul,map_smul,ht a b]

/-- An oscillation inequality at the uniform center. -/
theorem width (hc : Via (laws Y) (fun i => near R ε i.val) E)
    (ht : tied R (fun _ => 1)) :
    ∃ H : Vector Y →ₗ[ℝ] Dual ℝ E,
      ∀ x, H x = 0 → (∑ y, x y) = 0 → ∀ s t : ℝ, 0 < s → 0 < t →
      (∀ y, -s ≤ x y) → (∀ y, x y ≤ t) →
      ∀ a b, |R a x - R b x| ≤ (s+t) * Fintype.card Y * ε := by
  have hn : (0:ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  obtain ⟨H,_,h⟩ := width_at hc (uniform Y) uniform_pos (uniform_tie ht)
  refine ⟨H,fun x hx hz s t hs ht hl hu => ?_⟩
  rw [add_mul]
  exact h x hx hz _ _ (mul_pos hs hn) (mul_pos ht hn)
    (fun y => by simpa [uniform,hn.ne'] using hl y)
    (fun y => by simpa [uniform,hn.ne'] using hu y)

/-- Maximizing and minimizing coordinates of a nonzero centered vector. -/
theorem extrema (x : Vector Y) (hs : ∑ y, x y = 0) (hx : x ≠ 0) :
    ∃ i j, 0 < x i ∧ x j < 0 ∧ (∀ y, x j ≤ x y) ∧ (∀ y, x y ≤ x i) := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image x Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image x Finset.univ_nonempty
  have h₁ (y) := hi y (Finset.mem_univ _)
  have h₂ (y) := hj y (Finset.mem_univ _)
  refine ⟨i,j,?_,?_,h₂,h₁⟩
  · by_contra! h
    exact hx (funext fun y => (Finset.sum_eq_zero_iff_of_nonpos
      (fun z _ => (h₁ z).trans h)).mp hs y (Finset.mem_univ _))
  · by_contra! h
    exact hx (funext fun y => (Finset.sum_eq_zero_iff_of_nonneg
      (fun z _ => h.trans (h₂ z))).mp hs y (Finset.mem_univ _))

end ConvexReports.Approx
