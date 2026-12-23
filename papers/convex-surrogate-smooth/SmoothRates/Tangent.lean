import ConvexReports.Flats

/-!
# Tangent sketches for linear transfer

A linear regret bound forces *one* price map at a full-support law to distinguish
rays sampled at unrelated scales. There need not be a minimizer, even at the
center, and the domain need not be closed. The proof works on unnormalized laws.
-/

noncomputable section
open Set Module ConvexReports
namespace SmoothRates

variable {Y I A U E : Type*} [Fintype Y]
  {P : I → Vector Y} {Δ : I → A → ℝ} {ψ : U → A} {L : Loss Y U}
  {p x z : Vector Y} {B : Set A}

/-- Lower-bound excess risk against every lower bound of the conditional risk.
Taking the infimum gives the usual statement. -/
structure Transfer (P : I → Vector Y) (Δ : I → A → ℝ) (L : Loss Y U) (ψ : U → A)
    (c : ℝ) : Prop where
  pos : 0 < c
  finite : ∀ i, FiniteRisk L (P i)
  gap : ∀ i b, (∀ v, b ≤ risk L (P i) v) → ∀ u, b + c * Δ i (ψ u) ≤ risk L (P i) u

def Root (Δ : I → A → ℝ) (i : I) (a : A) := (Δ i a)^2

/-- Along direction `x`, every sufficiently small neighborhood of `p` contains
a promised law at which the scaled gap for every decision in `B` is positive
and bounded away from zero. The scale used here is inverse distance. -/
def Repeats (P : I → Vector Y) (Δ : I → A → ℝ) (p x : Vector Y) (B : Set A) :=
  ∃ m : ℝ, 0 < m ∧ ∀ M : ℝ, ∃ i w, M ≤ w ∧ 0 < w ∧ w • P i = w • p + x ∧
    ∀ a ∈ B, m ≤ w * Δ i a

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {σ : U → E}

namespace Tangent

variable (F : Flat σ L p)

def cost (x : Vector Y) (w : ℝ) (u : U) :=
  risk L (w • p + x) u - F.plane.value (w • p + x)

theorem expand (x : Vector Y) (w : ℝ) (u : U) :
    cost F x w u = w * (risk L p u - F.plane.value p) + risk L x u - F.plane.value x := by
  simp only [cost, risk_add, risk_smul, Panel.value, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]; ring

/-- A price-preserving change of ray costs at most a fixed shift in inverse
scale. This is pointwise in the report. -/
theorem compare (hp : ∀ y, 0 < p y) (h : F.plane.price x = F.plane.price z) (w : ℝ) :
    ∃ M : ℝ, ∀ v ≥ M, ∀ u, cost F x w u ≤ cost F z v u := by
  obtain ⟨d,_,hd⟩ := Supported.domination (q := x-z) (fun y => (hp y).le)
    (fun y he => ((hp y).ne' he).elim)
  refine ⟨w+d,fun v hv u => ?_⟩
  let q := (v • p + z) - (w • p + x)
  have hn (y : Y) : 0 ≤ q y := by
    have he := mul_le_mul_of_nonneg_right hv (hp y).le
    have hy := hd y
    simp only [q, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at *
    linarith
  have hz : F.plane.price q = 0 := by simp [q,F.balance,h]
  have hl := F.lower hn hz u
  have hsub (a b : Vector Y) : F.plane.value (a-b) = F.plane.value a - F.plane.value b := by
    simp [Panel.value,sub_mul,Finset.sum_sub_distrib]
  unfold q at hl; rw [risk_sub, hsub] at hl
  unfold cost; linarith

/-- Possible lower bounds on the scaled local cost, allowing any scale. -/
def levels (x : Vector Y) : Set ℝ := {b | ∃ w, ∀ u, b ≤ cost F x w u}

theorem hasLevel (hf : ∀ i, FiniteRisk L (P i)) (hr : Repeats P Δ p x B) :
    (levels F x).Nonempty := by
  obtain ⟨_,_,hr'⟩ := hr
  obtain ⟨i,w,_,hw,he,_⟩ := hr' 0
  obtain ⟨b,hb⟩ := hf i
  refine ⟨w*b - F.plane.value (w • p + x),w,fun u => ?_⟩
  apply sub_le_sub_right
  rw [← he,risk_smul]
  exact mul_le_mul_of_nonneg_left (hb (mem_range_self u)) hw.le

theorem bounded (hp : ∀ y, 0 < p y) (hop : (levels F (-x)).Nonempty) : BddAbove (levels F x) := by
  obtain ⟨a,w,hw⟩ := hop
  refine ⟨-a,?_⟩
  rintro b ⟨v,hv⟩
  by_contra! hn
  have h (u : U) : b+a ≤ (v+w) * (risk L p u - F.plane.value p) := by
    have h₁ := hv u
    have h₂ := hw u
    rw [expand] at h₁ h₂
    simp only [risk, Panel.value, Pi.neg_apply,neg_mul, Finset.sum_neg_distrib] at h₁ h₂ ⊢
    linarith
  have nonneg (u : U) (hp : ∀ y, 0 ≤ p y) := F.lower hp F.balance u
  have hpos : 0 < v+w ∨ v+w ≤ 0 := lt_or_ge _ _
  rcases hpos with hpos|hpos
  · obtain ⟨u,hu⟩ := F.contact ((b+a)/(v+w)) (div_pos (by linarith) hpos)
    have hm := (lt_div_iff₀' hpos).mp (show risk L p u - F.plane.value p < (b+a)/(v+w) by linarith)
    exact hm.not_ge (h u)
  · obtain ⟨u,hu⟩ := F.contact 1 one_pos
    have hpa := h u
    have hp : 0 ≤ risk L p u - F.plane.value p := by
      exact sub_nonneg.mpr (nonneg u (fun y => (hp y).le))
    linarith [mul_nonpos_of_nonpos_of_nonneg hpos hp]

variable {c : ℝ}

theorem rise (hp : ∀ y, 0 < p y) (h : F.plane.price x = F.plane.price z)
    (ht : Transfer P Δ L ψ c) (hr : Repeats P Δ p z B) :
    ∃ η : ℝ, 0 < η ∧ ∀ b ∈ levels F x, ∃ M : ℝ, ∀ v ≥ M, ∀ u, ψ u ∈ B →
      b + η ≤ cost F x v u := by
  obtain ⟨m,hm,hs⟩ := hr
  refine ⟨c*m, mul_pos ht.pos hm, ?_⟩
  rintro b ⟨w,hw⟩
  obtain ⟨N,hN⟩ := compare F hp h w
  obtain ⟨i,r,hr',hr,he,hg⟩ := hs N
  obtain ⟨M,hM⟩ := compare F hp h.symm r
  let d := F.plane.value (r • p + z)
  have eq (u : U) : cost F z r u = r * risk L (P i) u - d := by
    unfold cost d; rw [← he,risk_smul]
  have bound (u : U) : (b+d)/r ≤ risk L (P i) u := by
    have h₁ := (hw u).trans (hN r hr' u)
    rw [eq] at h₁
    exact (div_le_iff₀' hr).mpr (by linarith)
  refine ⟨M,fun v hv u hu => le_trans ?_ (hM v hv u)⟩
  rw [eq]
  have h₁ := mul_le_mul_of_nonneg_left (ht.gap i _ bound u) hr.le
  rw [mul_add,mul_div_cancel₀ _ hr.ne'] at h₁
  linarith [mul_le_mul_of_nonneg_left (hg (ψ u) hu) ht.pos.le]

/-- Two rays with the same price cannot require incompatible decisions, even
if the distances tested on them are completely unrelated. -/
theorem clash (hp : ∀ y, 0 < p y) (ht : Transfer P Δ L ψ c)
    (hx : Repeats P Δ p x B) (hn : Repeats P Δ p (-x) ∅)
    (hz : Repeats P Δ p z Bᶜ) : F.plane.price x ≠ F.plane.price z := by
  intro h
  obtain ⟨a,ha,h₁⟩ := rise F hp (x := x) rfl ht hx
  obtain ⟨b,hb,h₂⟩ := rise F hp h ht hz
  have he := hasLevel F ht.finite hx
  have hu := bounded F hp (hasLevel F ht.finite hn)
  obtain ⟨s,hs,hs'⟩ := exists_lt_of_lt_csSup he
    (show sSup (levels F x) - min a b < sSup (levels F x) by linarith [lt_min ha hb])
  obtain ⟨M,hM⟩ := h₁ s hs
  obtain ⟨N,hN⟩ := h₂ s hs
  have hinc : s + min a b ∈ levels F x := by
    refine ⟨max M N,fun u => ?_⟩
    by_cases he' : ψ u ∈ B
    · exact (add_le_add_right (min_le_left _ _) _).trans (hM _ (le_max_left _ _) u he')
    exact (add_le_add_right (min_le_right _ _) _).trans (hN _ (le_max_right _ _) u he')
  linarith [le_csSup hu hinc]

/-- A geometric rank test on arbitrary convex report domains. The center may be
omitted, provided its risk is bounded below. -/
theorem rank {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ E]
    {S : Set E} {K : Loss Y E} {φ : S → A}
    (hK : Domain.Sections S K) (hp : ∀ y, 0 < p y) (hf : FiniteRisk (Domain.within S K) p)
    (ht : Transfer P Δ (Domain.within S K) φ c) (T : V →ₗ[ℝ] Vector Y)
    (h : ∀ v : V, v ≠ 0 → ∃ x z B, T v = x-z ∧ Repeats P Δ p x B ∧
      Repeats P Δ p (-x) ∅ ∧ Repeats P Δ p z Bᶜ) : finrank ℝ V ≤ finrank ℝ E := by
  obtain ⟨D,hu,hb,ha⟩ := Domain.support hK hp hf
  let F : Flat (Subtype.val : S → E) (Domain.within S K) p := ⟨D,hu,hb,ha⟩
  have hinj : Function.Injective (D.price.comp T) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    obtain ⟨x,z,B,he,hx,hneg,hz⟩ := h v hn
    apply clash F hp ht hx hneg hz
    rw [LinearMap.comp_apply,he,map_sub,sub_eq_zero] at hv
    exact hv
  simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj

end Tangent
end SmoothRates
