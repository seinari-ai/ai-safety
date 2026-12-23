import SmoothRates.Fan

/-!
# Finite optimal-report lists turn ordinary calibration into a tangent test

No rate premise; the rates on the target rays can even vanish faster than
any power. The premise on the report list holds for every finite panel loss.
-/
noncomputable section
open Set Module Filter ConvexReports
namespace SmoothRates.Tangent
variable {E Y I A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Fintype Y] {P : I → Vector Y} {Γ : I → Set A} {B : Set A} {p x z : Vector Y}
  {L : Loss Y E} {ψ : E → A}

/-- Occurrence, without any lower bound on the size of a decision gap. -/
def Excludes (P : I → Vector Y) (Γ : I → Set A) (p x : Vector Y) (B : Set A) :=
  ∀ M : ℝ, ∃ i w, M ≤ w ∧ 0 < w ∧ w • P i = w • p + x ∧ ∀ a ∈ B, a ∉ Γ i

omit [Fintype Y] in
theorem excludes {Δ : I → A → ℝ} (h : Repeats P Δ p x B) :
    Excludes P (fun i => {a | Δ i a = 0}) p x B := by
  obtain ⟨m,hm,hr⟩ := h
  intro M
  obtain ⟨i,w,hM,hw,he,hh⟩ := hr M
  refine ⟨i,w,hM,hw,he,fun a ha hn => ?_⟩
  have hl := hh a ha
  rw [show Δ i a = 0 from hn,mul_zero] at hl
  exact hm.not_ge hl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem scaled_best {u : E} {i : I} {w : ℝ} (hw : 0 < w) (h : w • P i = w • p + x) :
    Best L (P i) u ↔ Best L (w • p + x) u := by
  rw [← h]; simp only [Best,risk_smul,mul_le_mul_iff_right₀ hw]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem chosen (hc : Calibrated P Γ L ψ) {i : I} {u : E} (h : Best L (P i) u) : ψ u ∈ Γ i := by
  obtain ⟨_,v,ε,hε,hh⟩ := hc i
  exact by_contra fun hn => (lt_add_of_pos_right _ hε).not_ge ((hh u hn).trans (h v))

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- A single report optimizes the center and some positive displacement. -/
theorem repeat_winner {S : Set E} (hs : S.Finite) (ho : ∀ i, ∃ u ∈ S, Best L (P i) u)
    (hc : Calibrated P Γ L ψ) (hx : Excludes P Γ p x B) :
    ∃ u, ∃ w : ℝ, Best L p u ∧ Best L (w • p + x) u ∧ ψ u ∉ B := by
  let := hs.fintype
  have hr : ∃ᶠ w : ℝ in atTop, ∃ u : S, Best L (w • p + x) u.val ∧ ψ u.val ∉ B := by
    rw [frequently_atTop]
    intro M
    obtain ⟨i,w,hM,hw,he,h⟩ := hx M
    obtain ⟨u,hu,hb⟩ := ho i
    exact ⟨w,hM,⟨u,hu⟩,(scaled_best hw he).mp hb,fun ht => h _ ht (chosen hc hb)⟩
  obtain ⟨u,hu⟩ := frequently_exists.mp hr
  obtain ⟨w,hw,h⟩ := hu.exists
  refine ⟨u,w,fun v => ?_,hw,h⟩
  by_contra! hn
  let a := risk L x v - risk L x u
  let b := risk L p u - risk L p v
  have hb : 0 < b := sub_pos.mpr hn
  obtain ⟨r,hr,ht,_⟩ := frequently_atTop.mp hu (a/b+1)
  have hh := ht v
  rw [risk_add,risk_add,risk_smul,risk_smul] at hh
  have hj := (div_lt_iff₀ hb).mp (show a/b < r by linarith)
  unfold a b at hj; linarith

/-- A recurrent optimizer at x must optimize z for all sufficiently large
inverse scales when their prices agree. -/
theorem persists (F : Flat id L p) (hp : ∀ y, 0 < p y) (h : F.plane.price x = F.plane.price z)
    {u : E} {w : ℝ} (hb : Best L p u) (hw : Best L (w • p + x) u) :
    ∃ M : ℝ, ∀ r ≥ M, Best L (r • p + z) u := by
  have hc : risk L p u = F.plane.value p := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (F.lower (fun y => (hp y).le) F.balance u)
    obtain ⟨v,hv⟩ := F.contact ε hε
    exact (hb v).trans hv.le
  obtain ⟨M,hM⟩ := compare F hp h w
  refine ⟨M,fun r hr v => ?_⟩
  obtain ⟨N,hN⟩ := compare F hp h.symm r
  have eq : cost F x N u = cost F x w u := by simp [expand,hc]
  have hh : cost F x w u ≤ cost F x w v := sub_le_sub_right (hw v) _
  exact (sub_le_sub_iff_right _).mp (((hN N le_rfl u).trans_eq eq).trans (hh.trans (hM r hr v)))

variable [FiniteDimensional ℝ E]

theorem list_rank {V : Type*} [AddCommGroup V] [Module ℝ V] (hL : ConvexLoss L)
    (hp : ∀ y, 0 < p y) (hf : FiniteRisk L p) (hc : Calibrated P Γ L ψ)
    {S : Set E} (hs : S.Finite) (ho : ∀ i, ∃ u ∈ S, Best L (P i) u) (T : V →ₗ[ℝ] Vector Y)
    (h : ∀ v : V, v ≠ 0 → ∃ x z B, T v = x-z ∧ Excludes P Γ p x B ∧ Excludes P Γ p z Bᶜ) :
    finrank ℝ V ≤ finrank ℝ E := by
  obtain ⟨F⟩ := flat_exists hL (fun y => (hp y).le) hf
  have hinj : Function.Injective (F.plane.price.comp T) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    by_contra hn
    obtain ⟨x,z,B,he,hx,hz⟩ := h v hn
    rw [LinearMap.comp_apply,he,map_sub,sub_eq_zero] at hv
    obtain ⟨u,w,hb,hw,ha⟩ := repeat_winner hs ho hc hx
    obtain ⟨M,hM⟩ := persists F hp hv hb hw
    obtain ⟨i,r,hr,hr',he',hh⟩ := hz M
    exact hh _ ha (chosen hc ((scaled_best hr' he').mpr (hM r hr)))
  simpa only [Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hinj

end SmoothRates.Tangent
