import SmoothRates.Bump

/-! # Exact additive law for strict convexity under linear transfer -/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates
variable {E Y A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {L : Loss Y E}
  [Fintype Y] {ψ : E → A} {Δ : Law Y → A → ℝ} {c : ℝ}

namespace Bump

def lift (L : Loss Y E) : Loss Y (Space E) := fun y z => L y z.fst + bump z

omit [InnerProductSpace ℝ E] [Fintype Y] in
theorem dim [NormedSpace ℝ E] [FiniteDimensional ℝ E] : finrank ℝ (Space E) = finrank ℝ E + 1 := by
  rw [(WithLp.linearEquiv 2 ℝ (E × ℝ)).finrank_eq,finrank_prod,finrank_self]

omit [Fintype Y] in
theorem lift_strict (hc : ConvexLoss L) (y : Y) : StrictConvexOn ℝ univ (lift L y) :=
  ((hc y).comp_linearMap (WithLp.fstₗ 2 ℝ E ℝ)).add_strictConvexOn bump_strict

omit [InnerProductSpace ℝ E] in
theorem risk_lift (L : Loss Y E) (p : Law Y) (z : Space E) :
    risk (lift L) (mass p) z = risk L (mass p) z.fst + bump z := by
  have hs : ∑ y, mass p y = 1 := p.property.2
  simp only [risk,lift,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hs,one_mul]

omit [InnerProductSpace ℝ E] in
theorem lift_floor (L : Loss Y E) (p : Law Y) (b : ℝ) (hb : ∀ z, b ≤ risk (lift L) (mass p) z)
    (x : E) : b ≤ risk L (mass p) x := by
  by_contra! hn
  obtain ⟨z,hz,he⟩ := bump_small x (sub_pos.mpr hn)
  have h := hb z
  rw [risk_lift,hz] at h; linarith

omit [InnerProductSpace ℝ E] in
theorem lift_transfer (ht : Transfer mass Δ L ψ c) :
    Transfer mass Δ (lift L) (fun z => ψ z.fst) c := by
  refine ⟨ht.pos,fun p => ?_,fun p b hb z => ?_⟩
  · obtain ⟨a,ha⟩ := ht.finite p
    refine ⟨a,forall_mem_range.mpr fun z => ?_⟩
    rw [risk_lift]
    exact (ha (mem_range_self z.fst)).trans (le_add_of_nonneg_right (bump_pos z).le)
  rw [risk_lift]
  exact (ht.gap p b (lift_floor _ _ _ hb) z.fst).trans (le_add_of_nonneg_right (bump_pos z).le)

omit [Fintype Y] in
theorem lift_smooth [FiniteDimensional ℝ E] (hc : ConvexLoss L) {M : ℝ} (hM : 0 ≤ M)
    (hs : ∀ y, Smooth M (L y)) (y : Y) : Smooth (M+1) (lift L y) := by
  have hw : Window 0 (M/2+1/2) (lift L y) := by
    intro x
    have he : Smooth (2*(M/2)) (L y) := by rw [show 2*(M/2) = M by ring]; exact hs y
    obtain ⟨g,hg⟩ := bump_window x
    let F := WithLp.fstₗ 2 ℝ E ℝ
    refine ⟨(fderiv ℝ (L y) x.fst).toLinearMap.comp F + g,fun z => ?_⟩
    have hh := he.sharp (hc y) (by positivity) x.fst z.fst
    have hn := support_deriv (hc y) ((hs y).1 x.fst) z.fst
    have hu : ‖z.fst - x.fst‖^2 ≤ ‖z-x‖^2 := pow_le_pow_left₀ (norm_nonneg _)
      (WithLp.norm_fst_le E (z-x)) _
    rw [LinearMap.add_apply,LinearMap.comp_apply,map_sub F]
    change 0 * _ ≤ (L y z.fst + bump z) - (L y x.fst + bump x) -
      (fderiv ℝ (L y) x.fst (z.fst-x.fst) + g (z-x)) ∧ _
    unfold lift F
    simp only [WithLp.fstₗ_apply,ContinuousLinearMap.coe_coe]
    constructor <;> linarith [(hg z).1,(hg z).2,mul_le_mul_of_nonneg_left hu hM]
  convert hw.smooth le_rfl (by positivity) using 1; ring

end Bump

/-- A report model with explicit dimension, penalty and coefficient. -/
structure Model (Δ : Law Y → A → ℝ) (c : ℝ) (n : ℕ) where
  Report : Type
  [group : NormedAddCommGroup Report]
  [space : InnerProductSpace ℝ Report]
  [finite : FiniteDimensional ℝ Report]
  dim : finrank ℝ Report = n
  loss : Loss Y Report
  link : Report → A
  convex : ConvexLoss loss
  transfer : Transfer mass Δ loss link c

attribute [instance] Model.group Model.space Model.finite

namespace Model
variable {n : ℕ} {T : Loss Y A}

def Strict (S : Model Δ c n) := ∀ y, StrictConvexOn ℝ univ (S.loss y)
def Regular (S : Model Δ c n) := ∃ M : ℝ, 0 ≤ M ∧ ∀ y, Smooth M (S.loss y)

def up (S : Model Δ c n) : Model Δ c (n+1) where
  Report := Bump.Space S.Report
  dim := (Bump.dim (E := S.Report)).trans (congrArg (· + 1) S.dim)
  loss := Bump.lift S.loss
  link := fun z => S.link z.fst
  convex := fun y => (Bump.lift_strict S.convex y).convexOn
  transfer := Bump.lift_transfer S.transfer

theorem up_strict (S : Model Δ c n) : S.up.Strict := Bump.lift_strict S.convex

theorem up_regular (S : Model Δ c n) (h : S.Regular) : S.up.Regular := by
  obtain ⟨M,hM,hs⟩ := h
  exact ⟨M+1,by positivity,Bump.lift_smooth S.convex hM hs⟩

variable [Nonempty Y] [Finite A]

theorem plus_one (hs : Switches T) (hd : Beats T Δ) :
    (∃ S : Model Δ c (n+1), S.Strict) ↔ Nonempty (Model Δ c n) := by
  constructor
  · rintro ⟨S,h⟩
    obtain ⟨V,hv,K,φ,hK,hφ⟩ := drop hs hd h S.transfer
    exact ⟨{ Report := V, dim := Nat.succ.inj (hv.trans S.dim), loss := K,
             link := φ, convex := hK, transfer := hφ }⟩
  · rintro ⟨S⟩; exact ⟨S.up,S.up_strict⟩

theorem smooth_plus_one (hs : Switches T) (hd : Beats T Δ) :
    (∃ S : Model Δ c (n+1), S.Strict ∧ S.Regular) ↔ ∃ S : Model Δ c n, S.Regular := by
  constructor
  · rintro ⟨S,h,M,hM,hm⟩
    have he (y) : Smooth (2*(M/2)) (S.loss y) := by rw [show 2*(M/2) = M by ring]; exact hm y
    obtain ⟨V,hv,K,φ,hK,hφ,h'⟩ := drop_smooth hs hd h S.transfer (by positivity) he
    exact ⟨{ Report := V, dim := Nat.succ.inj (hv.trans S.dim), loss := K,
             link := φ, convex := hK, transfer := hφ },_,by positivity,h'⟩
  · rintro ⟨S,h⟩; exact ⟨S.up,S.up_strict,S.up_regular h⟩

end Model
end SmoothRates
