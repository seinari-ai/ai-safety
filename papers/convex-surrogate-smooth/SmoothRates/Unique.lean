import SmoothRates.Polyhedral
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.Convex.Extrema

/-!
# The inverse fibers of a partially defined optimal report

Uniqueness and attainment at one point suffice; neither differentiability nor a growth
constant is needed. A face that misses a fiber still misses all nearby fibers.
-/
noncomputable section
open Set Filter Topology Module ConvexReports
namespace SmoothRates

abbrev Law (Y : Type*) [Fintype Y] := ↥(stdSimplex ℝ Y)

variable {Y A E : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Loss Y E}

def mass (p : Law Y) : Vector Y := p.val

omit [FiniteDimensional ℝ E] in
theorem positive_mass (p : Law Y) : ∃ y, 0 < mass p y := by
  by_contra! nh
  have h := Finset.sum_nonpos (s := Finset.univ) (fun y _ => nh y)
  unfold mass at h
  rw [p.property.2] at h
  linarith

omit [FiniteDimensional ℝ E] in
theorem convex_risk (h : ConvexLoss L) (p : Law Y) : ConvexOn ℝ univ (risk L (mass p)) := by
  refine ⟨convex_univ,fun x _ z _ a b ha hb hab => ?_⟩
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun y _ => mul_le_mul_of_nonneg_left
    ((h y).2 (mem_univ x) (mem_univ z) ha hb hab) (p.property.1 y))
  simpa only [risk,mass,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum,mul_left_comm a,mul_left_comm b] using hh

omit [FiniteDimensional ℝ E] in
theorem strict_risk (h : ∀ y, StrictConvexOn ℝ univ (L y)) (p : Law Y) :
    StrictConvexOn ℝ univ (risk L (mass p)) := by
  refine ⟨convex_univ,fun x _ z _ hx a b ha hb hab => ?_⟩
  have he (y : Y) := (h y).2 (mem_univ x) (mem_univ z) hx ha hb hab
  obtain ⟨y,hy⟩ := positive_mass p
  have hh := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => mul_le_mul_of_nonneg_left
    (he i).le (p.property.1 i)) ⟨y,Finset.mem_univ _,mul_lt_mul_of_pos_left (he _) hy⟩
  simpa only [risk,mass,smul_eq_mul,mul_add,Finset.sum_add_distrib,
    Finset.mul_sum,mul_left_comm a,mul_left_comm b] using hh

theorem joint_risk (h : ConvexLoss L) :
    Continuous (fun z : Law Y × E => risk L (mass z.1) z.2) := by
  refine continuous_finsetSum _ fun y _ => Continuous.mul ?_ ?_
  · exact (continuous_apply y).comp (continuous_subtype_val.comp continuous_fst)
  · exact (continuousOn_univ.mp ((h y).continuousOn isOpen_univ)).comp continuous_snd

/-- No assumption of global attainment. -/
structure Single (L : Loss Y E) : Prop where
  convex : ConvexLoss L
  unique : ∀ (p : Law Y) (u : E), Best L (mass p) u → ∀ v, Best L (mass p) v → u = v

namespace Single

omit [FiniteDimensional ℝ E] in
theorem of_strict (h : ∀ y, StrictConvexOn ℝ univ (L y)) : Single L :=
  ⟨fun y => (h y).convexOn,fun p _ hu _ hv => (strict_risk h p).eq_of_isMinOn
    (fun w _ => hu w) (fun w _ => hv w) (mem_univ _) (mem_univ _)⟩

variable (S : Single L)

/-- Uniqueness and attainment at one law already localize nearby optimizers. -/
theorem localize (hcL : ConvexLoss L) {p : Law Y} {x : E} (hbest : Best L (mass p) x)
    (huniq : ∀ v, Best L (mass p) v → x = v) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ q in 𝓝 p, ∃ v, Best L (mass q) v ∧ dist v x < ε := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have h := joint_risk hcL
  have hs : ∀ᶠ q in 𝓝 p, ∀ v ∈ Metric.sphere x ε, risk L (mass q) x < risk L (mass q) v := by
    apply (isCompact_sphere x ε).eventually_forall_of_forall_eventually
    intro v hv
    have hl : risk L (mass p) x < risk L (mass p) v := by
      by_contra! hn
      have he : x = v := huniq v (fun u => hn.trans (hbest u))
      rw [Metric.mem_sphere,he,dist_self] at hv
      exact hε.ne hv
    exact (h.comp (continuous_fst.prodMk (continuous_const (y := x)))).continuousAt.eventually_lt
      h.continuousAt hl
  filter_upwards [hs] with q hq
  have hc := convex_risk hcL q
  obtain ⟨v,hv,hmin⟩ := (isCompact_closedBall x ε).exists_isMinOn
    ⟨x,Metric.mem_closedBall_self hε.le⟩ (continuousOn_univ.mp
      (hc.continuousOn isOpen_univ)).continuousOn
  have hi : dist v x < ε := lt_of_le_of_ne (Metric.mem_closedBall.mp hv) fun he =>
    (hq v (Metric.mem_sphere.mpr he)).not_ge (hmin (Metric.mem_closedBall_self hε.le))
  have hb := IsMinOn.of_isLocalMin_of_convex_univ
    (hmin.isLocalMin (Metric.closedBall_mem_nhds_of_mem hi)) hc
  exact ⟨v,hb,hi⟩

include S

theorem near {p : Law Y} {x : E} (hx : Best L (mass p) x) {P : E → Prop} (hp : ∀ᶠ z in 𝓝 x, P z) :
    ∀ᶠ r in 𝓝 p, ∃ v, Best L (mass r) v ∧ P v := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hp
  filter_upwards [localize S.convex hx (S.unique _ _ hx) hε] with r hr
  obtain ⟨v,hv,hd⟩ := hr
  exact ⟨v,hv,h hd⟩

/-- The zero-mass face is compact. If it misses this inverse fiber it also
misses every sufficiently close report's inverse fiber. -/
theorem persistent {x : E} {y : Y} (hp : ∀ q : Law Y, Best L (mass q) x → 0 < mass q y) :
    ∀ᶠ z in 𝓝 x, ∀ q : Law Y, Best L (mass q) z → 0 < mass q y := by
  have h : IsCompact {q : Law Y | mass q y ≤ 0} :=
    (isClosed_le ((continuous_apply y).comp continuous_subtype_val) continuous_const).isCompact
  have hn : ∀ᶠ z in 𝓝 x, ∀ q ∈ {q : Law Y | mass q y ≤ 0}, ¬Best L (mass q) z := by
    apply h.eventually_forall_of_forall_eventually
    intro q hq
    obtain ⟨u,hu⟩ := not_forall.mp (show ¬Best L (mass q) x from fun hb => (hp q hb).not_ge hq)
    have a := joint_risk S.convex
    have b : Continuous (fun z : E × Law Y => risk L (mass z.2) u) :=
      a.comp (continuous_snd.prodMk continuous_const)
    have c : Continuous (fun z : E × Law Y => risk L (mass z.2) z.1) := a.comp continuous_swap
    filter_upwards [b.continuousAt.eventually_lt c.continuousAt
      (show risk L (mass (x,q).2) u < risk L (mass (x,q).2) (x,q).1 from not_le.mp hu)] with z hz
    exact fun hb => hz.not_ge (hb u)
  filter_upwards [hn] with r hr q hq
  exact lt_of_not_ge fun he => hr q he hq

variable {Γ : Law Y → Set A} {ψ : E → A}

omit S [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem correct (hc : Calibrated mass Γ L ψ) {p : Law Y} {x : E} (hb : Best L (mass p) x) :
    ψ x ∈ Γ p := by
  obtain ⟨_,v,ε,hε,h⟩ := hc p
  by_contra hn
  exact (lt_add_of_pos_right _ hε).not_ge ((h _ hn).trans (hb v))

/-- The link stays correct in a neighborhood of any optimizer. -/
theorem stable (hc : Calibrated mass Γ L ψ) {q : Law Y} {x : E} (hb : Best L (mass q) x) :
    ∀ᶠ v in 𝓝 x, ψ v ∈ Γ q := by
  obtain ⟨_,v,ε,hε,h⟩ := hc q
  have hl : risk L (mass q) x < risk L (mass q) v + ε := (hb v).trans_lt (lt_add_of_pos_right _ hε)
  have hg := continuousOn_univ.mp ((convex_risk S.convex q).continuousOn isOpen_univ)
  filter_upwards [hg.continuousAt.eventually_lt continuousAt_const hl] with r hr
  exact by_contra fun hn => hr.not_ge (h _ hn)

end Single
end SmoothRates
