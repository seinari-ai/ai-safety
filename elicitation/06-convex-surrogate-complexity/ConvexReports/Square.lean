import ConvexReports.Flats
import Mathlib.Algebra.Module.Submodule.Union

/-!
# Linear statistics with open decision margins

Standard upper construction by squared losses. Every finite set of laws admits
a scalar statistic with distinct means. Thus calibration dimension can jump
from one on every finite test to an arbitrarily large integer.
-/

noncomputable section
open Set Module Topology Filter
open scoped Classical
namespace ConvexReports

variable {Y I A K : Type*} [Fintype Y] [Fintype K] {P : I → Vector Y}
    {Γ : I → Set A} {m : ℝ}

/-- The same realization witnesses both notions. -/
def BothVia (P : I → Vector Y) (Γ : I → Set A) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (L : Loss Y E) (ψ : E → A), ConvexLoss L ∧ Indirect P Γ L ψ ∧ Calibrated P Γ L ψ

theorem BothVia.elicit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : BothVia P Γ E) : ElicitsVia P Γ E := by
  obtain ⟨_,_,hc,he,_⟩ := h
  exact ⟨_,_,hc,he⟩

theorem BothVia.calibrate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (h : BothVia P Γ E) : CalibratesVia P Γ E := by
  obtain ⟨_,_,hc,_,he⟩ := h
  exact ⟨_,_,hc,he⟩

/-- A strict (open) decision neighborhood in statistic space suffices. -/
theorem both_of_excess {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : Loss Y E} (ψ : E → A) (u : I → E) (hL : ConvexLoss L)
    (hbest : ∀ i, Best L (P i) (u i)) (h : ∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ v,
      risk L (P i) v - risk L (P i) (u i) < ε → ψ v ∈ Γ i) : BothVia P Γ E := by
  refine ⟨L,ψ,hL,fun i => ⟨⟨_,hbest i⟩,fun v hv => ?_⟩,fun i => ?_⟩
  · obtain ⟨_,hε,hv'⟩ := h i
    exact hv' v ((sub_nonpos.mpr (hv _)).trans_lt hε)
  · obtain ⟨ε,hε,hv⟩ := h i
    refine ⟨(hbest i).finiteRisk,u i,ε,hε,fun v hn => ?_⟩
    exact le_of_not_gt fun hlt => hn (hv v (by linarith))

/-- A scalar linear prediction rule, in units of the (unnormalized) statistic. -/
def linearSquare (m : ℝ) (f : Vector Y →ₗ[ℝ] ℝ) (y : Y) (r : ℝ) :=
  r^2/m - 2 * f (Pi.single y 1) * r

omit [Fintype Y] in
theorem linearSquare_convex (hm : 0 < m) (f : Vector Y →ₗ[ℝ] ℝ) :
    ConvexLoss (linearSquare m f) := by
  refine fun y => ⟨convex_univ,fun x _ z _ a b ha hb hab => ?_⟩
  have h : (a*x+b*z)^2 ≤ a*x^2+b*z^2 := by
    calc
      _ ≤ (a*x+b*z)^2 + a*b*(x-z)^2 := le_add_of_nonneg_right (by positivity)
      _ = (a+b)*(a*x^2+b*z^2) := by ring
      _ = _ := by rw [hab,one_mul]
  simp only [smul_eq_mul,linearSquare]
  calc
    _ ≤ (a*x^2 + b*z^2)/m - 2 * f (Pi.single y 1) * (a*x+b*z) :=
      sub_le_sub (div_le_div_of_nonneg_right h hm.le) le_rfl
    _ = _ := by ring

theorem sum_basis [DecidableEq Y] (p : Vector Y) (f : Vector Y →ₗ[ℝ] ℝ) :
    ∑ y, p y * f (Pi.single y 1) = f p := by
  have he : (∑ y, p y • (Pi.single y 1 : Vector Y)) = p := by
    simp only [← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  conv => rhs; rw [← he]
  simp [map_sum]

theorem linearSquare_regret (hm : 0 < m) {p : Vector Y} (hp : ∑ y, p y = m)
    (f : Vector Y →ₗ[ℝ] ℝ) (r : ℝ) :
    risk (linearSquare m f) p r - risk (linearSquare m f) p (f p) = (r-f p)^2 := by
  have hr (u : ℝ) : risk (linearSquare m f) p u = u^2 - 2*f p*u := by
    unfold risk linearSquare
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,mul_div_cancel₀ _ hm.ne']
    have he : (∑ y, p y * (2 * f (Pi.single y 1) * u)) = 2 * f p * u := by
      simp_rw [show ∀ y, p y * (2 * f (Pi.single y 1) * u) = 2 * (p y * f (Pi.single y 1))*u
        from fun _ => by ring,← Finset.sum_mul,← Finset.mul_sum,sum_basis]
    rw [he]
  rw [hr,hr]; ring

/-- Projected squared loss for many linear functionals. -/
def squares (m : ℝ) (f : K → Vector Y →ₗ[ℝ] ℝ) (y : Y) (u : Vector K) :=
  ∑ k, linearSquare m (f k) y (u k)

omit [Fintype Y] in
theorem squares_convex (hm : 0 < m) (f : K → Vector Y →ₗ[ℝ] ℝ) :
    ConvexLoss (squares m f) := by
  refine fun y => ⟨convex_univ,fun x _ z _ a b ha hb hab => ?_⟩
  simp only [squares,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ => (linearSquare_convex hm (f k) y).2
    (mem_univ (x k)) (mem_univ (z k)) ha hb hab

theorem squares_regret (hm : 0 < m) {p : Vector Y} (hp : ∑ y, p y = m)
    (f : K → Vector Y →ₗ[ℝ] ℝ) (u : Vector K) :
    risk (squares m f) p u - risk (squares m f) p (fun k => f k p) = ∑ k, (u k - f k p)^2 := by
  have hr (v : Vector K) : risk (squares m f) p v = ∑ k, risk (linearSquare m (f k)) p (v k) := by
    simp only [risk,squares,Finset.mul_sum]; exact Finset.sum_comm
  rw [hr,hr,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => linearSquare_regret hm hp (f k) _

theorem linear_upper (hm : 0 < m) (hP : ∀ i, ∑ y, P i y = m)
    (f : K → Vector Y →ₗ[ℝ] ℝ) (ψ : Vector K → A)
    (hψ : ∀ i, ∀ᶠ u in 𝓝 (fun k => f k (P i)), ψ u ∈ Γ i) :
    BothVia P Γ (Vector K) := by
  refine both_of_excess ψ (fun i k => f k (P i)) (squares_convex hm f) (fun i v => ?_) (fun i => ?_)
  · apply sub_nonneg.mp
    rw [squares_regret hm (hP i)]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (hψ i)
  refine ⟨ε^2,by positivity,fun v hv => he ?_⟩
  rw [squares_regret hm (hP i)] at hv
  rw [dist_eq_norm,pi_norm_lt_iff hε]
  intro k
  have h := (Finset.single_le_sum (f := fun j => (v j - f j (P i))^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ k)).trans_lt hv
  simpa [Real.norm_eq_abs,abs_of_pos hε] using sq_lt_sq.mp h

/-- Finite tests need just one number, including repeated laws with compatible
labels. The action set is arbitrary and need not be finite. -/
theorem finite_scalar [Finite I] [Nonempty I] (hm : 0 < m) (hP : ∀ i, ∑ y, P i y = m)
    (hΓ : ∀ i, ∃ a, ∀ j, P i = P j → a ∈ Γ j) : BothVia P Γ ℝ := by
  let J := {z : I × I // P z.1 ≠ P z.2}
  obtain ⟨f,hf⟩ := exists_dual_forall_apply_ne_zero (K := ℝ)
    (fun z : J => P z.val.1 - P z.val.2) (fun z => sub_ne_zero.mpr z.property)
  have hinj (i j : I) (h : f (P i) = f (P j)) : P i = P j := by
    by_contra hn
    exact hf ⟨(i,j),hn⟩ (by rw [map_sub]; exact sub_eq_zero.mpr h)
  choose a ha using hΓ
  let _ := Fintype.ofFinite I
  have nearest (u : ℝ) := Finset.univ.exists_min_image (fun i => (u-f (P i))^2)
    Finset.univ_nonempty
  choose g _ hg using nearest
  refine both_of_excess (fun u => a (g u)) (fun i => f (P i)) (linearSquare_convex hm f)
    (fun i u => sub_nonneg.mp ((linearSquare_regret hm (hP i) f _).symm ▸ sq_nonneg _))
    (fun i => ?_)
  let S := {j : I // P j ≠ P i}
  let d (j : S) := (f (P j) - f (P i))^2
  obtain ⟨δ,hδ,hd⟩ := (finite_range d).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := (0 : ℝ)) (by
      rintro _ ⟨j,rfl⟩
      exact sq_pos_of_ne_zero (sub_ne_zero.mpr fun h => j.property (hinj j i h)))
  refine ⟨δ/4,by positivity,fun u hu => ha (g u) i ?_⟩
  by_contra hn
  rw [linearSquare_regret hm (hP i)] at hu
  have hg' := hg u i (Finset.mem_univ _)
  have hlo : δ ≤ (f (P (g u)) - f (P i))^2 := hd _ (mem_range_self (⟨g u,hn⟩ : S))
  nlinarith [sq_nonneg (2*u - f (P (g u)) - f (P i))]

end ConvexReports
