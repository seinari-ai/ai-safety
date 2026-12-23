import Pure.ObjectivePhase
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Compact primitives for all dyadic differences, with one extra
primitive at odd orders from parity. -/
namespace ObjectiveTransport.Triple.CPZProof.HL
open MeasureTheory Set Real
noncomputable section

variable {f : ℝ → ℝ}

def bump : ContDiffBump (0:ℝ) := ⟨1/16, 1/2, by norm_num, by norm_num⟩

lemma bumpOut (x : ℝ) (hx : 1/2 ≤ |x|) : bump x = 0 := by
  apply bump.zero_of_le_dist
  simpa [bump, Real.dist_eq] using hx

open scoped ContDiff

/-- Dilation cascade on the spatial profile, dual to halving the width. -/
def profile : ℕ → ℝ → ℝ
  | 0 => bump
  | n+1 => fun x => profile n x - 2^(n+1) * profile n (2*x)

lemma profile_smooth (n : ℕ) : ContDiff ℝ ∞ (profile n) := by
  induction n with
  | zero => exact bump.contDiff
  | succ n ih => exact ih.sub (contDiff_const.mul (ih.comp (contDiff_const.mul contDiff_id)))

lemma profile_half (n : ℕ) (x : ℝ) (hx : 1/2 ≤ |x|) : profile n x = 0 := by
  induction n generalizing x with
  | zero => exact bumpOut _ hx
  | succ n ih => simp only [profile,ih x hx,ih (2*x) (by rw [abs_mul]; norm_num; linarith),mul_zero,sub_zero]

lemma profile_zero (n : ℕ) (x : ℝ) (hx : 1 ≤ |x|) : profile n x = 0 := profile_half n x (by linarith)

lemma iterated_out {r : ℝ} (hz : ∀ x, r ≤ |x| → f x = 0) (j : ℕ) (x : ℝ) (hx : r < |x|) :
    iteratedDeriv j f x = 0 := by
  have he : f =ᶠ[nhds x] (fun _ => 0) := by
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds hx)]
      with y hy using hz y (le_of_lt hy)
  rw [he.iteratedDeriv_eq j,iteratedDeriv_const,ite_self]

lemma profile_out (n j : ℕ) (x : ℝ) (hx : 1 ≤ |x|) : iteratedDeriv j (profile n) x = 0 :=
  iterated_out (profile_half n) j x (by linarith)

/-- A compact primitive for the first cascade operator. Both moving
endpoints stay on the same side of the support once |x| ≥ 1/2. -/
private def liftWave (f : ℝ → ℝ) (x : ℝ) := ∫ t in 2*x..x, f t

private lemma liftWave_deriv (hf : Continuous f) (x : ℝ) :
    HasDerivAt (liftWave f) (f x - 2*f (2*x)) x := by
  let F := fun y : ℝ => ∫ t in (0:ℝ)..y, f t
  have hd (y) : HasDerivAt F (f y) y := intervalIntegral.integral_hasDerivAt_right
    (hf.intervalIntegrable _ _) (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have eq : liftWave f = F - F ∘ (fun y => 2*y) := by
    funext y; simp only [liftWave,Pi.sub_apply,Function.comp_apply,F]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _))
  rw [eq,mul_comm (2:ℝ) (f _)]
  exact (hd x).sub ((hd (2*x)).comp x (by simpa using (hasDerivAt_id' x).const_mul 2 :
    HasDerivAt (fun y : ℝ => 2*y) 2 x))

private lemma liftWave_zero (hz : ∀ x, 1/2 ≤ |x| → f x = 0) (x : ℝ) (hx : 1/2 ≤ |x|) :
    liftWave f x = 0 := by
  refine (intervalIntegral.integral_congr (g := fun _ : ℝ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
  intro y hy; apply hz; rw [mem_uIcc] at hy; rw [le_abs] at hx ⊢
  rcases hx with h|h <;> rcases hy with h'|h' <;> first | left; linarith | right; linarith

private lemma tower (n : ℕ) : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
    (∀ x, 1/2 ≤ |x| → F x = 0) ∧ iteratedDeriv n F = profile n ∧ (∀ x, F (-x) = (-1)^n * F x) := by
  induction n with
  | zero => exact ⟨profile 0,profile_smooth _,profile_half _,iteratedDeriv_zero,fun x => by simp [profile,bump.neg]⟩
  | succ n ih =>
    obtain ⟨F,hf,hz,eq,hp⟩ := ih
    have d : deriv (liftWave F) = F - (fun x => 2 * F (2*x)) := funext fun x =>
      (liftWave_deriv hf.continuous x).deriv
    have c : ContDiff ℝ ∞ (fun x => F (2*x)) := hf.comp (contDiff_const.mul contDiff_id)
    have r : (n:ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (show (n:ℕ∞) ≤ ⊤ from le_top)
    refine ⟨liftWave F,contDiff_infty_iff_deriv.mpr ⟨fun x => (liftWave_deriv hf.continuous x).differentiableAt,
      by rw [d]; exact hf.sub (contDiff_const.mul c)⟩,liftWave_zero hz,?_,?_⟩
    rw [iteratedDeriv_succ',d]; funext x
    rw [iteratedDeriv_sub (hf.of_le r).contDiffAt ((contDiff_const.mul c).of_le r).contDiffAt,
      iteratedDeriv_const_mul _ (c.of_le r).contDiffAt,iteratedDeriv_comp_const_mul (hf.of_le r),eq,profile]
    ring
    intro x
    have e := intervalIntegral.integral_comp_neg (a := x) (b := 2*x) F
    simp only [hp,intervalIntegral.integral_const_mul] at e
    rw [liftWave,mul_neg,← e,intervalIntegral.integral_symm,liftWave,pow_succ]; ring

private lemma shifted {F g : ℝ → ℝ} {n : ℕ} (hf : ContDiff ℝ ∞ F)
    (hz : ∀ x, 1/2 ≤ |x| → F x = 0) (eq : iteratedDeriv n F = g) (j : ℕ) :
    ∃ H : ℝ → ℝ, ContDiff ℝ ∞ H ∧ (∀ t, 1 ≤ |t| → H t = 0) ∧
      iteratedDeriv n H = iteratedDeriv j g := by
  refine ⟨iteratedDeriv j F,?_,fun x hx => iterated_out hz j x (by linarith),?_⟩
  · clear eq; induction j with
    | zero => rwa [iteratedDeriv_zero]
    | succ j ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  rw [← eq]; simp only [iteratedDeriv_eq_iterate,← Function.iterate_add_apply,Nat.add_comm n j]

lemma profile_primitive (n j : ℕ) : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
    (∀ t, 1 ≤ |t| → F t = 0) ∧ iteratedDeriv n F = iteratedDeriv j (profile n) := by
  obtain ⟨F,hf,hz,eq,_⟩ := tower n
  exact shifted hf hz eq j

/-- Odd stages gain a further compact primitive: the last lift is odd. -/
lemma profile_extra {n : ℕ} (hn : Odd n) (j : ℕ) : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
    (∀ t, 1 ≤ |t| → F t = 0) ∧ iteratedDeriv (n+1) F = iteratedDeriv j (profile n) := by
  obtain ⟨F,hf,hz,eq,hp⟩ := tower n
  simp only [hn.neg_one_pow,neg_one_mul] at hp
  have balance : (∫ t in (-(1/2):ℝ)..1/2, F t) = 0 := by
    have h := intervalIntegral.integral_comp_neg (a := -(1/2)) (b := 1/2) F
    simp only [hp,neg_neg,intervalIntegral.integral_neg] at h
    linarith
  let G := fun x : ℝ => ∫ t in (-(1/2):ℝ)..x, F t
  have hd (x : ℝ) : HasDerivAt G (F x) x := intervalIntegral.integral_hasDerivAt_right
    (hf.continuous.intervalIntegrable _ _) (hf.continuous.stronglyMeasurableAtFilter _ _) hf.continuous.continuousAt
  have d : deriv G = F := funext fun x => (hd x).deriv
  refine shifted (F := G) (contDiff_infty_iff_deriv.mpr ⟨fun x => (hd x).differentiableAt,by rwa [d]⟩)
    ?_ (by rw [iteratedDeriv_succ',d,eq]) j
  intro x hx
  have vanish (a : ℝ) (ha : 1/2 ≤ a ∧ a ≤ x ∨ x ≤ a ∧ a ≤ -(1/2)) : (∫ t in a..x, F t) = 0 := by
    refine (intervalIntegral.integral_congr (g := fun _ : ℝ => (0:ℝ)) ?_).trans intervalIntegral.integral_zero
    intro y hy; apply hz; rw [mem_uIcc] at hy; rw [le_abs]
    rcases ha with h|h <;> rcases hy with h'|h' <;> first | left; linarith | right; linarith
  rcases le_abs.mp hx with h|h
  · unfold G; rw [← intervalIntegral.integral_add_adjacent_intervals (hf.continuous.intervalIntegrable _ (1/2))
      (hf.continuous.intervalIntegrable _ _),balance,vanish _ (.inl ⟨le_rfl,h⟩),zero_add]
  · exact vanish _ (.inr ⟨by linarith,le_rfl⟩)

lemma profile_pair (j : ℕ) : ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧
    (∀ t, 1 ≤ |t| → F t = 0) ∧ iteratedDeriv 2 F = iteratedDeriv j (profile 1) :=
  profile_extra odd_one j

#print axioms profile_primitive
#print axioms profile_pair

end
end ObjectiveTransport.Triple.CPZProof.HL
