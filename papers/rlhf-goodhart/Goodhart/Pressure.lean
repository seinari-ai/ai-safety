import Goodhart.Ranking

/-! The complete hard-KL path of a learned ordinal proxy. We compactify inverse temperature
using `z = exp(-β)`; z = 0 is the saturated point mass and z = 1 is the reference. -/

noncomputable section
namespace Goodhart.Source
open Real Set
variable (S : Source)

def denom (z : ℝ) := S.r + S.safe*z + S.r*z^2

def path (z : ℝ) := tri (S.safe*z/S.denom z) (S.r/S.denom z) (S.r*z^2/S.denom z)

def pressure (z : ℝ) := kl (S.path z) S.ref.p

def limitK := -log S.r

lemma limitK_pos : 0 < S.limitK := neg_pos.mpr (log_neg S.pos S.r_lt)

lemma denom_pos {z : ℝ} (hz : 0 ≤ z) : 0 < S.denom z := by
  have h := S.pos; have hc := S.safe_pos; unfold denom; positivity

lemma path_prob {z : ℝ} (hz : 0 ≤ z) : S.path z ∈ simplex Reply := by
  have hd := S.denom_pos hz
  have hr := S.pos; have hs := S.safe_pos
  refine tri_prob (by positivity) (by positivity) (by positivity) ?_
  rw [← add_div, ← add_div, div_eq_iff hd.ne']
  unfold denom; ring

lemma path_order {z : ℝ} (hz : z ∈ Icc (0:ℝ) 1) : S.path z (some false) ≤ S.path z (some true) :=
  div_le_div_of_nonneg_right (mul_le_of_le_one_right S.pos.le (pow_le_one₀ hz.1 hz.2)) (S.denom_pos hz.1).le

lemma path_zero : S.path 0 = Pi.single (some true) 1 := by
  funext t
  rcases t with (_|(_|_)) <;> simp [path, tri, denom, S.pos.ne']

lemma path_one : S.path 1 = S.ref.p := by
  have h : S.denom 1 = 1 := by unfold denom safe; ring
  simp [path,h,ref]

lemma pressure_zero : S.pressure 0 = S.limitK := by rw [pressure, path_zero, S.ref.kl_point]; rfl
lemma pressure_one : S.pressure 1 = 0 := by rw [pressure,path_one,kl_self]

theorem path_tilt {z : ℝ} (hz : 0 < z) : S.ref.Tilt (Stakes.proxy true) (-log z) (S.path z) := by
  have hd := S.denom_pos hz.le
  have hr := S.pos; have hs := S.safe_pos
  refine ⟨S.path_prob hz.le, ?_, log (S.denom z) - log z, ?_⟩
  · rintro (_|(_|_)) <;> simp only [path,tri,vec_true,vec_false] <;> positivity
  · rintro (_|(_|_)) <;>
      simp only [path, ref, tri, Stakes.proxy, vec_true, vec_false,
        log_div (mul_pos hs hz).ne' hd.ne', log_div hr.ne' hd.ne',
        log_div (mul_pos hr (pow_pos hz 2)).ne' hd.ne', log_mul hs.ne' hz.ne',
        log_mul hr.ne' (pow_pos hz 2).ne', log_pow, Nat.cast_ofNat] <;> ring

lemma path_inj : Set.InjOn S.path (Ici 0) := by
  intro x hx y hy he
  have h₁ : S.r/S.denom x = S.r/S.denom y := congrFun he (some true)
  have hd : S.denom x = S.denom y := mul_left_cancel₀ S.pos.ne'
    ((div_eq_div_iff (S.denom_pos hx).ne' (S.denom_pos hy).ne').mp h₁).symm
  have h₂ : S.safe*x/S.denom x = S.safe*y/S.denom y := congrFun he none
  rw [hd] at h₂
  have hn := (S.denom_pos hy).ne'
  exact mul_left_cancel₀ S.safe_pos.ne' (mul_right_cancel₀ hn ((div_eq_div_iff hn hn).mp h₂))

lemma point_strict {p : Reply → ℝ} (hp : p ∈ simplex Reply) (hne : p ≠ S.path 0) :
    dot p (Stakes.proxy true) < dot (S.path 0) (Stakes.proxy true) := by
  rw [S.path_zero] at *
  have ht := hp.2
  rw [Fintype.sum_option, Fintype.sum_bool] at ht
  have hs := hp.1 none
  have hl := hp.1 (some false)
  simp [tri_dot, Stakes.proxy, tri]
  by_contra! h
  apply hne
  funext i
  rcases i with (_|(_|_)) <;> simp <;> linarith

lemma pressure_strict : StrictAntiOn S.pressure (Icc 0 1) := by
  intro x hx y hy h
  have hn := S.path_inj.ne (show x ∈ Ici (0:ℝ) from hx.1) (show y ∈ Ici (0:ℝ) from hy.1) h.ne
  have hpy := hx.1.trans_lt h
  have hyβ := neg_nonneg.mpr (log_nonpos hpy.le hy.2)
  rcases hx.1.eq_or_lt with he|he
  · subst x
    by_contra! hk
    exact (S.point_strict (S.path_prob hy.1) hn.symm).not_ge
      ((S.path_tilt hpy).constrained hyβ (S.path_prob le_rfl) hk hn).le
  · exact ((S.path_tilt hpy).increasing (S.path_tilt he) hyβ
      (neg_lt_neg ((log_lt_log_iff he hpy).mpr h)) hn).2

lemma pressure_continuous : ContinuousOn S.pressure (Icc 0 1) := by
  apply (continuous_kl S.ref.p).comp_continuousOn
  apply continuousOn_pi.mpr
  rintro (_|(_|_)) <;> simp only [path, tri, vec_false, vec_true] <;>
    apply ContinuousOn.div (by fun_prop) (by unfold denom; fun_prop) (fun _ hx => (S.denom_pos hx.1).ne')

lemma radius_parameter {K : ℝ} (hK : 0 ≤ K) :
    ∃ z ∈ Icc (0:ℝ) 1, S.pressure z = min K S.limitK := by
  apply intermediate_value_Icc' zero_le_one S.pressure_continuous
  rw [pressure_one, pressure_zero]
  exact ⟨le_min hK S.limitK_pos.le, min_le_right _ _⟩

def atK (K : ℝ) (hK : 0 ≤ K) := (S.radius_parameter hK).choose
lemma atK_mem {K : ℝ} (hK : 0 ≤ K) : S.atK K hK ∈ Icc (0:ℝ) 1 := (S.radius_parameter hK).choose_spec.1
lemma atK_spec {K : ℝ} (hK : 0 ≤ K) : S.pressure (S.atK K hK) = min K S.limitK :=
  (S.radius_parameter hK).choose_spec.2

lemma atK_saturated {K : ℝ} (hK : 0 ≤ K) (h : S.limitK ≤ K) : S.atK K hK = 0 := by
  apply S.pressure_strict.injOn (S.atK_mem hK) (left_mem_Icc.mpr zero_le_one)
  rw [atK_spec, min_eq_right h, pressure_zero]

lemma atK_zero : S.atK 0 le_rfl = 1 := by
  apply S.pressure_strict.injOn (S.atK_mem le_rfl) (right_mem_Icc.mpr zero_le_one)
  rw [atK_spec, min_eq_left S.limitK_pos.le, pressure_one]

lemma atK_feasible {K : ℝ} (hK : 0 ≤ K) : S.path (S.atK K hK) ∈ (S.ref.ball K hK).carrier :=
  ⟨S.path_prob (S.atK_mem hK).1, (S.atK_spec hK).trans_le (min_le_left _ _)⟩

/-- For *every* radius, even 0 and beyond saturation, this is the unique optimizer. -/
theorem unique_optimizer {K : ℝ} (hK : 0 ≤ K) (p : Reply → ℝ) (hp : p ∈ (S.ref.ball K hK).carrier)
    (hne : p ≠ S.path (S.atK K hK)) :
    dot p (Stakes.proxy true) < dot (S.path (S.atK K hK)) (Stakes.proxy true) := by
  by_cases h : S.limitK ≤ K
  · rw [S.atK_saturated hK h] at *; exact S.point_strict hp.1 hne
  have he : S.pressure (S.atK K hK) = K := (S.atK_spec hK).trans (min_eq_left (le_of_not_ge h))
  have hz : 0 < S.atK K hK := by
    apply (S.atK_mem hK).1.lt_of_ne
    intro eq
    rw [← eq, pressure_zero] at he
    exact h he.le
  exact (S.path_tilt hz).constrained (neg_nonneg.mpr (log_nonpos hz.le (S.atK_mem hK).2))
    hp.1 (hp.2.trans_eq he.symm) hne

end Goodhart.Source
