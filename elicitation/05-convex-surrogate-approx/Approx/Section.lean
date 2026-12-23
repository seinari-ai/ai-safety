import Approx.Full
import Approx.Topology

/-! # Width on weighted faces

Allow a nonnegative channel with a known total mass at its center. A
balanced perturbation need not have zero total: move along the central ray
to restore this condition. The two distances still add to the same number.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Rewards Targets

variable {A X Y E : Type*} [Fintype X] [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {R : A → Vector Y →ₗ[ℝ] ℝ} {ε : ℝ}

def inject (e : X ↪ Y) : Vector X →ₗ[ℝ] Vector Y :=
  LinearMap.pi fun y => ∑ x, (Pi.single (e x) 1 : Vector Y) y • LinearMap.proj x

omit [Fintype Y] in
theorem inject_val (e : X ↪ Y) (v : Vector X) (y : Y) :
    inject e v y = ∑ x, v x * ((Pi.single (e x) 1 : Vector Y) y) := by
  simp [inject,LinearMap.sum_apply,mul_comm]

theorem inject_law (e : X ↪ Y) (p : Law X) : inject e p.val = (push e p).val :=
  funext (inject_val e p.val)

theorem weighted_radius [Nonempty X] (b v : Vector X) (hb : ∀ i, 0 < b i) (hv : v ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ (∀ i, |v i| ≤ r * b i) ∧ ∃ i, |v i| = r * b i := by
  let f (i : X) := |v i| / b i
  obtain ⟨j,_,hj⟩ := univ.exists_max_image f univ_nonempty
  have he (i) : |v i| ≤ f j * b i := (div_le_iff₀ (hb i)).mp (hj i (mem_univ _))
  refine ⟨f j,?_,he,j,(div_mul_cancel₀ _ (hb j).ne').symm⟩
  by_contra! hn
  exact hv (funext fun i => abs_nonpos_iff.mp ((he i).trans
    (mul_nonpos_of_nonpos_of_nonneg hn (hb i).le)))

/-- No mass constraint or additional coordinate in this version. -/
theorem section_width [Nonempty X] (e : X ↪ Y)
    (hc : Via (laws Y) (fun i => near R ε i.val) E) (b : Vector X)
    (hb : ∀ x, 0 < b x) (ht : tied R (inject e b)) :
    ∃ H : Vector X →ₗ[ℝ] Dual ℝ E, ∀ v, H v = 0 → ∀ r : ℝ, 0 < r →
      (∀ x, |v x| ≤ r * b x) →
      ∀ a c, |R a (inject e v) - R c (inject e v)| ≤ 2 * r * (∑ x, b x) * ε := by
  let Z := ∑ x, b x
  have hZ : 0 < Z := sum_pos (fun x _ => hb x) univ_nonempty
  let p : Simplex X := ⟨Z⁻¹ • b,fun x => (mul_pos (inv_pos.mpr hZ) (hb x)).le,by
    simp only [Pi.smul_apply,smul_eq_mul,← mul_sum,← show Z = ∑ x, b x from rfl,inv_mul_cancel₀ hZ.ne']⟩
  let W (a : A) := (R a).comp (inject e)
  have hf : Via (laws X) (fun i => near W ε i.val) E := by
    have hh := face (G := fun i => near R ε i.val) e hc
    simpa only [laws,obs,Function.comp_def,near,W,LinearMap.comp_apply,inject_law] using hh
  have hp (x) : 0 < p.val x := mul_pos (inv_pos.mpr hZ) (hb x)
  have ht' : tied W p.val := fun a c => by simp [W,p,ht a c]
  obtain ⟨H,hH,h⟩ := width_at hf p hp ht'
  refine ⟨H,fun v hv r hr he a c => ?_⟩
  let m := ∑ x, v x
  let u := v - m • p.val
  have hu : H u = 0 := by simp [u,hH,hv]
  have hz : ∑ x, u x = 0 := by
    simp only [u,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sum_sub_distrib,← mul_sum,p.property.2]
    simp [m]
  have hm : |m| ≤ r*Z := (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun x _ => he x)).trans_eq
    (mul_sum _ _ _).symm)
  have hb' (x) : r*b x = r*Z*p.val x := by
    change _ = r*Z*(Z⁻¹*b x)
    rw [mul_assoc,mul_inv_cancel_left₀ hZ.ne']
  by_cases ht₀ : |m| = r*Z
  · have hzero : u = 0 := by
      rcases eq_or_eq_neg_of_abs_eq ht₀ with hh|hh
      · refine funext fun x => (sum_eq_zero_iff_of_nonpos (fun y _ => ?_)).mp hz x (mem_univ _)
        exact sub_nonpos.mpr (by rw [Pi.smul_apply,smul_eq_mul,hh,← hb']; exact (abs_le.mp (he y)).2)
      refine funext fun x => (sum_eq_zero_iff_of_nonneg (fun y _ => ?_)).mp hz x (mem_univ _)
      exact sub_nonneg.mpr (by rw [Pi.smul_apply,smul_eq_mul,hh,neg_mul,← hb']; exact (abs_le.mp (he y)).1)
    have heq : W a v = W c v := by simp only [sub_eq_zero.mp hzero,map_smul,ht' a c]
    change |W a v - W c v| ≤ _
    have h₀ := h 0 (map_zero H) (by simp) 1 1 one_pos one_pos
      (fun x => by simpa using (hp x).le) (fun x => by simpa using (hp x).le) a c
    simp only [heq,sub_self,abs_zero,map_zero] at h₀ ⊢
    have hε : 0 ≤ ε := by linarith
    change 0 ≤ 2*r*Z*ε
    positivity
  have hh := abs_lt.mp (hm.lt_of_ne ht₀)
  have he' := h u hu hz (r*Z+m) (r*Z-m) (by linarith) (by linarith)
    (fun x => by change _ ≤ v x - m*p.val x; rw [add_mul,← hb']; linarith [(abs_le.mp (he x)).1])
    (fun x => by change v x - m*p.val x ≤ _; rw [sub_mul,← hb']; linarith [(abs_le.mp (he x)).2]) a c
  simp only [u,map_sub,map_smul,ht' a c,sub_sub_sub_cancel_right] at he'
  exact he'.trans_eq (by unfold Z; ring)

end ConvexReports.Approx
