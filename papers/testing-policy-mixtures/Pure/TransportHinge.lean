import Pure.TransportFinishMoment

/-! A single retained threshold per bin. All clocks share the same
piecewise affine primitive; only the location of its corner varies. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold
open scoped Classical
noncomputable section
variable {n k : ℕ} {p t : ℝ} {q : Fin k → ℝ}

def hinge (a x : ℝ) := x - 2*min x a

def realized (p : ℝ) (V : ℕ) (x : Sample n k) (N : ℕ) :=
  hinge (completed p x) (p*N) - hinge (completed p x) (p*V)

theorem hinge_lip (a x y : ℝ) : |hinge a x-hinge a y| ≤ |x-y| := by
  rw [abs_le]; unfold hinge; have r := abs_le.mp (le_refl |x-y|); constructor <;> grind

theorem area_lip (hp : 0 ≤ p) (V : ℕ) (x : Sample n k) (N M : ℕ) :
    |realized p V x N-realized p V x M| ≤ p*|(N:ℝ)-M| := by
  unfold realized; rw [sub_sub_sub_cancel_right]; apply le_trans (hinge_lip _ _ _); rw [← mul_sub,abs_mul,abs_of_nonneg hp]

theorem across (a b x y : ℝ) : |(hinge a x-hinge a y)-(hinge b x-hinge b y)| ≤ 2*|a-b| := by
  unfold hinge; rw [abs_le]; have r := abs_le.mp (le_refl |a-b|); constructor <;> grind

theorem hinge_profile {U : Type} (c : U → ℝ) (z : ℝ → ℝ) (mono : Monotone z) (v : ℝ) :
    Profile (fun x u => -(hinge (c x) (z u)-hinge (c x) v)) (fun x y => 2*(c x-c y)) := by
  have h (a b : ℝ) (l : a ≤ b) : ∃ r : ℝ → ℝ, Monotone r ∧ (∀ u, r u ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ u, min (z u) b - min (z u) a = (b-a)*r u := by
    rcases l.eq_or_lt with e|e
    · subst b; exact ⟨fun _ => 0,monotone_const,fun _ => ⟨le_rfl,zero_le_one⟩,fun _ => by simp⟩
    have p := sub_pos.mpr e
    refine ⟨fun u => (min (z u) b-min (z u) a)/(b-a),fun u w h => ?_,fun u => ?_,fun u => ?_⟩
    · apply div_le_div_of_nonneg_right _ p.le; have le := mono h; grind
    · constructor
      · exact div_nonneg (sub_nonneg.mpr (min_le_min_left _ l)) p.le
      · rw [div_le_one p]; grind
    · rw [mul_div_cancel₀ _ p.ne']
  intro x y
  rcases le_total (c x) (c y) with l|l
  · obtain ⟨r,a,b,d⟩ := h _ _ l
    exact ⟨hinge (c x) v-hinge (c y) v,r,a,b,fun u => by unfold hinge; linarith only [d u]⟩
  · obtain ⟨r,a,b,d⟩ := h _ _ l
    exact ⟨hinge (c x) v-hinge (c y) v,r,a,b,fun u => by unfold hinge; linarith only [d u]⟩

variable (hp : p ∈ Set.Icc (0:ℝ) 1) (hv : ∀ i, q i ∈ Set.Icc (0:ℝ) 1)
include hp hv

theorem area_mgf (hr : Slots.rate q ≤ 2) (ht : |t| ≤ 1/64) (V N : ℕ) :
    let w := law p q n
    let f := fun x : Sample n k => realized p V x N
    avg w (fun x => exp (t*(f x-avg w f))) ≤ exp (128*t^2*min ((p*((N:ℝ)-V))^2) 1) := by
  intro w f
  have vw : w ∈ stdSimplex ℝ _ := law_mem hp hv
  rcases le_total ((p*((N:ℝ)-V))^2) 1 with l|l
  · rw [min_eq_left l]
    let a := p*|(N:ℝ)-V|
    have bd (x y : Sample n k) : |f x-f y| ≤ 2*a := by
      have lo (x : Sample n k) : |f x| ≤ a := by simpa [f,realized,a] using area_lip hp.1 V x N V
      exact (abs_sub _ _).trans (by linarith only [lo x,lo y])
    refine (diff_mgf vw f t _ bd).trans ?_; simp only [avg_const vw]
    refine (cosh_le_exp_half_sq _).trans (exp_le_exp.mpr ?_)
    unfold a; rw [mul_pow,mul_pow,mul_pow,sq_abs,mul_pow]; nlinarith only [sq_nonneg (t*p*((N:ℝ)-V))]
  · rw [min_eq_right l]
    refine (diff_mgf vw f t (fun x y => 2*|completed p x-completed p y|) (fun x y => across _ _ _ _)).trans ?_
    have a := clock_even (n:=n) hp hv (show |t*2| ≤ 1/8 by rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith)
    simp only [← mul_assoc] at a ⊢
    exact a.trans (exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg t),sq_nonneg t]))

#print axioms area_mgf
#print axioms hinge_profile
end
end TransportGame.Pool.Crossing
