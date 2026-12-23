import Pure.ControlledBoundary

/-! Rounding the likelihood boundary upwards gives strict risk slack.
Spend the slack on a finite timeout; the scaled upper envelope is continuous. -/
namespace Controlled.Coin
open Real Machine Filter Topology
noncomputable section

def target (ε : ℝ) := log ((1-ε)/ε)
def constant (ε : ℝ) := (1-2*ε) * target ε / 2

def envelope (ε h : ℝ) :=
  (target ε + odds h) * (1+h) / 2 * (1+2*ε-4*risk (target ε + odds h))

variable {h ε : ℝ} (hp : 0 < h) (hu : h < 1) (he : 0 < ε) (hf : ε < 1/2)

include he hf in
theorem at_target : risk (target ε) = ε := by
  have p : 0 < 1-ε := by linarith
  rw [risk,target,exp_log (by positivity)]; field_simp; ring

include hp hu in
theorem odds_lower : 2*h ≤ (1+h)*odds h := by
  have a : 0 < 1-h := by linarith
  have b : 0 < 1+h := by linarith
  have l := log_le_sub_one_of_pos (show 0 < ((1+h)/(1-h))⁻¹ by positivity)
  rw [log_inv,inv_div] at l
  unfold odds; field_simp at l; linarith

private theorem decreases {a b : ℝ} (h : a < b) : risk b < risk a :=
  one_div_lt_one_div_of_lt (by positivity) (add_lt_add_right (exp_lt_exp.mpr h) _)

include he hf in
theorem envelope_limit {I : Type} {l : Filter I} {u : I → ℝ} (lim : Tendsto u l (𝓝 0)) :
    Tendsto (fun i => envelope ε (u i)) l (𝓝 (constant ε)) := by
  have g := ((lim.const_add 1).div (lim.const_sub 1) (by norm_num)).log (by norm_num)
  have o : Tendsto (fun i => odds (u i)) l (𝓝 0) := by simpa [odds,Pi.div_def] using g
  have a := o.const_add (target ε)
  rw [add_zero] at a
  have r := (((continuous_exp.tendsto _).comp a).const_add 1).inv₀ (by positivity)
  have f : Tendsto (fun i => risk (target ε + odds (u i))) l (𝓝 ε) := by
    simpa only [risk,one_div,Function.comp_apply,show (1+exp (target ε))⁻¹ = ε by
      simpa [risk] using at_target he hf] using r
  have t := ((a.mul (lim.const_add 1)).div_const 2).mul ((f.const_mul 4).const_sub (1+2*ε))
  rw [show (target ε * (1+0) / 2 * (1+2*ε-4*ε)) = constant ε by unfold constant; ring] at t
  exact t

include hp hu he hf in
theorem achievable : ∃ (k : ℕ) (t : Test Unit Bool k),
    1-ε ≤ coined (high h) t ∧ coined (low h) t ≤ ε ∧
    h^2 * tosses (high h) t ≤ envelope ε h ∧ h^2 * tosses (low h) t ≤ envelope ε h := by
  have l := odds_pos hp hu
  have a : 0 < target ε := log_pos ((one_lt_div he).mpr (by linarith))
  let j := ⌊target ε / odds h⌋₊ + 1
  have left : target ε < j * odds h := by
    rw [← div_lt_iff₀ l]; simpa [j] using Nat.lt_floor_add_one (target ε/odds h)
  have right : j * odds h ≤ target ε + odds h := by
    have f := (le_div_iff₀ l).mp (Nat.floor_le (show 0 ≤ target ε/odds h by positivity))
    unfold j; push_cast; linarith
  have g := (decreases left).trans_eq (at_target he hf)
  have lowrisk : risk (target ε + odds h) ≤ risk (j * odds h) := by
    rcases right.eq_or_lt with e | e
    · rw [e]
    · exact (decreases e).le
  have prod : h*j ≤ (target ε + odds h)*(1+h)/2 := by
    have k := mul_le_mul_of_nonneg_left (odds_lower hp hu) (Nat.cast_nonneg j)
    linarith only [k,mul_le_mul_of_nonneg_right right (by positivity : 0 ≤ 1+h)]
  obtain ⟨k,x,y,m,n⟩ := stopped hp hu (show 0 < j by unfold j; omega) (sub_pos.mpr g)
  have cost (z : ℝ) (hz : h*z ≤ j*(1-2*risk (j*odds h)+2*(ε-risk (j*odds h)))) :
      h^2*z ≤ envelope ε h := by
    rw [sq,mul_assoc]
    apply (mul_le_mul_of_nonneg_left hz hp.le).trans
    rw [← mul_assoc]; exact mul_le_mul prod (by linarith) (by linarith) (by positivity)
  exact ⟨k,walk j true k 0,by linarith only [x],by linarith only [y],cost _ m,cost _ n⟩

#print axioms achievable
#print axioms envelope_limit
end
end Controlled.Coin
