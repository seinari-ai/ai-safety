import Pure.ControlledWalk

/-! Harmonic likelihood-ratio potential. The only approximation is an
explicit finite timeout, which can be made arbitrarily small. -/
namespace Controlled.Coin
open Real Machine
noncomputable section

def odds (h : ℝ) := log ((1+h)/(1-h))
def risk (x : ℝ) := 1/(1+exp x)

def pot (h : ℝ) (j : ℕ) (z : ℤ) :=
  (exp (-(z:ℝ)*odds h) - exp (-(j:ℝ)*odds h)) / (exp ((j:ℝ)*odds h) - exp (-(j:ℝ)*odds h))

variable {h : ℝ} {j k : ℕ} (hp : 0 < h) (hu : h < 1) (hj : 0 < j)
include hp hu

theorem odds_pos : 0 < odds h := log_pos ((one_lt_div (by linarith : 0 < 1-h)).mpr (by linarith))

private theorem mart (j : ℕ) (z : ℤ) : mix (high h) (pot h j (z+1)) (pot h j (z-1)) = pot h j z := by
  have p : 0 < 1+h := by linarith
  have q : 0 < 1-h := by linarith
  have e : exp (odds h) = (1+h)/(1-h) := exp_log (by positivity)
  have f : exp (-(z+1:ℝ)*odds h) = exp (-(z:ℝ)*odds h) / exp (odds h) := by rw [← exp_sub]; congr 1; ring
  have g : exp (-(z-1:ℝ)*odds h) = exp (-(z:ℝ)*odds h) * exp (odds h) := by rw [← exp_add]; congr 1; ring
  simp only [mix,pot,Int.cast_add,Int.cast_sub,Int.cast_one,f,g,e,high]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]; congr 1; field_simp; ring

include hj

private theorem denom : 0 < exp ((j:ℝ)*odds h) - exp (-(j:ℝ)*odds h) := by
  rw [sub_pos,exp_lt_exp]; exact mul_lt_mul_of_pos_right (by simp [hj]) (odds_pos hp hu)

private theorem interior (z : ℤ) (l : -(j:ℤ) ≤ z) (r : z ≤ j) : 0 ≤ pot h j z ∧ pot h j z ≤ 1 := by
  have a : -(j:ℝ) ≤ (z:ℝ) := by exact_mod_cast l
  have b : (z:ℝ) ≤ j := by exact_mod_cast r
  have u := odds_pos hp hu
  constructor
  · exact div_nonneg (sub_nonneg.mpr (exp_monotone (mul_le_mul_of_nonneg_right (by linarith) u.le))) (denom hp hu hj).le
  · apply (div_le_one (denom hp hu hj)).mpr
    exact sub_le_sub (exp_monotone (mul_le_mul_of_nonneg_right (by linarith) u.le)) le_rfl

theorem start (k : ℕ) : terminal (high h) j k 0 (pot h j) = risk (j * odds h) := by
  rw [harmonic _ _ _ _ (mart hp hu j),pot,risk,div_eq_div_iff (denom hp hu hj).ne' (by positivity)]
  rw [Int.cast_zero,neg_zero,zero_mul,exp_zero,neg_mul,exp_neg]; field_simp; ring

private theorem bottom : pot h j (-(j:ℤ)) = 1 := by
  simp only [pot,Int.cast_neg,Int.cast_natCast,neg_neg,div_self (denom hp hu hj).ne']

omit hp hu hj in
private theorem zero_start (k : ℕ) (b : Bool) :
    terminal (high h) j k 0 lead = h * tosses (high h) (walk j b k 0) := by
  rw [drift _ _ _ b,show 2 * high h - 1 = h by unfold high; ring]; simp [lead]

private theorem charge (k : ℕ) (b : Bool) : h * tosses (high h) (walk j b k 0) ≤ j := by
  rw [← zero_start (h:=h) (j:=j) k b,← const (high h) j k 0 (j:ℝ)]
  exact terminal_mono (by unfold high; positivity) (by unfold high; linarith) (by omega)
    (fun i _ x => by unfold lead; exact_mod_cast x)

private theorem timeout {η : ℝ} (hk : (j:ℝ) < (k:ℝ)*h*η) : terminal (high h) j k 0 (late j) ≤ η := by
  have kn : 0 < k := by by_contra! e; rw [show k=0 by omega] at hk; push_cast at hk; linarith [Nat.cast_nonneg (α:=ℝ) j]
  have m := tail (show 0 ≤ high h by unfold high; positivity) (by unfold high; linarith) j k true 0
  have n := (mul_le_mul_of_nonneg_left m hp.le).trans (charge hp hu hj k true)
  apply le_of_mul_le_mul_left _ (show 0 < (k:ℝ)*h by positivity); linarith

private theorem err_le (k) (b : Bool) : 1 - coined (high h) (walk j b k 0) ≤
    risk (j*odds h) + terminal (high h) j k 0 (late j) := by
  rw [← outcome,← start hp hu hj,← map_add]
  apply terminal_mono (by unfold high; positivity) (by unfold high; linarith) (by omega)
  intro z l r
  have f := interior hp hu hj z l r
  simp only [Pi.add_apply,error,late]
  by_cases a : z = j
  · simp [a,pot]
  by_cases c : z = -(j:ℤ)
  · rw [if_neg a,if_pos c,if_pos (Or.inr c),c,bottom hp hu hj,add_zero]
  simp only [a,c,false_or,if_false]; split <;> linarith

private theorem time_le (k) (b : Bool) : h * tosses (high h) (walk j b k 0) ≤
    j * (1-2*risk (j*odds h)+2*terminal (high h) j k 0 (late j)) := by
  have u : terminal (high h) j k 0 lead ≤ terminal (high h) j k 0
      ((j:ℝ) • ((fun _ => (1:ℝ)) - (2:ℝ) • pot h j + (2:ℝ) • late j)) := by
    apply terminal_mono (by unfold high; positivity) (by unfold high; linarith) (by omega)
    intro z l r
    have f := interior hp hu hj z l r
    simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,lead,late]
    by_cases a : z = j
    · simp [a,pot]
    by_cases c : z = -(j:ℤ)
    · rw [if_pos (Or.inr c),c,bottom hp hu hj]; push_cast; linarith
    rw [if_neg (by tauto)]
    exact le_trans (by exact_mod_cast r : (z:ℝ) ≤ j) (le_mul_of_one_le_right (by positivity) (by linarith))
  rw [zero_start (h:=h) (j:=j) k b,map_smul,map_add,map_sub,map_smul,map_smul,const,start hp hu hj] at u
  exact u

theorem stopped {η : ℝ} (p : 0 < η) : ∃ k, let t := walk j true k 0
    1 - coined (high h) t ≤ risk (j * odds h) + η ∧ coined (low h) t ≤ risk (j * odds h) + η ∧
    h * tosses (high h) t ≤ j * (1-2*risk (j * odds h)+2*η) ∧
    h * tosses (low h) t ≤ j * (1-2*risk (j * odds h)+2*η) := by
  obtain ⟨k,hk⟩ := exists_nat_gt ((j:ℝ)/(h*η))
  rw [div_lt_iff₀ (by positivity),← mul_assoc] at hk
  have l := timeout hp hu hj hk
  have f := reflect hj (high h) k true 0
  simp only [neg_zero,compl_high,Bool.not_true] at f
  have b (x) := (err_le hp hu hj k x).trans (add_le_add_right l _)
  have c (x) := (time_le hp hu hj k x).trans (mul_le_mul_of_nonneg_left
    (add_le_add_right (mul_le_mul_of_nonneg_left l (by norm_num : (0:ℝ) ≤ 2)) _) (Nat.cast_nonneg j))
  refine ⟨k,?_⟩; dsimp only; rw [f.1,f.2]; exact ⟨b _,b _,c _,c _⟩

#print axioms stopped
end
end Controlled.Coin
