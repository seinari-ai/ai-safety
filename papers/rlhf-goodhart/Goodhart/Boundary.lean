import Goodhart.ExampleCollapse

/-! An executable integer recurrence for rational channels. The index k is an absolute
vote margin. One cancelling pair contributes the common likelihood factor Y*Z. -/
namespace Goodhart
namespace Walk

def margin (X Y Z : ℕ) : ℕ → ℕ → ℕ
  | 0,k => Z^k
  | n+1,0 => X*margin X Y Z n 0 + 2*margin X Y Z n 1
  | n+1,k+1 => X*margin X Y Z n (k+1) + margin X Y Z n (k+2) + Y*Z*margin X Y Z n k

variable (c σ : Rate) (T X Y Z : ℕ)

private lemma weighted (hX : (T:ℝ)*(1-c.val) = X) (hY : (T:ℝ)*c.val*(1-σ.val) = Y)
    (hZ : (T:ℝ)*c.val*σ.val = Z) (n : ℕ) (x y : ℝ) :
    (T:ℝ) * risk c σ (n+1) x y = (X:ℝ)*risk c σ n x y +
      risk c σ n (Y*x) (Z*y) + risk c σ n (Z*x) (Y*y) := by
  have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) T) c.property.1
  rw [risk_step,← hX,← hY,← hZ,mul_assoc _ (1-σ.val),mul_assoc _ σ.val,
    mul_assoc _ σ.val,mul_assoc _ (1-σ.val),risk_scale _ _ _ _ _ hn,risk_scale _ _ _ _ _ hn]
  ring

theorem margin_spec (hX : (T:ℝ)*(1-c.val) = X) (hY : (T:ℝ)*c.val*(1-σ.val) = Y)
    (hZ : (T:ℝ)*c.val*σ.val = Z) (hz : Z ≤ Y) (n k : ℕ) :
    (margin X Y Z n k : ℝ) = (T:ℝ)^n * risk c σ n ((Y:ℝ)^k) ((Z:ℝ)^k) := by
  induction n generalizing k with
  | zero =>
    rw [zero,min_eq_right (pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hz) _)]
    simp [margin]
  | succ n ih =>
    rw [pow_succ,mul_assoc,weighted c σ T X Y Z hX hY hZ]
    cases k with
    | zero =>
      simp only [margin,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,ih,pow_zero,pow_one,mul_one]
      rw [swap _ _ n (Z:ℝ) (Y:ℝ)]
      ring
    | succ k =>
      have h (a b : ℝ) : a*b^(k+1) = (a*b)*b^k := by ring
      rw [h Z Y,h Y Z,mul_comm (Z:ℝ) (Y:ℝ),risk_scale _ _ _ _ _ (by positivity : 0 ≤ (Y:ℝ)*Z),
        ← pow_succ' (Y:ℝ),← pow_succ' (Z:ℝ)]
      simp only [margin,Nat.cast_add,Nat.cast_mul,ih]
      ring

theorem margin_error (hT : 0 < T) (hX : (T:ℝ)*(1-c.val) = X) (hY : (T:ℝ)*c.val*(1-σ.val) = Y)
    (hZ : (T:ℝ)*c.val*σ.val = Z) (hz : Z ≤ Y) (n : ℕ) :
    1 - accuracy c σ n = (margin X Y Z n 0 : ℝ) / (2*(T:ℝ)^n) := by
  rw [margin_spec c σ T X Y Z hX hY hZ hz,error_eq,pow_zero,pow_zero]
  field_simp

end Walk
noncomputable section
namespace ExampleCollapse

private lemma error (n : ℕ) : 1 - accuracy c σ n =
    (Walk.margin 294 29 13 n 0 : ℝ) / (2*336^n) := by
  have h := Walk.margin_error c σ 336 294 29 13 (by decide) (by rw [coverage]; norm_num)
    (by rw [coverage]; norm_num [σ]) (by rw [coverage]; norm_num [σ]) (by decide) n
  norm_num at h
  exact h

theorem cutoff (hc : 0 < c.val) (hs : σ.val < 1-σ.val) : R.enough c σ hc hs = 12 := by
  have h₁ : 11 < R.enough c σ hc hs := by
    rw [← R.turnover_iff,R.high_error,error,show Walk.margin 294 29 13 11 0 =
      4200059206530614286980197056 by decide]
    norm_num [R]
  have h₂ : ¬ 12 < R.enough c σ hc hs := by
    rw [← R.turnover_iff,R.high_error,error,show Walk.margin 294 29 13 12 0 =
      1376763185724117589985761270656 by decide]
    norm_num [R]
  omega

def equalCost : Stakes := ⟨1,1,by norm_num,by norm_num⟩

theorem matched : R.high u < 0 ∧ 0 < equalCost.high u ∧ StrictMono (equalCost.search S u) ∧
    ∀ K L hK hL, K < L → L ≤ S.limitK → equalCost.naive S u K hK < equalCost.naive S u L hL := by
  have hh : 0 < equalCost.high u := by rw [learned]; norm_num [equalCost,Stakes.high]
  exact ⟨by rw [top]; norm_num,hh,equalCost.search_rises S u better hh.le,
    fun _ _ => equalCost.no_collapse S u better hh.le⟩
end ExampleCollapse
end
end Goodhart
