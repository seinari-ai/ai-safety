import Pure.TransportEndpointEvent
import Pure.TransportOneRowRate
import Pure.TransportFullTail

/-! Pay the reserve, compensated increments and clock rounding out of the
same horizon price as the signal. -/
namespace TransportGame.Pool.OneRow
open Real
noncomputable section

private theorem rounding {M T d z : ℝ} (hm : 4 ≤ M) (hz : 1 ≤ z) (ht : z ≤ T) (dp : 0 ≤ d) (hd : d ≤ M)
    (mesh : (d+T+1)*T/M ≤ exp (-z)) :
    M*T*((d+4)/M^2) + d*(1/M^2)+3*(M*(M*T))*(1/M^2)^2 ≤ 9 := by
  have mp : 0 < M := by linarith
  have tp : 0 < T := by linarith
  have h := (div_le_iff₀ mp).mp (mesh.trans (exp_le_one_iff.mpr (by linarith)))
  have a : T ≤ M := by nlinarith [mul_nonneg dp tp.le]
  have b : d*T ≤ M := by nlinarith
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_right b mp.le,mul_le_mul_of_nonneg_right a mp.le,
    hd,a,show M ≤ M^2 by nlinarith]

theorem gap (G D : Type) [Fintype G] [Fintype D] {M T : ℕ} {ε z : ℝ}
    (hm : 4 ≤ (M:ℝ)) (hz : 1 ≤ z) (ht : z ≤ T)
    (price : funded (Fintype.card G) (Fintype.card D) ε T z)
    (hd : (Fintype.card D:ℝ) ≤ M) (mesh : (Fintype.card D+T+1:ℝ)*T/M ≤ exp (-z)) :
    32*√(Fintype.card G*T*z)+Reserve.budget G M (M*T) z + 22*√T*√z +
    ((M*T:ℕ):ℝ)*((Fintype.card D+4:ℝ)/(M:ℝ)^2) + Fintype.card D*(1/(M:ℝ)^2)+
    3*((M*(M*T):ℕ):ℝ)*(1/(M:ℝ)^2)^2 ≤ 2*goal G D T z ε := by
  have mp : 0 < (M:ℝ) := by linarith
  have zp : 0 < z := by linarith
  obtain ⟨fund,main⟩ := price
  unfold load at fund main
  have k : 1048578*√(Fintype.card G:ℝ) ≤ √T := by
    linarith only [fund,sqrt_nonneg (Fintype.card G:ℝ),sqrt_nonneg (Fintype.card G+2:ℝ),sqrt_nonneg z,sqrt_nonneg (Fintype.card G*z)]
  have r : 65536*√z ≤ √T := by
    linarith only [fund,sqrt_nonneg (Fintype.card G:ℝ),sqrt_nonneg (Fintype.card G+2:ℝ),sqrt_nonneg z,sqrt_nonneg (Fintype.card G*z)]
  have a := mul_le_mul_of_nonneg_right k (sqrt_nonneg (Fintype.card G:ℝ))
  have b := mul_le_mul_of_nonneg_right r (sqrt_nonneg z)
  rw [mul_assoc,← sq,sq_sqrt (by positivity)] at a b
  have round := rounding hm hz ht (Nat.cast_nonneg _) hd mesh
  have c := le_mul_of_one_le_right (sqrt_nonneg (T:ℝ)) (one_le_sqrt.mpr hz)
  have v : 1 ≤ √(T:ℝ) := one_le_sqrt.mpr (hz.trans ht)
  unfold Reserve.budget Reserve.center goal Crossing.endpointNoise
  push_cast; rw [mul_div_cancel_left₀ _ mp.ne']
  rw [show (Fintype.card G:ℝ)*T*z = Fintype.card G*z*T by ring,
    sqrt_mul (by positivity : 0 ≤ (Fintype.card G:ℝ)*z),sqrt_mul (Nat.cast_nonneg (Fintype.card G)) (T:ℝ)]
  linarith only [main,round,a,b,c,v,zp]

#print axioms gap
end
end TransportGame.Pool.OneRow
