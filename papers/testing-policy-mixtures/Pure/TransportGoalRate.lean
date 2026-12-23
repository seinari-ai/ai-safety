import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! One heavy-bin frequency for a full tape of length T and a thinned
tape of length h ≤ 16T/K. The product budget controls each tape as K ≤ N. -/
namespace TransportGame.Pool.Odds
open Real

private theorem cube_third {x : ℝ} (hx : 0 < x) (k : ℕ) :
    (x ^ ((k:ℝ)/3)) ^ (3:ℕ) = x ^ k := by
  rw [← rpow_mul_natCast hx.le,show ((k:ℝ)/3)*(↑(3:ℕ):ℝ) = k by push_cast; ring,rpow_natCast]

private theorem rateCore : ∃ c : ℝ, 0 < c ∧ ∀ (d N K L ε : ℝ) (T h : ℕ),
    1 ≤ N → N ≤ d → d ≤ 3*N → 1 ≤ K → 1 ≤ L → K*L ≤ N → 0 < ε → ε ≤ 1/4 →
    (T:ℝ) ≤ c * max ((K*L*d^2)^(1/3:ℝ)/ε^(4/3:ℝ)) (√(K*L*d)/ε^2) → (h:ℝ) ≤ 16*T/K → L ≤ max 1 (T:ℝ) →
    ∃ t : ℝ, 1/N ≤ t ∧ t ≤ 1 ∧ t*L ≤ 1 ∧ (512*T:ℝ)*(t-1/N) ≤ 1 ∧ (512*h:ℝ)*(t-1/N) ≤ 1 ∧
      (512*T:ℝ)*ε^2*(1/N)^2/t ≤ 1/18 ∧ (512*h:ℝ)*ε^2*(1/N)^2/t ≤ 1/18 ∧
      10^14*N^2*t*((512*T:ℝ)*ε^2*(1/N)^2/t)*((512*h:ℝ)*ε^2*(1/N)^2/t) ≤ L := by
  refine ⟨1/(8192*2*10^7),by norm_num,?_⟩
  intro d N K L ε T h hN lo hi k l1 kn he _ cap thin lt
  have pl := zero_lt_one.trans_le l1
  have ln : L ≤ N := (le_mul_of_one_le_left pl.le k).trans kn
  have lr : 1/N*L ≤ 1 := by rw [one_div,inv_mul_le_iff₀ (zero_lt_one.trans_le hN), mul_one]; exact ln
  have n := zero_lt_one.trans_le hN
  have p := n.trans_le lo
  have pk := zero_lt_one.trans_le k
  have r : 1/N ≤ 1 := (div_le_iff₀ n).mpr (by simpa)
  rw [le_div_iff₀ pk] at thin
  by_cases z : T = 0
  · have hz : h = 0 := by
      rw [z,Nat.cast_zero,mul_zero] at thin
      exact Nat.eq_zero_of_not_pos fun pos => thin.not_gt (by positivity)
    exact ⟨1/N,le_rfl,r,lr,by simp [z],by simp [hz],by simp [z],by simp [hz],by simpa [z] using pl.le⟩
  let H : ℝ := 8192*T
  have a : 1 ≤ H := by
    have m : (1:ℝ) ≤ T := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr z
    unfold H; linarith
  have b := zero_lt_one.trans_le a
  let t := max (1/N) (1/H)
  have u : 1/N ≤ t := le_max_left _ _
  have v : 1/H ≤ t := le_max_right _ _
  have tp := (one_div_pos.mpr n).trans_le u
  have gain : K*L ≤ N^2*t := kn.trans (by linarith [mul_le_mul_of_nonneg_right ((div_le_iff₀ n).mp u) n.le])
  have target : 10^14 * H^2 * ε^4 ≤ K*L*N^2*t := by
    have small : H*(2*10^7) ≤ max ((K*L*d^2)^(1/3:ℝ)/ε^(4/3:ℝ)) (√(K*L*d)/ε^2) := by
      unfold H; linarith only [cap]
    rcases le_max_iff.mp small with l|l
    · have f := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (rpow_pos_of_pos he _)).mp l) 3
      have g := cube_third (show 0 < K*L*d^2 by positivity) 1; have j := cube_third he 4
      push_cast at g j; rw [mul_pow,g,pow_one,j] at f
      have dt := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.le hi 2) (show 0 ≤ K*L*t by positivity)
      have ht := mul_le_mul_of_nonneg_right ((div_le_iff₀ b).mp v) (show 0 ≤ H^2*ε^4 by positivity)
      linarith only [mul_le_mul_of_nonneg_right f tp.le,dt,ht,show 0 ≤ K*L*N^2*t by positivity]
    · have f := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).mp l) 2
      rw [sq_sqrt (by positivity)] at f
      have nt := mul_le_mul_of_nonneg_right ((div_le_iff₀ n).mp u) (show 0 ≤ K*L*N by positivity)
      linarith only [f,nt,mul_le_mul_of_nonneg_left hi (mul_pos pk pl).le,show 0 ≤ K*L*N by positivity]
  have high : (512*T:ℝ) ≤ H := by unfold H; linarith
  have low : (512*h:ℝ)*K ≤ H := by unfold H; linarith
  have both := (le_mul_of_one_le_right (by positivity : (0:ℝ) ≤ 512*h) k).trans low
  have time : H*(t-1/N) ≤ 1 := by
    rcases max_choice (1/N) (1/H) with e|e
    · change t = _ at e; simp [e]
    · change t = _ at e; rw [e,mul_sub,mul_one_div_cancel b.ne']; exact sub_le_self _ (by positivity)
  let X := H*ε^2*(1/N)^2/t
  have total : 10^14*N^2*t*X^2 ≤ K*L := by unfold X; field_simp; linarith only [target]
  have tiny : X ≤ 1/18 := by
    have l : 10^14*X^2 ≤ 1 := le_of_mul_le_mul_left (by
      rw [mul_one]; linarith only [mul_le_mul_of_nonneg_right gain (show 0 ≤ 10^14*X^2 by positivity),total]) (mul_pos pk pl)
    exact le_of_sq_le_sq (by linarith only [l]) (by norm_num)
  have pos := sub_nonneg.mpr u
  have hl : L ≤ H := lt.trans (max_le a (by unfold H; linarith))
  have tl : t*L ≤ 1 := by
    unfold t; rw [max_mul_of_nonneg _ _ pl.le,one_div H,max_le_iff,inv_mul_le_iff₀ b,mul_one]; exact ⟨lr,hl⟩
  refine ⟨t,u,max_le r ((div_le_iff₀ b).mpr (by simpa)),tl,
    (mul_le_mul_of_nonneg_right high pos).trans time,(mul_le_mul_of_nonneg_right both pos).trans time,
    le_trans ?_ tiny,le_trans ?_ tiny,?_⟩
  · unfold X; gcongr
  · unfold X; gcongr
  · apply le_of_mul_le_mul_right _ pk; rw [mul_comm L K]
    apply le_trans _ total
    rw [sq X,← mul_assoc]; unfold X
    rw [mul_assoc _ (_/t) K,div_mul_eq_mul_div,show 512*(h:ℝ)*ε^2*(1/N)^2*K = 512*h*K*ε^2*(1/N)^2 by ring]
    gcongr

theorem rateL : ∃ c : ℝ, 0 < c ∧ ∀ (d N K L ε : ℝ) (T h : ℕ),
    1 ≤ N → N ≤ d → d ≤ 3*N → 1 ≤ K → 1 ≤ L → K*L ≤ N → 0 < ε → ε ≤ 1/4 →
    (T:ℝ) ≤ c * max ((K*L*d^2)^(1/3:ℝ)/ε^(4/3:ℝ)) (√(K*L*d)/ε^2) → (h:ℝ) ≤ 16*T/K → L ≤ (T:ℝ) →
    ∃ t : ℝ, 1/N ≤ t ∧ t ≤ 1 ∧ t*L ≤ 1 ∧ (512*T:ℝ)*(t-1/N) ≤ 1 ∧ (512*h:ℝ)*(t-1/N) ≤ 1 ∧
      (512*T:ℝ)*ε^2*(1/N)^2/t ≤ 1/18 ∧ (512*h:ℝ)*ε^2*(1/N)^2/t ≤ 1/18 ∧
      10^14*N^2*t*((512*T:ℝ)*ε^2*(1/N)^2/t)*((512*h:ℝ)*ε^2*(1/N)^2/t) ≤ L := by
  obtain ⟨c,pc,f⟩ := rateCore
  exact ⟨c,pc,fun d N K L ε T h a b g i j k e l u v w => f d N K L ε T h a b g i j k e l u v (le_max_of_le_right w)⟩

theorem rateK : ∃ c : ℝ, 0 < c ∧ ∀ (d N K ε : ℝ) (T h : ℕ),
    1 ≤ N → N ≤ d → d ≤ 3*N → 1 ≤ K → K ≤ N → 0 < ε → ε ≤ 1/4 →
    (T:ℝ) ≤ c * max ((K*d^2)^(1/3:ℝ)/ε^(4/3:ℝ)) (√(K*d)/ε^2) → (h:ℝ) ≤ 16*T/K →
    ∃ t : ℝ, 1/N ≤ t ∧ t ≤ 1 ∧ (512*T:ℝ)*(t-1/N) ≤ 1 ∧ (512*h:ℝ)*(t-1/N) ≤ 1 ∧
      (512*T:ℝ)*ε^2*(1/N)^2/t ≤ 1/18 ∧ (512*h:ℝ)*ε^2*(1/N)^2/t ≤ 1/18 ∧
      10^14*N^2*t*((512*T:ℝ)*ε^2*(1/N)^2/t)*((512*h:ℝ)*ε^2*(1/N)^2/t) ≤ 1 := by
  obtain ⟨c,pc,f⟩ := rateCore
  refine ⟨c,pc,?_⟩
  intro d N K ε T h a b g i k e l u v
  obtain ⟨t,r,s,_,q⟩ := f d N K 1 ε T h a b g i le_rfl (by simpa using k) e l (by simpa only [mul_one] using u) v (le_max_left _ _)
  exact ⟨t,r,s,q⟩

#print axioms rateL
#print axioms rateK
end TransportGame.Pool.Odds
