import Pure.TransportGoalTransfer
import Pure.TransportHard
import Pure.TransportCategoricalLower

/-! The pivot prior gives both dimension-sensitive terms up to K = ⌊d/2⌋.
For larger K they are bounded by twice the binary term. -/
namespace TransportGame.Pool
open Real Categorical
open scoped Classical
noncomputable section

theorem high_K {K d ε : ℝ} (pk : 0 < K) (pd : 0 < d) (dk : d ≤ 3*K)
    (he : 0 < ε) (le : ε ≤ 1/4) : goalScale K d ε ≤ 2*(K/ε^2) := by
  unfold goalScale
  rw [← mul_div_assoc]
  apply max_le
  · apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    apply le_of_pow_le_pow_left₀ (n:=3) (by decide) (by positivity)
    rw [mul_pow,mul_pow (2*K),← rpow_mul_natCast (show 0 ≤ K*d^2 by positivity),← rpow_mul_natCast he.le]
    norm_num [show (1/3:ℝ)*3 = 1 by norm_num,show (4/3:ℝ)*3 = 4 by norm_num]
    have a := pow_le_pow_left₀ pd.le dk 2
    have v : ε^2 ≤ 1/4 := by nlinarith
    have b : d^2*ε^2 ≤ (2*K)^2 := by
      linarith only [mul_le_mul a v (sq_nonneg ε) (sq_nonneg (3*K)),sq_nonneg K]
    linarith only [mul_le_mul_of_nonneg_right b (show 0 ≤ K*ε^4 by positivity),show 0 ≤ K^3*ε^4 by positivity]
  · apply div_le_div_of_nonneg_right _ (by positivity)
    exact sqrt_le_iff.mpr ⟨by positivity,by nlinarith [mul_le_mul_of_nonneg_left dk pk.le]⟩

variable {X G D : Type} [Fintype X] [Nonempty X] [Fintype G] [Nonempty G] [Fintype D] [Nontrivial D]
    {e : Audit (X × Option G) D} {ε δ B : ℝ}

private theorem binary_cost (sol : Categorical.Solves e ε δ B) (he : 0 < ε) (le : ε ≤ 1/4) (hd : δ ≤ 1/4) :
    log 4/16 * ((Fintype.card G:ℝ)/ε^2) ≤ B := by
  have sol' : Categorical.Solves e ε (1/4) B := by
    constructor
    · intro c y v fit; obtain ⟨a,b,z⟩ := sol.yes c y v fit; exact ⟨a,b,by linarith⟩
    · intro c y v far; obtain ⟨a,b,z⟩ := sol.no c y v far; exact ⟨a,b,z.trans hd⟩
  refine le_trans ?_ (Categorical.sample_lower sol' he le (by norm_num) le_rfl)
  rw [show (1:ℝ)/(1/4) = 4 by norm_num]
  have p : 0 < log 4 := log_pos (by norm_num)
  field_simp; linarith [mul_pos p (show (0:ℝ) < Fintype.card X by positivity)]

/-- One universal constant for any number of goals and any alphabet. The
same lower bound holds for multiple rows, by duplicating a single row. -/
theorem goal_lower : ∃ c : ℝ, 0 < c ∧ ∀ {X G D : Type} [Fintype X] [Nonempty X] [Fintype G]
    [Nonempty G] [Fintype D] [Nontrivial D] {e : Audit (X × Option G) D} {ε δ B : ℝ},
    Categorical.Solves e ε δ B → 0 < ε → ε ≤ 1/4 → δ ≤ 1/4 →
    c * max ((Fintype.card G:ℝ)/ε^2) (goalScale (Fintype.card G) (Fintype.card D) ε) ≤ B := by
  obtain ⟨c,hc,prior⟩ := unequal_prior
  have lg : 0 < log 4 := log_pos (by norm_num)
  refine ⟨min (c/8) (log 4/32),by positivity,?_⟩
  intro X G D _ _ _ _ _ _ e ε δ B sol he le hd
  let K := (Fintype.card G:ℝ)
  let d := (Fintype.card D:ℝ)
  have charge := binary_cost sol he le hd
  have pk : 0 < K := by unfold K; positivity
  have pd : 0 < d := by unfold d; positivity
  have nn : 0 ≤ goalScale K d ε := by unfold goalScale; positivity
  rw [mul_max_of_nonneg _ _ (by positivity)]
  refine max_le ((mul_le_mul_of_nonneg_right (le_trans (min_le_right ..) (by linarith : log 4/32 ≤ log 4/16))
    (by positivity)).trans charge) ?_
  by_cases k : Fintype.card G ≤ Fintype.card D / 2
  · let T := ⌊c * goalScale K d ε⌋₊
    let h := ⌊16*(T:ℝ)/K⌋₊
    have ka : 1 ≤ K := by unfold K; exact_mod_cast Fintype.card_pos (α:=G)
    have kb : K ≤ (↑(Fintype.card D / 2 : ℕ):ℝ) := by unfold K; exact_mod_cast k
    obtain ⟨m,w,p,q,flip,H⟩ := prior D K ε T h ka kb he le (Nat.floor_le (mul_nonneg hc.le nn)) (Nat.floor_le (by positivity))
    have cap : (T:ℝ) ≤ K*(h+1)/16 := by
      have t : 16*(T:ℝ)/K < (h:ℝ)+1 := Nat.lt_floor_add_one _
      linarith only [(div_lt_iff₀ pk).mp t]
    apply le_trans (mul_le_mul_of_nonneg_right (min_le_left ..) nn)
    have lo : c * goalScale K d ε < (T:ℝ)+1 := Nat.lt_floor_add_one _
    linarith only [lo,H.lower sol hd cap]
  · have dk : d ≤ 2*K := by unfold d K; exact_mod_cast (show Fintype.card D ≤ 2*Fintype.card G by omega)
    apply le_trans (mul_le_mul (min_le_right ..) (high_K pk pd (by linarith) he le) nn (by positivity))
    apply le_trans _ charge; unfold K; exact le_of_eq (by ring)

/-- Combined row and goal obstruction for stopped categorical tests. -/
theorem joint_lower : ∃ c : ℝ, 0 < c ∧ ∀ {X G D : Type} [Fintype X] [Nonempty X] [Fintype G]
    [Nonempty G] [Fintype D] [Nontrivial D] {e : Audit (X × Option G) D} {ε δ B : ℝ},
    Categorical.Solves e ε δ B → 0 < ε → ε ≤ 1/4 → δ ≤ 1/4 →
    c * (Fintype.card X * scale (Fintype.card D) ε +
      max ((Fintype.card G:ℝ)/ε^2) (goalScale (Fintype.card G) (Fintype.card D) ε)) ≤ B := by
  obtain ⟨a,pa,r⟩ := sample_lower
  obtain ⟨b,pb,g⟩ := goal_lower
  refine ⟨min a b/2,by positivity,?_⟩
  intro X G D _ _ _ _ _ _ e ε δ B sol he le hd
  have p := r sol he le hd; rw [mul_assoc] at p
  have s := (mul_le_mul_of_nonneg_right (min_le_left a b)
    (show 0 ≤ (Fintype.card X:ℝ) * scale (Fintype.card D) ε by unfold scale; positivity)).trans p
  have t := (mul_le_mul_of_nonneg_right (min_le_right a b)
    (show 0 ≤ max ((Fintype.card G:ℝ)/ε^2) (goalScale (Fintype.card G) (Fintype.card D) ε) by positivity)).trans (g sol he le hd)
  linarith only [s,t]

#print axioms goal_lower
#print axioms joint_lower
end
end TransportGame.Pool
