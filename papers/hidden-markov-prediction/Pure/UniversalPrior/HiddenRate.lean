import Pure.UniversalPrior.HiddenHorizon
import Pure.UniversalPrior.HiddenGraph

/-! Certified finite truncation. If each positive edge has mass at least p,
then every block of |S|−1 transitions sheds at least a p^(|S|−1) fraction
of the largest remaining error. Initial probabilities need no lower bound. -/
namespace UniversalPrior.Hidden
open Weak MeasureTheory Finset
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)
noncomputable section

private def rem (n : ℕ) (s : S) := diffuse (fromState c s) - reached c n s

private theorem rem_mono (n : ℕ) (s : S) : rem c (n+1) s ≤ rem c n s := by
  unfold rem reached
  rw [sum_range_succ _ (n+1)]
  exact sub_le_sub_left (le_add_of_nonneg_right (firstAt_nonneg _ _ _)) _

private theorem rem_closed {s : S} (hc : Closed c s) (n : ℕ) : rem c n s ≤ 0 := by
  rw [rem,diffuse_closed c s hc,sub_nonpos]
  split
  · next hs => exact (reached_one c ⟨hc,hs⟩ n).ge
  · exact sum_nonneg fun _ _ => firstAt_nonneg _ _ _

private theorem rem_step (n : ℕ) (s : S) (a : ℝ) :
    a - rem c (n+1) s = ∑ b, ∑ t, c.step s b t * (a - rem c n t) := by
  rw [rem,diffuse_step,reached_step]
  simp only [rem,mul_sub,sum_sub_distrib,← sum_mul,c.sum,one_mul]

variable {p : ℝ} (hp : 0 ≤ p) (hl : p ≤ 1) (edge : ∀ s b t, 0 < c.step s b t → p ≤ c.step s b t)
include hp hl edge

private theorem along {u v : S} {m : ℕ} (h : within (Edge c) u v m)
    {n : ℕ} {a d : ℝ} (bd : ∀ s, rem c n s ≤ a) (hd : 0 ≤ d) (hv : d ≤ a - rem c n v) :
    p^m*d ≤ a - rem c (n+m) u := by
  induction m generalizing n v d with
  | zero => simpa [show u = v from h] using hv
  | succ m ih =>
    rcases h with h|⟨w,h,b,hb⟩
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hp hl (Nat.le_succ _)) hd).trans
        ((ih h bd hd hv).trans (sub_le_sub_left (rem_mono c _ _) _))
    have gain : p*d ≤ a - rem c (n+1) w := by
      rw [rem_step]
      have pos (e t) := mul_nonneg (step_nonneg c w e t) (sub_nonneg.mpr (bd t))
      exact (mul_le_mul (edge w b v hb) hv hd hb.le).trans
        ((single_le_sum (fun t _ => pos b t) (mem_univ v)).trans
          (single_le_sum (fun e _ => sum_nonneg (fun t _ => pos e t)) (mem_univ b)))
    rw [pow_succ,mul_assoc,show n+m.succ = n+1+m by omega]
    exact ih h (fun t => (rem_mono c n t).trans (bd t)) (mul_nonneg hp hd) gain

theorem finite_error (k : ℕ) :
    0 ≤ diffuse c - hitBefore c (k*(Fintype.card S-1)+1) ∧
    diffuse c - hitBefore c (k*(Fintype.card S-1)+1) ≤ (1 - p^(Fintype.card S-1))^k := by
  let m := Fintype.card S-1
  have r := sub_nonneg.mpr (pow_le_one₀ hp hl (n := m))
  have bound (k : ℕ) (s : S) : rem c (k*m) s ≤ (1-p^m)^k := by
    induction k generalizing s with
    | zero =>
      rw [pow_zero,rem]
      exact (sub_le_self _ (sum_nonneg fun _ _ => firstAt_nonneg _ _ _)).trans measureReal_le_one
    | succ k ih =>
      obtain ⟨t,ht,hc⟩ := terminal c s
      have e := along c hp hl edge ((reach_iff c _ _).mp ht) ih (pow_nonneg r k)
        (by linarith [rem_closed c hc (k*m)])
      rw [Nat.succ_mul,pow_succ]; change p^m * _ ≤ _ at e; linarith
  constructor
  · rw [sub_nonneg,hitBefore,← (diffuse_hasSum c).tsum_eq]
    exact (diffuse_hasSum c).summable.sum_le_tsum _ (fun j _ => firstEntry_nonneg _ _)
  rw [hitBefore_initial,diffuse_initial,← sum_sub_distrib]
  apply le_trans (b := ∑ s, c.initial s * (1-p^m)^k)
  · exact sum_le_sum fun s _ => by rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (bound k s) (init_nonneg _ _)
  · rw [← sum_mul,c.init_sum,one_mul]

omit hp hl edge in
private theorem half (j : ℕ) : (1-1/(2:ℝ)^j)^(2^j : ℕ) ≤ 1/2 := by
  let t : ℝ := 1/(2:ℝ)^j
  have ht : 0 ≤ t := by unfold t; positivity
  have n : 0 ≤ 1-t := sub_nonneg.mpr (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
  have le : 2 ≤ (1+t)^(2^j : ℕ) := by
    refine le_trans ?_ (one_add_mul_le_pow (by linarith : -2 ≤ t) (2^j))
    unfold t; push_cast; field_simp; norm_num
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
  apply (mul_le_mul_of_nonneg_left le (pow_nonneg n _)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg n (by positivity)) (by nlinarith [sq_nonneg t])

omit hp hl edge in
theorem finite_dyadic {L : ℕ} (lower : ∀ s b t, 0 < c.step s b t → 1/(2:ℝ)^L ≤ c.step s b t)
    (r : ℕ) : let m := Fintype.card S-1
              let n := 2^(L*m) * r * m + 1
              0 ≤ diffuse c - hitBefore c n ∧ diffuse c - hitBefore c n ≤ 1/(2:ℝ)^r := by
  let m := Fintype.card S-1
  have le : 1/(2:ℝ)^L ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
  obtain ⟨lo,hi⟩ := finite_error c (by positivity) le lower (2^(L*m) * r)
  refine ⟨lo,hi.trans ?_⟩
  rw [one_div_pow,← pow_mul (2:ℝ) L m,pow_mul _ (2^(L*m) : ℕ) r,← one_div_pow (2:ℝ) r]
  exact pow_le_pow_left₀ (pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀
    (one_le_pow₀ (by norm_num)) (by positivity))) _) (half _) _

#print axioms finite_error
#print axioms finite_dyadic
end
end UniversalPrior.Hidden
