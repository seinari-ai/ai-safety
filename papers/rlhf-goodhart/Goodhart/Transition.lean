import Goodhart.Dominance

/-! A finite, exact data boundary for both KL and best-of-N turnover. The threshold in
comparisons can be computed by the likelihood recursion without optimization over policies. -/

noncomputable section
namespace Goodhart.Stakes
open Walk Filter Topology Set
variable (R : Stakes) (c σ : Rate)

lemma high_error (n : ℕ) : R.high (accuracy c σ n) = R.a - (R.a+R.b)*(1-accuracy c σ n) := by
  unfold high; ring

lemma high_mono : Monotone (fun n => R.high (accuracy c σ n)) := by
  intro m n h
  exact sub_le_sub
    (mul_le_mul_of_nonneg_left (V_mono_samples guess c σ (1/2) (1/2) h) (add_pos R.pos R.bpos).le) le_rfl

lemma eventually_high (hc : 0 < c.val) (hs : σ.val < 1-σ.val) :
    ∃ n, 0 ≤ R.high (accuracy c σ n) := by
  have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (affinity_nonneg c σ)
    (affinity_lt c σ hc hs)).const_mul ((R.a+R.b)/2)
  rw [mul_zero] at h
  obtain ⟨n,hn⟩ := (h.eventually_lt_const R.pos).exists
  refine ⟨n,?_⟩
  rw [high_error,error_eq]
  linarith [mul_le_mul_of_nonneg_left (upper c σ n) (add_pos R.pos R.bpos).le]

def enough (hc : 0 < c.val) (hs : σ.val < 1-σ.val) := Nat.find (R.eventually_high c σ hc hs)

lemma turnover_iff (hc : 0 < c.val) (hs : σ.val < 1-σ.val) (n : ℕ) :
    R.high (accuracy c σ n) < 0 ↔ n < R.enough c σ hc hs := by
  constructor
  · intro h; apply lt_of_not_ge; intro he
    exact h.not_ge ((Nat.find_spec (R.eventually_high c σ hc hs)).trans (R.high_mono c σ he))
  · intro h; exact lt_of_not_ge (Nat.find_min (R.eventually_high c σ hc hs) h)

theorem data_boundary (hc : 0 < c.val) (hs : σ.val < 1-σ.val) (n : ℕ) :
    n < R.enough c σ hc hs ↔ 2*R.a < (R.a+R.b)*risk c σ n 1 1 := by
  rw [← R.turnover_iff,high_error,error_eq]; constructor <;> intro h <;> linarith

theorem brackets (h : c.val ≤ 2/3) (hc : 0 < c.val) (hs : σ.val < 1-σ.val) (n : ℕ) :
    (64*R.a < (R.a+R.b)*Walk.information c σ n → n < R.enough c σ hc hs) ∧
    (3*(R.a+R.b)*Walk.information c σ n ≤ 2*R.a → R.enough c σ hc hs ≤ n) := by
  have he := universal c σ h hs.le n
  have ha := add_pos R.pos R.bpos
  rw [← not_lt (a:=n),← R.turnover_iff,high_error]
  constructor <;> intro hh <;> linarith [mul_le_mul_of_nonneg_left he.1 ha.le,mul_le_mul_of_nonneg_left he.2 ha.le]

variable (S : Source)

/-- At any positive sample count either *both* curves turn, or *both* curves rise to their
own respective saturation. The shared criterion is the same concrete, computable test. -/
theorem joint_turn (hc : 0 < c.val) (hs : σ.val < 1-σ.val) (n : ℕ) (hn : 0 < n) :
    let u := accuracy c σ n
    let B := R.enough c σ hc hs
    (n < B → (∃ z ∈ Ioo (0:ℝ) 1, R.D S u z z = 0 ∧ S.pressure z ∈ Ioo 0 S.limitK ∧
      ∀ (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L), K < L → L ≤ S.limitK →
        (L ≤ S.pressure z → R.naive S u K hK < R.naive S u L hL) ∧
        (S.pressure z ≤ K → R.naive S u L hL < R.naive S u K hK)) ∧
      ∀ m, (R.search S u m < R.search S u (m+1) ↔ (m:ℝ) < R.turnN S u) ∧
        (R.search S u (m+1) < R.search S u m ↔ R.turnN S u < (m:ℝ))) ∧
    (B ≤ n → (∀ (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L), K < L → L ≤ S.limitK →
      R.naive S u K hK < R.naive S u L hL) ∧ StrictMono (R.search S u)) := by
  have ht := accuracy_strict hc hs hn
  constructor
  · intro h
    have hh := (R.turnover_iff c σ hc hs n).mpr h
    exact ⟨R.collapse S _ ht hh,R.search_turn S _ ht hh⟩
  · intro h
    have hh := not_lt.mp (mt (R.turnover_iff c σ hc hs n).mp h.not_gt)
    exact ⟨fun _ _ => R.no_collapse S _ ht hh,R.search_rises S _ ht hh⟩

/-- A collapse below the reference has a precise radius, later than the peak. -/
theorem crossing (u : ℝ) (hu : 1/2 < u) (hh : R.high u < R.baseline S) :
    let z := (R.baseline S-R.high u)/(R.baseline S-R.low u)
    z ∈ Ioo (0:ℝ) 1 ∧ S.pressure z ∈ Ioo 0 S.limitK ∧
    ∀ (K : ℝ) (hK : 0 ≤ K), R.naive S u K hK < R.baseline S ↔ S.pressure z < K := by
  intro z
  have hp := sub_pos.mpr ((R.score_gap hu).trans hh)
  have hz : z ∈ Ioo (0:ℝ) 1 := ⟨div_pos (sub_pos.mpr hh) hp,(div_lt_one hp).mpr (by linarith [R.score_gap hu])⟩
  have h₀ := S.pressure_strict (Ioo_subset_Icc_self hz) (right_mem_Icc.mpr zero_le_one) hz.2
  have h₁ := S.pressure_strict (left_mem_Icc.mpr zero_le_one) (Ioo_subset_Icc_self hz) hz.1
  rw [S.pressure_one] at h₀; rw [S.pressure_zero] at h₁
  refine ⟨hz,⟨h₀,h₁⟩,fun K hK => ?_⟩
  have e : S.atK K hK < z ↔ S.pressure z < K := by
    rw [S.inv_order (S.atK_mem hK) (Ioo_subset_Icc_self hz),S.atK_spec,lt_min_iff,and_iff_left h₁]
  rw [below_ref]
  constructor
  · intro h; apply e.mp; unfold z; rw [lt_div_iff₀ hp]; linarith [h.2]
  · intro h; refine ⟨h₀.trans h,?_⟩
    have he := (lt_div_iff₀ hp).mp (e.mpr h); linarith

end Goodhart.Stakes
