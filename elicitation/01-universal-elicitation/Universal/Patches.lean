import Universal.Sites

/-! # Local price patches and lift optima
At a lifted test point the intended color changes its second label from zero to
exactly `e i`; every other color keeps its label, even if older patches overlap.
-/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Universal.Sites

abbrev Reply := ℝ × ℝ × ℝ
abbrev Cube : Set Reply := UnitSeg ×ˢ UnitSeg ×ˢ UnitSeg

theorem zero_seg : (0 : ℝ) ∈ UnitSeg := ⟨le_rfl,zero_le_one⟩
theorem one_seg : (1 : ℝ) ∈ UnitSeg := ⟨zero_le_one,le_rfl⟩

theorem cube_compact : IsCompact Cube := isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
theorem cube_nonempty : Cube.Nonempty := ⟨(0,0,0),zero_seg,zero_seg,zero_seg⟩

def patch (m : ℕ) (r : Reply) (j : ℕ) :=
  color j = m ∧ |r.1 - c j| < 2 * e j ∧ r.2.1 < e j

def fee (m : ℕ) (r : Reply) : ℝ :=
  if h : ∃ j, patch m r j then 2 / e h.choose else 0

theorem fee_eq {m j : ℕ} {r : Reply} (h : patch m r j) : fee m r = 2 / e j := by
  have h' : ∃ j, patch m r j := ⟨j,h⟩
  have hh := h'.choose_spec
  unfold fee
  rw [dif_pos h', disjoint (hh.1.trans h.1.symm) hh.2.1 h.2.1]

theorem fee_nonneg (m : ℕ) (r : Reply) : 0 ≤ fee m r := by
  unfold fee
  split
  · exact div_nonneg (by norm_num) (ep _).le
  · exact le_rfl

theorem fee_lsc (m : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    LowerSemicontinuous (fun r => t * fee m r) := by
  intro r y hy
  change y < t * fee m r at hy
  by_cases h : ∃ j, patch m r j
  · obtain ⟨j,hj⟩ := h
    rw [fee_eq hj] at hy
    have ho : IsOpen {s | patch m s j} := by
      simp only [patch, hj.1, true_and, ofPred_and]
      exact (isOpen_lt ((continuous_fst.sub continuous_const).abs) continuous_const).inter
        (isOpen_lt continuous_snd.fst continuous_const)
    filter_upwards [ho.mem_nhds hj] with s hs
    change y < t * fee m s
    rwa [fee_eq (show patch m s j from hs)]
  · rw [fee, dif_neg h, mul_zero] at hy
    exact Eventually.of_forall fun s => hy.trans_le (mul_nonneg ht (fee_nonneg m s))

def cost (i m : ℕ) (r : Reply) :=
  (r.1 - c i)^2 + r.2.1^2 + r.2.2^2 + height i * fee m r

private theorem sq_trap {x y z : ℝ} (h : x^2 + y^2 + z^2 ≤ 0) :
    x = 0 ∧ y = 0 ∧ z = 0 := by
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  exact ⟨by_contra fun ne => by linarith [sq_pos_of_ne_zero ne],
    by_contra fun ne => by linarith [sq_pos_of_ne_zero ne],
    by_contra fun ne => by linarith [sq_pos_of_ne_zero ne]⟩

private theorem cost_base (i m : ℕ) (r : Reply) :
    (r.1 - c i)^2 + r.2.1^2 + r.2.2^2 ≤ cost i m r :=
  le_add_of_nonneg_right (mul_nonneg (hp i).le (fee_nonneg _ _))

private theorem unique_low {i m : ℕ} {r : Reply} (h : cost i m r ≤ cost i m (c i,0,0))
    (hfee : fee m (c i,0,0) ≤ fee m r) : r = (c i,0,0) := by
  simp only [cost, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add] at h
  obtain ⟨hx,hp',hq⟩ := sq_trap (x := r.1 - c i) (y := r.2.1) (z := r.2.2)
    (by linarith only [h, mul_le_mul_of_nonneg_left hfee (hp i).le])
  exact Prod.ext (sub_eq_zero.mp hx) (Prod.ext hp' hq)

/-- A different color never moves the optimal report at a lifted center. -/
theorem other {i m : ℕ} (hne : color i ≠ m) (r : Reply)
    (h : cost i m r ≤ cost i m (c i,0,0)) : r = (c i,0,0) := by
  by_cases has : ∃ j, patch m (c i,0,0) j
  · obtain ⟨j,hj⟩ := has
    obtain ⟨hij,_,hd⟩ := site_in_patch (show i ≠ j from fun he => hne (he ▸ hj.1)) hj.2.1
    have small : cost i m (c i,0,0) < e i ^ 2 := by
      simp only [cost, fee_eq hj, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add,
        height, ← mul_div_assoc]
      apply (div_lt_iff₀ (ep j)).mpr
      linarith only [mul_lt_mul_of_pos_left hij (sq_pos_of_ne_zero (ep i).ne')]
    have lt := (cost_base _ _ _).trans_lt (h.trans_lt small)
    have hu : |r.1 - c i| < e i := by
      rw [← abs_of_pos (ep i), ← sq_lt_sq]
      linarith only [lt, sq_nonneg r.2.1, sq_nonneg r.2.2]
    have hq : |r.2.1| < e i := by
      rw [← abs_of_pos (ep i), ← sq_lt_sq]
      linarith only [lt, sq_nonneg (r.1 - c i), sq_nonneg r.2.2]
    have hr : patch m r j := ⟨hj.1,by linarith only [abs_sub_le r.1 (c i) (c j),hu,hd,ep i],
      by linarith only [hq, le_abs_self r.2.1,hij,ep i]⟩
    exact unique_low h (by rw [fee_eq hj, fee_eq hr])
  · exact unique_low h (by rw [fee, dif_neg has]; exact fee_nonneg _ _)

/-- The site's own color selects the exposed edge of its patch. -/
theorem own (i : ℕ) (r : Reply) (h : cost i (color i) r ≤ cost i (color i) (c i,e i,0)) :
    r = (c i,e i,0) := by
  have hit : |c i - c i| < 2 * e i := by rw [sub_self, abs_zero]; linarith [ep i]
  have hs : ¬∃ j, patch (color i) (c i,e i,0) j := by
    rintro ⟨j,hj⟩
    have he := disjoint hj.1 hj.2.1 hit
    exact (ne_of_lt hj.2.2) (congrArg e he.symm)
  have hc : cost i (color i) (c i,e i,0) = e i ^ 2 := by simp [cost,fee,hs]
  rw [hc] at h
  have lt := (cost_base _ _ _).trans h
  have hu : |r.1 - c i| < 2 * e i := by
    have hl : (r.1 - c i)^2 ≤ e i ^ 2 := by linarith [sq_nonneg r.2.1, sq_nonneg r.2.2]
    rw [sq_le_sq, abs_of_pos (ep i)] at hl
    linarith [ep i]
  have hh : e i ≤ r.2.1 := by
    by_contra! he
    have hr : patch (color i) r i := ⟨rfl,hu,he⟩
    have hx : height i * fee (color i) r = 2 * e i ^ 2 := by
      rw [fee_eq hr, height, ← mul_div_assoc, div_eq_iff (ep i).ne']
      ring
    unfold cost at h
    linarith [sq_nonneg (r.1 - c i),sq_nonneg r.2.1,sq_nonneg r.2.2,sq_pos_of_ne_zero (ep i).ne']
  have hp' := pow_le_pow_left₀ (ep i).le hh 2
  have hq : r.2.1 = e i := le_antisymm
    (le_of_sq_le_sq (by linarith [sq_nonneg (r.1 - c i),sq_nonneg r.2.2]) (ep i).le) hh
  obtain ⟨hx,_,hz'⟩ := sq_trap (x := r.1 - c i) (y := 0) (z := r.2.2) (by linarith)
  exact Prod.ext (sub_eq_zero.mp hx) (Prod.ext hq hz')

end Universal.Sites
