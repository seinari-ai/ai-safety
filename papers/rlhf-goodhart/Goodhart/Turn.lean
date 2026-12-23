import Goodhart.Pressure

/-! Exact turnover of learned ordinal KL optimization. This compares any two pressures, not
just derivatives at the endpoints. Falling below the reference has its own threshold. -/

noncomputable section
namespace Goodhart
open Set
namespace Source
variable (S : Source)

lemma inv_order {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x < y ↔ S.pressure y < S.pressure x := by
  refine ⟨S.pressure_strict hx hy, fun h => ?_⟩
  by_contra! hn
  exact h.not_ge (S.pressure_strict.antitoneOn hy hx hn)

lemma inv_le {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    x ≤ y ↔ S.pressure y ≤ S.pressure x := by
  rw [← not_lt, S.inv_order hy hx, not_lt]

lemma inv_strict {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (h : K < L) (hs : L ≤ S.limitK) :
    S.atK L hL < S.atK K hK := by
  rw [S.inv_order (S.atK_mem hL) (S.atK_mem hK), atK_spec, atK_spec,
    min_eq_left (h.le.trans hs), min_eq_left hs]; exact h

end Source

namespace Stakes
variable (R : Stakes) (S : Source) (u : ℝ)

def naive (K : ℝ) (hK : 0 ≤ K) := R.result (S.path (S.atK K hK)) u

theorem naive_exact (K : ℝ) (hK : 0 ≤ K) (c σ : Rate) (n : ℕ) :
    ((signal c σ).passive (R.payoff (ranking (S.path (S.atK K hK)))) n).Exact
      (R.naive S (accuracy c σ n) K hK) := R.ranking_exact _ (S.path_order (S.atK_mem hK)) _ _ _

lemma naive_zero : R.naive S u 0 le_rfl = R.baseline S := by
  rw [naive, S.atK_zero, S.path_one, result_ref]

lemma naive_limit {K : ℝ} (hK : 0 ≤ K) (hs : S.limitK ≤ K) :
    R.naive S u K hK = R.high u := by
  rw [naive, S.atK_saturated hK hs, S.path_zero]; simp [result]

/-- Secant sign polynomial. Its diagonal is the derivative test in compact coordinates. -/
def D (x y : ℝ) := S.safe * R.high u + S.r * (R.high u - R.low u) * (x+y) - S.safe * R.low u * x*y

theorem secant {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    R.result (S.path x) u - R.result (S.path y) u =
      S.r*(y-x)*R.D S u x y / (S.denom x * S.denom y) := by
  have hdx := S.denom_pos hx
  have hdy := S.denom_pos hy
  simp only [result, Source.path,tri,vec_false,vec_true]
  field_simp
  unfold D Source.denom
  ring

lemma D_between (hu : 1/2 < u) {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    R.D S u x x < R.D S u x y ∧ R.D S u x y < R.D S u y y := by
  have hp := mul_pos S.pos (sub_pos.mpr (R.score_gap hu))
  have hn := mul_neg_of_pos_of_neg S.safe_pos (R.low_neg hu)
  have he (z) (hz : 0 ≤ z) := mul_pos (sub_pos.mpr h)
    (sub_pos.mpr ((mul_nonpos_of_nonpos_of_nonneg hn.le hz).trans_lt hp))
  unfold D
  constructor <;> linarith [he x hx, he y (hx.trans h.le)]

lemma D_mono (hu : 1/2 < u) : StrictMonoOn (fun z => R.D S u z z) (Icc (0:ℝ) 1) := by
  intro x hx y _ h
  have he := R.D_between S u hu hx.1 h
  exact he.1.trans he.2

/-- Existence and uniqueness of the root, with a division-free equation. -/
theorem critical (hu : 1/2 < u) (hh : R.high u < 0) :
    ∃! z, z ∈ Ioo (0:ℝ) 1 ∧ R.D S u z z = 0 := by
  let f := fun z => R.D S u z z
  have hf : ContinuousOn f (Icc 0 1) := by unfold f D; fun_prop
  have h₀ : f 0 < 0 := by simpa [f,D] using mul_neg_of_pos_of_neg S.safe_pos hh
  have h₁ : 0 < f 1 := by
    have e : f 1 = R.high u - R.low u := by unfold f D Source.safe; ring
    rw [e]; exact sub_pos.mpr (R.score_gap hu)
  obtain ⟨z,hz,he⟩ := intermediate_value_Icc zero_le_one hf (show 0 ∈ Icc (f 0) (f 1) from ⟨h₀.le,h₁.le⟩)
  have hzz : z ∈ Ioo (0:ℝ) 1 :=
    ⟨hz.1.lt_of_ne (fun e => h₀.ne ((congrArg f e).trans he)),
     hz.2.lt_of_ne (by intro e; rw [← e,he] at h₁; exact h₁.false)⟩
  exact ⟨z,⟨hzz,he⟩,fun r hr => (R.D_mono S u hu).injOn (Ioo_subset_Icc_self hr.1) hz
    (hr.2.trans he.symm)⟩

private lemma direction {x y : ℝ} (hx : 0 ≤ x) (h : x < y) :
    (R.result (S.path y) u < R.result (S.path x) u ↔ 0 < R.D S u x y) ∧
    (R.result (S.path x) u < R.result (S.path y) u ↔ R.D S u x y < 0) := by
  have hy := hx.trans h.le
  have hd := mul_pos (S.denom_pos hx) (S.denom_pos hy)
  have hp := mul_pos S.pos (sub_pos.mpr h)
  constructor
  · rw [← sub_pos, secant _ _ _ hx hy, div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_left hp]
  · rw [← sub_neg, secant _ _ _ hx hy, div_lt_iff₀ hd, zero_mul,
      ← mul_zero (S.r * (y-x)), mul_lt_mul_iff_right₀ hp, mul_zero]

/-- For informative training, if H<0 then there is one peak before saturation. Its KL coordinate
is the divergence at the unique root of the displayed polynomial, and both sides are strict. -/
theorem collapse (hu : 1/2 < u) (hh : R.high u < 0) :
    ∃ z ∈ Ioo (0:ℝ) 1, R.D S u z z = 0 ∧ S.pressure z ∈ Ioo 0 S.limitK ∧
      ∀ (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L), K < L → L ≤ S.limitK →
        (L ≤ S.pressure z → R.naive S u K hK < R.naive S u L hL) ∧
        (S.pressure z ≤ K → R.naive S u L hL < R.naive S u K hK) := by
  obtain ⟨z,⟨hz,he⟩,_⟩ := R.critical S u hu hh
  have hz' := Ioo_subset_Icc_self hz
  have hp := S.pressure_strict hz' (right_mem_Icc.mpr zero_le_one) hz.2
  have hs := S.pressure_strict (left_mem_Icc.mpr zero_le_one) hz' hz.1
  rw [Source.pressure_one] at hp
  rw [Source.pressure_zero] at hs
  refine ⟨z,hz,he,⟨hp,hs⟩,?_⟩
  intro K L hK hL h hlim
  have hx := S.atK_mem hL
  have hy := S.atK_mem hK
  have hxy := S.inv_strict hK hL h hlim
  have hbetween := R.D_between S u hu hx.1 hxy
  have hm := (R.D_mono S u hu).monotoneOn
  have hdir := R.direction S u hx.1 hxy
  constructor
  · intro hl
    have hzL : z ≤ S.atK L hL := (S.inv_le hz' hx).mpr (by rw [S.atK_spec, min_eq_left hlim]; exact hl)
    exact hdir.1.mpr ((he.symm.trans_le (hm hz' hx hzL)).trans_lt hbetween.1)
  · intro hk
    have hKz : S.atK K hK ≤ z := (S.inv_le hy hz').mpr
      (by rw [S.atK_spec, min_eq_left (h.le.trans hlim)]; exact hk)
    exact hdir.2.mpr (hbetween.2.trans_le ((hm hy hz' hKz).trans_eq he))

/-- A nonnegative mean on the high-ranked action rules out turnover. -/
theorem no_collapse (hu : 1/2 < u) (hh : 0 ≤ R.high u) {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L)
    (h : K < L) (hlim : L ≤ S.limitK) : R.naive S u K hK < R.naive S u L hL := by
  have hx := (S.atK_mem hL).1
  have hxy := S.inv_strict hK hL h hlim
  apply (R.direction S u hx hxy).1.mpr
  apply lt_of_le_of_lt _ (R.D_between S u hu hx hxy).1
  exact sub_nonneg.mpr ((mul_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos S.safe_pos.le (R.low_neg hu).le) hx) hx).trans
    (add_nonneg (mul_nonneg S.safe_pos.le hh) (mul_nonneg
      (mul_nonneg S.pos.le (sub_nonneg.mpr (R.score_gap hu).le)) (add_nonneg hx hx))))

/-- Crossing below the reference is stronger than a downturn. This exact sign test includes
the saturated policy. Equality at the crossing is retained by the strict inequality. -/
theorem below_ref (K : ℝ) (hK : 0 ≤ K) : R.naive S u K hK < R.baseline S ↔
    0 < K ∧ R.high u - R.baseline S + (R.baseline S - R.low u)*S.atK K hK < 0 := by
  rcases hK.eq_or_lt with h|h
  · subst K; simp [naive_zero]
  have ht : S.atK K hK < 1 := (S.inv_order (S.atK_mem hK) (right_mem_Icc.mpr zero_le_one)).mpr
    (by rw [S.pressure_one, S.atK_spec]; exact lt_min h S.limitK_pos)
  have he (z) : R.D S u z 1 = R.high u - R.baseline S + (R.baseline S - R.low u)*z := by
    unfold D high low baseline Source.safe; ring
  rw [and_iff_right h, ← he]
  have e := (R.direction S u (S.atK_mem hK).1 ht).2
  rw [S.path_one, R.result_ref] at e
  exact e

end Stakes
end Goodhart
