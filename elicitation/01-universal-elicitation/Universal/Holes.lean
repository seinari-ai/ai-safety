import Mathlib.Topology.Instances.CantorSet
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-! # Relative holes in a closed uncountable subset of a line
At each scale the center of a deleted middle third stays a fixed fraction of
that scale away from every Cantor point. No choice of ternary expansion is needed.
-/
noncomputable section
open Set Filter Topology Metric
open scoped Classical
namespace Universal.Plane

abbrev I := Set.Icc (0:ℝ) 1

def depth (x : ℝ) := infDist x cantorSet

theorem depth_le (t : ℝ) {x : ℝ} (hx : x ∈ cantorSet) : depth t ≤ |t-x| := by
  rw [← Real.dist_eq]; exact infDist_le_dist_of_mem hx

theorem depth_zero {x : ℝ} (hx : x ∈ cantorSet) : depth x = 0 := infDist_zero_of_mem hx

theorem depth_nonneg (x : ℝ) : 0 ≤ depth x := infDist_nonneg

theorem depth_bound {t : ℝ} (ht : t ∈ I) : depth t ≤ 1 := by
  have h := depth_le t zero_mem_cantorSet
  rw [sub_zero,abs_of_nonneg ht.1] at h
  exact h.trans ht.2

theorem many : ¬cantorSet.Countable := by
  intro h
  have hc := h.image (fun x => if hx : x ∈ cantorSet then cantorSetEquivNatToBool ⟨x,hx⟩ else fun _ => false)
  obtain ⟨s,hs⟩ := hc.exists_eq_range (image_nonempty.mpr ⟨0,zero_mem_cantorSet⟩)
  let f (n : ℕ) := !(s n n)
  obtain ⟨⟨x,hx⟩,hx'⟩ := cantorSetEquivNatToBool.surjective f
  have mem : f ∈ range s := by rw [← hs]; exact ⟨x,hx,by simpa only [dif_pos hx] using hx'⟩
  obtain ⟨n,hn⟩ := mem
  have he : s n n = !(s n n) := congrFun hn n
  cases e : s n n <;> simp [e] at he

private theorem scaled_hole (n : ℕ) {x : ℝ} (hx : x ∈ cantorSet) :
    ∃ t ∈ I, |t-x| ≤ (1/3:ℝ)^n ∧ ∀ y ∈ cantorSet, (1/3:ℝ)^n ≤ 6 * |t-y| := by
  induction n generalizing x with
  | zero =>
    have h := cantorSet_subset_unitInterval hx
    refine ⟨1/2,by constructor <;> norm_num,abs_le.mpr ⟨by linarith [h.1,h.2],by linarith [h.1,h.2]⟩,
      fun y hy => ?_⟩
    rw [cantorSet_eq_union_halves] at hy
    rcases hy with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
    · linarith only [(cantorSet_subset_unitInterval hz).2,le_abs_self (1/2-z/3)]
    · linarith only [(cantorSet_subset_unitInterval hz).1,neg_le_abs (1/2-(2+z)/3)]
  | succ n ih =>
    have bound : (1/3:ℝ)^n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    rw [cantorSet_eq_union_halves] at hx
    rcases hx with ⟨u,hu,rfl⟩|⟨u,hu,rfl⟩ <;> obtain ⟨t,ht,h,far⟩ := ih hu
    · refine ⟨t/3,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_,fun y hy => ?_⟩
      · rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),pow_succ]; linarith
      rw [cantorSet_eq_union_halves] at hy
      rcases hy with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
      · rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),pow_succ]; linarith only [far z hz]
      · rw [pow_succ]; linarith only [bound,ht.2,(cantorSet_subset_unitInterval hz).1,
          neg_le_abs (t/3-(2+z)/3)]
    · refine ⟨(2+t)/3,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_,fun y hy => ?_⟩
      · rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),pow_succ]
        linarith
      rw [cantorSet_eq_union_halves] at hy
      rcases hy with ⟨z,hz,rfl⟩|⟨z,hz,rfl⟩
      · rw [pow_succ]; linarith only [bound,ht.1,(cantorSet_subset_unitInterval hz).2,
          le_abs_self ((2+t)/3-z/3)]
      · rw [← sub_div,add_sub_add_left_eq_sub,abs_div,abs_of_pos (by norm_num : (0:ℝ)<3),pow_succ]
        linarith only [far z hz]

theorem hole {x δ : ℝ} (hx : x ∈ cantorSet) (hδ : 0 < δ) :
    ∃ t ∈ I, |t-x| < δ ∧ 0 < depth t ∧ |t-x| ≤ 6 * depth t := by
  obtain ⟨n,hn⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/3:ℝ)) (by norm_num)
    (by norm_num)).eventually_lt_const hδ).exists
  obtain ⟨t,ht,near,far⟩ := scaled_hole n hx
  have hd : (1/3:ℝ)^n / 6 ≤ depth t := by
    apply (le_infDist ⟨0,zero_mem_cantorSet⟩).mpr
    intro y hy
    rw [Real.dist_eq]; linarith only [far y hy]
  exact ⟨t,ht,near.trans_lt hn,lt_of_lt_of_le (by positivity) hd,by linarith⟩

end Universal.Plane
