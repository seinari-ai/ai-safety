import Universal.Rigidity

/-! # The normal slope obstruction
Horizontal slices are continuous on the open interval. Baire gives one open patch
with finite common two-sided bounds for **vertical secants out of height zero**.
The lifts force a quadratic gap across a cubic displacement on every such patch.
-/
noncomputable section
open Set Filter Topology
namespace Universal.Nine
open Sites

theorem axis_linear (R : Row Space) (x t : ℝ) :
    R (axis x t) = R (axis x 0) + t * (R (axis x 1) - R (axis x 0)) := by
  have h : axis x t - axis x 0 = t • (axis x 1 - axis x 0) := by
    funext r
    fin_cases r <;> simp [axis]
  have he := congrArg R.linear h
  rw [map_smul,smul_eq_mul,← vsub_eq_sub,← vsub_eq_sub,AffineMap.linearMap_vsub,
    AffineMap.linearMap_vsub,vsub_eq_sub,vsub_eq_sub] at he
  linarith

private theorem axis_affine (R : Row Space) (x y t a b : ℝ) (hab : a+b=1) :
    R (axis (a*x+b*y) t) = a*R (axis x t) + b*R (axis y t) := by
  have h : axis (a*x+b*y) t - axis x t = b • (axis y t - axis x t) := by
    funext r
    fin_cases r <;> simp [axis]
    linarith only [congrArg (fun c => c*x) hab]
  have he := congrArg R.linear h
  rw [map_smul,smul_eq_mul,← vsub_eq_sub,← vsub_eq_sub,AffineMap.linearMap_vsub,
    AffineMap.linearMap_vsub,vsub_eq_sub,vsub_eq_sub] at he
  linarith only [he,congrArg (fun c => c*R (axis x t)) hab]

namespace Truth
variable (T : Truth)

def U (x t : ℝ) := T.value (axis x t)

theorem horizontal {t : ℝ} (ht : t ∈ UnitSeg) : Continuous (fun x : Line => T.U x.val t) := by
  have h : ConvexOn ℝ Line (fun x => T.U x t) := by
    refine ⟨convex_Ioo _ _, ?_⟩
    intro x hx y hy a b ha hb hab
    have hz := (convex_Ioo (𝕜 := ℝ) (0 : ℝ) 1) hx hy ha hb hab
    have mem := axis_box (Ioo_subset_Icc_self hz) ht
    have hl := T.weak (axis_box (Ioo_subset_Icc_self hx) ht) mem
    have hr := T.weak (axis_box (Ioo_subset_Icc_self hy) ht) mem
    change T.price (label (axis (a*x+b*y) t)) (axis (a*x+b*y) t) ≤
      a*T.value (axis x t) + b*T.value (axis y t)
    rw [axis_affine _ x y t a b hab]
    exact add_le_add (mul_le_mul_of_nonneg_left hl ha) (mul_le_mul_of_nonneg_left hr hb)
  exact (h.continuousOn isOpen_Ioo).domRestrict

private def patch (n : ℕ) : Set Line :=
  {x | T.U x.val 1 - T.U x.val 0 ≤ n} ∩
    ⋂ t : UnitSeg, {x | T.U x.val 0 - n * t.val ≤ T.U x.val t.val}

theorem uniform : ∃ (n : ℕ) (I : Set Line), IsOpen I ∧ I.Nonempty ∧ ∀ x ∈ I,
    T.U x.val 1 - T.U x.val 0 ≤ n ∧ ∀ t ∈ UnitSeg, T.U x.val 0 - n*t ≤ T.U x.val t := by
  have hcl (n : ℕ) : IsClosed (T.patch n) :=
    (isClosed_le ((T.horizontal one_seg).sub (T.horizontal zero_seg)) continuous_const).inter
      (isClosed_iInter fun t => isClosed_le ((T.horizontal zero_seg).sub continuous_const)
        (T.horizontal t.property))
  have hu : ⋃ n, T.patch n = univ := by
    apply eq_univ_of_forall
    intro x
    let r := T.price (label (axis x.val 0))
    obtain ⟨n,hn⟩ := exists_nat_ge (max (T.U x.val 1 - T.U x.val 0)
      (r (axis x.val 0) - r (axis x.val 1)))
    refine mem_iUnion.mpr ⟨n,(le_max_left _ _).trans hn,mem_iInter.mpr fun t => ?_⟩
    have hl := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hn) t.property.1
    have hx := Ioo_subset_Icc_self x.property
    have hr : r (axis x.val t.val) ≤ T.U x.val t.val :=
      T.weak (axis_box hx t.property) (axis_box hx zero_seg)
    rw [axis_linear] at hr
    change r (axis x.val 0) - n*t.val ≤ T.U x.val t.val
    linarith only [hl,hr]
  let _ : BaireSpace Line := isOpen_Ioo.baireSpace
  obtain ⟨n,hn⟩ := nonempty_interior_of_iUnion_of_closed hcl hu
  refine ⟨n,_,isOpen_interior,hn,fun x hx => ?_⟩
  have hs : x ∈ T.patch n := interior_subset hx
  exact ⟨hs.1, fun t ht => mem_iInter.mp hs.2 ⟨t,ht⟩⟩

/-- A single row, forced to be optimal both at height `e³` and at displacement `e`
on the base, undershoots the height-zero optimum at the center by at least `C e²`. -/
theorem undershoot (i : ℕ) :
    T.price (label (lift i)) (axis (c i) 0) ≤ T.U (c i) 0 - T.curvature (color i) * e i ^ 2 := by
  let m := color i
  let R := T.price (label (lift i))
  have h₀ := T.gap m (level i) (center_seg i)
  have hh : e i / 2 ∈ UnitSeg := ⟨by linarith [ep i],by linarith [el i]⟩
  have hm : R (base (dy m) (c i) (e i / 2) 0 0 0) ≤ T.value (base (dy m) (c i) (e i / 2) 0 0 0) :=
    T.weak (tests_box (base_mem (ray m) (center_seg i) hh zero_seg zero_seg zero_seg))
      (tests_box (lift_mem i))
  have ht : R (base (dy m) (c i) (e i) 0 0 0) = T.value (base (dy m) (c i) (e i) 0 0 0) := by
    unfold R value
    rw [lift_label]
  have hp := midpoint_row R (dy m) (c i) (e i)
  rw [base_axis] at hp
  change T.value (base (dy m) (c i) 0 0 0 0) - 2*T.value (base (dy m) (c i) (e i/2) 0 0 0) +
    T.value (base (dy m) (c i) (e i) 0 0 0) = T.curvature m * e i ^ 2 at h₀
  rw [base_axis] at h₀
  change R (axis (c i) 0) ≤ T.value (axis (c i) 0) - T.curvature m * e i ^ 2
  linarith only [h₀,hm,ht,hp]

theorem site_bound (i : ℕ) (N : ℝ) (hi : T.U (c i) 1 - T.U (c i) 0 ≤ N)
    (hlow : T.U (c i) 0 - N*height i ≤ T.U (c i) (height i)) :
    T.curvature (color i) ≤ 4 * N * e i := by
  let R := T.price (label (lift i))
  have h₁ : R (axis (c i) 1) ≤ T.U (c i) 1 :=
    T.weak (axis_box (center_seg i) one_seg) (tests_box (lift_mem i))
  have h₂ : R (axis (c i) 0) ≤ T.U (c i) 0 - T.curvature (color i) * e i ^ 2 := T.undershoot i
  change T.U (c i) 0 - N*height i ≤ R (axis (c i) (height i)) at hlow
  rw [axis_linear] at hlow
  have h₃ : 0 ≤ 1-height i := by linarith [hl i]
  have h₄ : (1-height i) * (T.curvature (color i)*e i^2) ≤ 2*N*height i := by
    linarith only [hlow,mul_le_mul_of_nonneg_left h₂ h₃,
      mul_le_mul_of_nonneg_left h₁ (hp i).le,mul_le_mul_of_nonneg_left hi (hp i).le]
  have h₅ := mul_le_mul_of_nonneg_right
    (show 1/2 ≤ 1-height i by linarith [hl i]) (mul_nonneg (T.curvature_pos (color i)).le (sq_nonneg (e i)))
  apply le_of_mul_le_mul_right _ (sq_pos_of_ne_zero (ep i).ne')
  have h₆ := h₅.trans h₄
  unfold height at h₆
  linarith only [h₆]

/-- The contradiction holds for any real family of affine scores, without a
measurability, continuity or boundedness hypothesis on the report variable. -/
theorem contradiction (T : Truth) : False := by
  obtain ⟨n,I,ho,hn,hI⟩ := T.uniform
  obtain ⟨m,hm⟩ := dense_sites I ho hn
  obtain ⟨i,he,hc,hs⟩ := hm (T.curvature m / (4*n+1)) (div_pos (T.curvature_pos m) (by positivity))
  obtain ⟨hi,hu⟩ := hI _ hc
  have ht := T.site_bound i n hi (hu _ ⟨(hp i).le,by linarith [hl i]⟩)
  rw [he] at ht
  linarith only [ht,(lt_div_iff₀ (by positivity : 0 < 4*(n:ℝ)+1)).mp hs,ep i]

end Truth

/-- The obstruction is local to one bounded box within the half-space. -/
theorem fails_on_box {X : Type*} (f : X → Space) (cover : box ⊆ range f) :
    ¬ Priced f (label ∘ f) := by
  rintro ⟨g,hg⟩
  apply Truth.contradiction
  refine ⟨g,fun x hx y hy ne => ?_⟩
  obtain ⟨a,rfl⟩ := cover hx
  obtain ⟨b,rfl⟩ := cover hy
  exact hg a b ne

end Universal.Nine
