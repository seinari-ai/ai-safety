import Approx.Mode

/-!
# Delete one dimension at the first reciprocal

Draw an (n−2)-simplex, one vertex per ordinary label. The distinguished
label lives at its centroid and uses a tent function. Its reward at the
centroid is its probability plus the mean probability of the other labels.
Outside the simplex the loss includes a linear penalty.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Tent
open Targets

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y]

abbrev Space (X : Type*) [Fintype X] := (Bands.total X).ker

def size (X : Type*) [Fintype X] : ℝ := Fintype.card X

theorem size_pos : 0 < size X := by unfold size; positivity

def avg (X : Type*) [Fintype X] := 1 / size X

theorem mass : size X * avg X = 1 := mul_div_cancel₀ _ size_pos.ne'

def depth (u : Space X) := univ.sup' univ_nonempty fun i => -u.val i

def apex (u : Space X) := 1 - size X * depth u

def wt (u : Space X) : Option X → ℝ
  | none => apex u
  | some i => u.val i + depth u

def win (u : Space X) : Option X → ℝ
  | none => apex u
  | some i => u.val i + avg X

def loss (e : Option X ≃ Y) (y : Y) (u : Space X) := 2 * max 0 (-apex u) - win u (e.symm y)

omit [Nonempty X] in
theorem zero_sum (u : Space X) : ∑ i, u.val i = 0 :=
  (Bands.total_apply _).symm.trans (LinearMap.mem_ker.mp u.property)

theorem wt_pos (u : Space X) (i : X) : 0 ≤ wt u (some i) := by
  rw [wt, add_comm]; exact neg_le_iff_add_nonneg.mp (le_sup' (fun j => -u.val j) (mem_univ i))

theorem ordinary (u : Space X) : ∑ i, wt u (some i) = 1 - apex u := by
  simp [wt,sum_add_distrib,zero_sum,apex,size]

theorem total (u : Space X) : ∑ i, wt u i = 1 := by
  rw [Fintype.sum_option,ordinary]; simp [wt]

theorem cont (j : Option X) : Continuous (fun u : Space X => wt u j) := by
  have hc : Continuous (depth (X := X)) := by
    have h := Continuous.finset_sup' (f := fun i (u : Space X) => -u.val i) univ_nonempty
      (fun i _ => ((continuous_apply i).comp continuous_subtype_val).neg)
    convert h using 1
    ext u
    simp [depth,Finset.sup'_apply]
  cases j
  · exact continuous_const.sub (continuous_const.mul hc)
  exact ((continuous_apply _).comp continuous_subtype_val).add hc

omit [Fintype Y] in
theorem convex (e : Option X ≃ Y) : ConvexLoss (loss e) := by
  refine fun y => ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  let w := a • u + b • v
  have hd : depth w ≤ a * depth u + b * depth v := by
    refine sup'_le _ _ fun i _ => ?_
    change -(a * u.val i + b * v.val i) ≤ _
    have h₁ := mul_le_mul_of_nonneg_left (wt_pos u i) ha
    have h₂ := mul_le_mul_of_nonneg_left (wt_pos v i) hb
    simp only [wt] at h₁ h₂; linarith
  have hc : a * apex u + b * apex v ≤ apex w := by
    unfold apex; linarith [mul_le_mul_of_nonneg_left hd (size_pos (X := X)).le]
  have hp : max 0 (-apex w) ≤ a * max 0 (-apex u) + b * max 0 (-apex v) := by
    refine max_le (by positivity) ?_
    linarith [mul_le_mul_of_nonneg_left (le_max_right 0 (-apex u)) ha,
      mul_le_mul_of_nonneg_left (le_max_right 0 (-apex v)) hb]
  have hw (j : Option X) : a * win u j + b * win v j ≤ win w j := by
    cases j with
    | none => exact hc
    | some i =>
      change a*(u.val i+avg X) + b*(v.val i+avg X) ≤ a*u.val i+b*v.val i+avg X
      linarith [congrArg (· * avg X) hab]
  simp only [loss,smul_eq_mul]
  linarith [hw (e.symm y)]

theorem at_zero (j : Option X) : win 0 j = if j = none then 1 else avg X := by
  cases j <;> simp [win,apex,depth]

def vertex (i : X) : Space X := ⟨fun j => (if i = j then 1 else 0) - avg X,by
  rw [LinearMap.mem_ker,Bands.total_apply,sum_sub_distrib]
  simp; exact sub_eq_zero.mpr mass.symm⟩

theorem apex_vertex [Nontrivial X] (i : X) : apex (vertex i) = 0 := by
  obtain ⟨j,hj⟩ := exists_ne i
  have he : depth (vertex i) = avg X := by
    apply le_antisymm
    · apply sup'_le; intro k _
      simp only [vertex]; split <;> linarith
    have hh := wt_pos (vertex i) j
    simp only [wt,vertex,if_neg hj.symm] at hh ⊢; linarith
  rw [apex,he,mass,sub_self]

end ConvexReports.Approx.Tent
