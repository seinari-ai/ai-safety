import ScalarDesign.Center

/-!
Oriented affine hyperplanes with prescribed open cells. Each point and each
hyperplane gets a private outcome. Transferring a signed unit of mass from
the hyperplane outcome to the point outcome builds the required affine bias.
-/

open Set ConvexReports Finset
open scoped Classical
noncomputable section
namespace ScalarDesign.Sign
open Center
variable {I J K Y : Type*}

/-- X i is a point; A j is a point on the j-th oriented hyperplane, with
normal g j. The source problem prescribes both signs for each j. -/
def Cells (s : J → I → ℝ) (K : Type*) :=
  ∃ (X : I → V K) (A : J → V K) (g : J → V K →ₗ[ℝ] ℝ),
    ∀ j i, 0 < s j i * (g j (X i) - g j (A j))

def e (y : Y) : V Y := fun z => if z = y then 1 else 0

def center (Y : Type*) : V Y := fun _ => 2

def row (s : J → I → ℝ) (j : J) (i : I) : V (I ⊕ J) :=
  center _ + s j i • (e (.inl i) - e (.inr j))

theorem positive {s : J → I → ℝ} (hs : ∀ j i, s j i = 1 ∨ s j i = -1)
    (j : J) (i : I) (y : I ⊕ J) : 0 < row s j i y := by
  rcases hs j i with h|h <;> simp [row,h,center,e] <;> split_ifs <;> norm_num

variable [Fintype I] [Fintype J]

theorem mass (s : J → I → ℝ) (j : J) (i : I) :
    ∑ y, row s j i y = ∑ y, center (I ⊕ J) y := by
  simp only [row,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.sub_apply,sum_add_distrib,
    ← mul_sum,sum_sub_distrib]
  simp [e]

/-- A linear map is free to choose all the point and anchor columns. -/
theorem columns [Fintype Y] (v : Y → V K) : ∃ F : V Y →ₗ[ℝ] V K, ∀ y, F (e y) = v y := by
  refine ⟨∑ y, (LinearMap.proj y : V Y →ₗ[ℝ] ℝ).smulRight (v y),fun y => ?_⟩
  simp [LinearMap.sum_apply,e,ite_smul]

omit [Fintype I] [Fintype J] in
theorem side (s : J → I → ℝ) (j : J) (i : I)
    (F : V (I ⊕ J) →ₗ[ℝ] V K) (g : V K →ₗ[ℝ] ℝ) :
    g (F (center _)) < g (F (row s j i)) ↔
    0 < s j i * (g (F (e (.inl i))) - g (F (e (.inr j)))) := by
  simp [row,map_add,map_smul,map_sub]

omit [Fintype I] [Fintype J] in
theorem in_patch {s : J → I → ℝ} (hs : ∀ j i, s j i = 1 ∨ s j i = -1)
    (q : V (I ⊕ J)) (hq : q ∈ patches (row s)) (y : I ⊕ J) : 0 ≤ q y := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  refine convexHull_min ?_ (convex_halfSpace_ge (LinearMap.proj y : V (I ⊕ J) →ₗ[ℝ] ℝ).isLinear 0) hj
  rintro _ ⟨i,rfl⟩
  exact (positive hs j i y).le

theorem eq_mass (s : J → I → ℝ) (q : V (I ⊕ J)) (hq : q ∈ patches (row s)) :
    ∑ y, q y = ∑ y, center (I ⊕ J) y := by
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  let M : V (I ⊕ J) →ₗ[ℝ] ℝ := ∑ y, LinearMap.proj y
  have hm (r) : M r = ∑ y, r y := by simp [M,LinearMap.sum_apply]
  rw [← hm q]
  refine convexHull_min ?_ (convex_hyperplane M.isLinear _) hj
  rintro _ ⟨i,rfl⟩
  exact (hm _).trans (mass s j i)

/-- No extra coordinate is needed for affine rather than linear signs. -/
theorem avoids_iff [Fintype K] (s : J → I → ℝ) :
    Avoids (center _) (patches (row s)) K ↔ Cells s K := by
  rw [bilinear]
  constructor
  · rintro ⟨F,g,hg⟩
    exact ⟨fun i => F (e (.inl i)),fun j => F (e (.inr j)),g,
      fun j i => (side s j i F (g j)).mp (hg j i)⟩
  rintro ⟨X,A,g,hg⟩
  obtain ⟨F,hF⟩ := columns (Sum.elim X A)
  refine ⟨F,g,fun j i => (side s j i F _).mpr ?_⟩
  rw [hF,hF]
  exact hg j i

/-- Exact dimension-preserving reduction for arbitrary finite alphabets. -/
theorem reduction [Fintype K] [Nonempty I] {s : J → I → ℝ}
    (hs : ∀ j i, s j i = 1 ∨ s j i = -1) :
    CalibratesVia (law (center _) (patches (row s))) (truth _) (V K) ↔ Cells s K := by
  have hm : (0 : ℝ) < ∑ y, center (I ⊕ J) y := by
    apply sum_pos (fun _ _ => by norm_num [center]) univ_nonempty
  exact (iff_avoids (fun _ => by norm_num [center]) (in_patch hs) hm rfl (eq_mass s)
    (compact (row s))).trans (avoids_iff s)

end ScalarDesign.Sign
