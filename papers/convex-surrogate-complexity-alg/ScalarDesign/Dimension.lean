import ScalarDesign.Detour

/-!
One-coordinate iff theorem, and the two-coordinate construction. Use one
coordinate projection and a parallel test for every listed pair in the plane.
-/

open Set ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign.Faces

variable {A J : Type*} {T : J → Triple A}

section Projection
variable {U K : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype K]

def cost (g : K → U →ₗ[ℝ] ℝ) (x u : U) := ∑ k, |g k x - g k u|

theorem cost_convex (g : K → U →ₗ[ℝ] ℝ) (x : U) : ConvexOn ℝ univ (cost g x) := by
  refine ⟨convex_univ,fun u _ v _ a b ha hb hab => ?_⟩
  simp only [cost,map_add,map_smul,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  have e : g k x - (a * g k u + b * g k v) =
      a * (g k x - g k u) + b * (g k x - g k v) := by
    linarith [congrArg (· * g k x) hab]
  rw [e]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb]

/-- A single strict coordinate suffices, all other triangle slacks are
nonnegative. The resulting statement gives a finite polyhedral loss. -/
theorem project [Finite A] [Finite J] (T : J → Triple A) (v : A → U) (g : K → U →ₗ[ℝ] ℝ)
    (he : ∀ x y, x ≠ y → ∃ k, g k (v x) ≠ g k (v y))
    (hd : ∀ j, ∃ k, |g k (v (T j).x) - g k (v (T j).z)| <
      |g k (v (T j).x) - g k (v (T j).b)| + |g k (v (T j).b) - g k (v (T j).z)|) :
    ConvexLoss (fun y => cost g (v (owner T y))) ∧
      ∃ f, Meets T (fun y => cost g (v (owner T y))) f := by
  have self (x : U) : cost g x x = 0 := by simp [cost]
  have flip (x y : U) : cost g x y = cost g y x := by
    apply Finset.sum_congr rfl
    intro k _; exact abs_sub_comm _ _
  have tri (x y z : U) : cost g x z ≤ cost g x y + cost g y z := by
    unfold cost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
  have pos (x y) (h : x ≠ y) : 0 < cost g (v x) (v y) := by
    obtain ⟨k,hk⟩ := he x y h
    exact lt_of_lt_of_le (abs_pos.mpr (sub_ne_zero.mpr hk))
      (Finset.single_le_sum (f := fun a => |g a (v x) - g a (v y)|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ k))
  have detour (j : J) : cost g (v (T j).x) (v (T j).z) <
      cost g (v (T j).x) (v (T j).b) + cost g (v (T j).b) (v (T j).z) := by
    obtain ⟨k,hk⟩ := hd j
    unfold cost
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun _ _ => abs_sub_le _ _ _) ⟨k,Finset.mem_univ _,hk⟩
  let c : Code T U := ⟨v,cost g,self,flip,tri,pos,detour⟩
  exact ⟨fun _ => cost_convex g _,c.sound⟩

end Projection

theorem scalar [Finite A] [Finite J] {r : A → ℝ} (h : Orders T r) :
    ∃ (L : Atom A J → ℝ → ℝ) (f : ℝ → Option A), ConvexLoss L ∧ Meets T L f := by
  let g : Unit → ℝ →ₗ[ℝ] ℝ := fun _ => LinearMap.id
  have detour (j : J) : |r (T j).x - r (T j).z| <
      |r (T j).x - r (T j).b| + |r (T j).b - r (T j).z| := by
    apply abs_lt.mpr
    rcases (h.1.ne (T j).xb).lt_or_gt with hlt|hgt
    · have hz := (h.2 j).mp hlt
      rw [abs_of_neg (sub_neg.mpr hlt),abs_of_pos (sub_pos.mpr hz)]
      constructor <;> linarith
    · have hz := lt_of_le_of_ne (le_of_not_gt (mt (h.2 j).mpr hgt.not_gt))
        (h.1.ne (T j).zb.symm)
      rw [abs_of_pos (sub_pos.mpr hgt),abs_of_neg (sub_neg.mpr hz)]
      constructor <;> linarith
  obtain ⟨hc,f,hf⟩ := project T r g (fun _ _ hn => ⟨(),h.1.ne hn⟩) (fun j => ⟨(),detour j⟩)
  exact ⟨_,f,hc,hf⟩

theorem scalar_iff [Finite A] [Finite J] (T : J → Triple A) :
    (∃ (L : Atom A J → ℝ → ℝ) (f : ℝ → Option A), ConvexLoss L ∧ Meets T L f) ↔
    (∃ r, Orders T r) := by
  constructor
  · rintro ⟨_,_,hc,h⟩
    exact extract hc h
  · rintro ⟨_,h⟩
    exact scalar h

/-- At a singleton report any nontrivial triple forces two different labels. -/
theorem not_zero [Nonempty J] {U : Type*} [Subsingleton U] (L : Atom A J → U → ℝ)
    (f : U → Option A) : ¬ Meets T L f := by
  intro h
  obtain ⟨j⟩ := ‹Nonempty J›
  have hh := ((meets_iff _ _ _).mp h).1
  obtain ⟨_,u,_⟩ := hh (T j).x
  have e (a : A) : f u = some a := (hh a).best (fun v => by rw [Subsingleton.elim u v])
  exact (T j).xz (Option.some.inj ((e _).symm.trans (e _)))

theorem planar [Finite A] [Finite J] (T : J → Triple A) :
    ∃ (L : Atom A J → ℝ × ℝ → ℝ) (f : ℝ × ℝ → Option A), ConvexLoss L ∧ Meets T L f := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite J
  let r (x : A) := ((Fintype.equivFin A x).val : ℝ)
  have hr : Function.Injective r := by
    intro x y he
    exact (Fintype.equivFin A).injective (Fin.ext (Nat.cast_injective (R := ℝ) he))
  let v (x : A) := (r x, r x ^ 2)
  let fst := LinearMap.fst ℝ ℝ ℝ
  let snd := LinearMap.snd ℝ ℝ ℝ
  let g : Option J → ℝ × ℝ →ₗ[ℝ] ℝ := fun s => match s with
    | none => fst
    | some j => snd - (r (T j).x + r (T j).z) • fst
  have eval (j : J) (a : A) : g (some j) (v a) =
      r a ^ 2 - (r (T j).x + r (T j).z) * r a := rfl
  have detour (j : J) : |g (some j) (v (T j).x) - g (some j) (v (T j).z)| <
      |g (some j) (v (T j).x) - g (some j) (v (T j).b)| +
      |g (some j) (v (T j).b) - g (some j) (v (T j).z)| := by
    have h1 : g (some j) (v (T j).x) = g (some j) (v (T j).z) := by rw [eval,eval]; ring
    have h2 : g (some j) (v (T j).b) - g (some j) (v (T j).z) =
        (r (T j).b - r (T j).x) * (r (T j).b - r (T j).z) := by rw [eval,eval]; ring
    rw [h1,sub_self,abs_zero,h2]
    exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.mpr (mul_ne_zero
      (sub_ne_zero.mpr (hr.ne (T j).xb.symm)) (sub_ne_zero.mpr (hr.ne (T j).zb.symm))))
  obtain ⟨hc,f,hf⟩ := project T v g (fun _ _ hn => ⟨none,hr.ne hn⟩) (fun j => ⟨some j,detour j⟩)
  exact ⟨_,f,hc,hf⟩

end ScalarDesign.Faces
