import Approx.Spectral
import Approx.Polars
import Approx.APCut

/-! # Lifting a MAP supporting price to the raw moment matrix -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Tariff
open Ball Chain Rewards

variable {X : Type*} [DecidableEq X] [Fintype X] {v : Vector (Finset X)}

def raw (X : Type*) [DecidableEq X] [Fintype X] : Vector (Finset X) →ₗ[ℝ] Mat X :=
  LinearMap.pi fun i => LinearMap.pi fun j => APCut.M {i,j}

theorem read (v : Vector (Finset X)) (i j : X) : raw X v i j = contain per_hit v {i,j} := rfl

theorem uniform : tied (mapScore X) (fun _ => 1) := by
  apply (score_tie (drop_ne reciprocal_dec) _).mpr
  intro s t he
  exact contain_level per_hit s.val t.val (congrArg Subtype.val he)

theorem flat {a b : ℝ} (h : ∀ i j, raw X v i j = if i = j then a else b) : tied (mapScore X) v := by
  apply (score_tie (drop_ne reciprocal_dec) _).mpr
  have eq (s : APFace.Rows X) : contain per_hit v s.val = if #s.val = 1 then a else b := by
    rcases APFace.size s with hs|hs
    · obtain ⟨i,hi⟩ := card_eq_one.mp hs
      simpa only [hi,card_singleton,read,pair_eq_singleton,if_true] using h i i
    obtain ⟨i,j,hij,he⟩ := card_eq_two.mp hs
    rw [if_neg (by omega : #s.val ≠ 1),he,← read,h,if_neg hij]
  intro s t he
  change contain per_hit v s.val = contain per_hit v t.val
  rw [eq,eq,show #s.val = #t.val from congrArg Subtype.val he]

omit [DecidableEq X] [Fintype X] in
def whole (X : Type*) : Mat X := fun _ _ => 1

omit [Fintype X] in
def unit (i : X) : Mat X := outer (Pi.single i 1)

theorem atom (s : Finset X) : raw X ((#s:ℝ) • Pi.single s 1) = outer (AP.flag s) := by
  ext i j
  rw [map_smul,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,read,contain_atom]
  by_cases hi : i ∈ s
  · have hn := (card_pos.mpr (show s.Nonempty from ⟨i,hi⟩)).ne'
    by_cases hj : j ∈ s <;> simp [insert_subset_iff,hi,hj,per_hit,hn,outer,AP.flag]
  simp [insert_subset_iff,hi,outer,AP.flag]

omit [Fintype X] in
theorem singleton (i : X) : outer (AP.flag {i}) = unit i := by
  congr 1; ext j; simp [AP.flag,Pi.single_apply]

theorem total : (∑ i : X, unit i) = eye X := by
  ext j k; simp only [unit,outer,Finset.sum_apply,Pi.single_apply,ite_mul,zero_mul,sum_ite_eq,
    mem_univ,if_true,one_mul,eye]

theorem atoms : raw X (∑ i : X, Pi.single {i} 1) = eye X := by
  rw [map_sum,← total]
  exact sum_congr rfl fun i _ => by simpa only [card_singleton,Nat.cast_one,one_smul,singleton] using atom {i}

structure Valid (F : Dual ℝ (Mat X)) : Prop where
  trace : F (eye X) = 0
  all : F (whole X) = 0
  lock : ∀ s : Finset X, F (outer (AP.flag s)) ≤ #s

theorem charges (g : Dual ℝ (Vector (Finset X))) (hg : ∀ x, tied (mapScore X) x → g x = 0)
    (ha : ∀ s, g (Pi.single s 1) ≤ 1) : ∃ F : Dual ℝ (Mat X), Valid F ∧ ∀ x, F (raw X x) = g x := by
  let M := raw X
  obtain ⟨s,hs⟩ := M.rangeRestrict.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  obtain ⟨p,hp⟩ := M.range.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Subtype.val_injective)
  let F := (g.comp s).comp p
  have he (x) : F (raw X x) = g x := by
    have h₀ : M (s (p (M x)) - x) = 0 := by
      rw [map_sub,sub_eq_zero]
      have hr : p (M x) = M.rangeRestrict x := LinearMap.congr_fun hp (M.rangeRestrict x)
      rw [hr]; exact congrArg Subtype.val (LinearMap.congr_fun hs (M.rangeRestrict x))
    have ht := hg _ (flat (v := s (p (M x)) - x) (a := 0) (b := 0)
      (fun i j => by rw [show raw X = M from rfl,h₀]; simp))
    rw [map_sub,sub_eq_zero] at ht; exact ht
  refine ⟨F,⟨?_,?_,?_⟩,he⟩
  · rw [← atoms,he]; apply hg; apply flat (a := 1) (b := 0)
    intro i j; simp only [atoms,eye,eq_comm (a := i)]
  · have hh : raw X ((Fintype.card X:ℝ) • Pi.single univ 1) = whole X := by
      rw [← card_univ,atom]; ext i j; simp [outer,AP.flag,whole]
    rw [← hh,he]; apply hg; apply flat (a := 1) (b := 1)
    intro i j; rw [hh]; simp [whole]
  intro t; rw [← atom,he,map_smul,smul_eq_mul]
  exact mul_le_of_le_one_right (by positivity) (ha t)

end ConvexReports.Approx.Tariff
