import ConvexReports.Walsh

/-!
# Predicting overlapping groups of bits

The action receives a positive weight for every hyperedge on which it is
exactly correct. The dimension is exactly the number of distinct nonempty
subsets of hyperedges. A feature shared by several factors costs once.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Walsh

variable {X I : Type*} [DecidableEq X]

def groups (H : Finset (Finset X)) := (H.biUnion powerset).erase ∅

def weight (H : Finset (Finset X)) (w : Vector (Finset X)) (s : Finset X) : ℝ :=
  ∑ t ∈ H, if s ⊆ t then w t / 2^#t else 0

def agreement (H : Finset (Finset X)) (w : Vector (Finset X)) (a y : Finset X) :=
  ∑ t ∈ H, if t ∩ a = t ∩ y then w t else 0

variable {H : Finset (Finset X)} {w : Vector (Finset X)}

theorem positive (hw : ∀ t ∈ H, 0 < w t) (s : Finset X) (hs : s ∈ groups H) :
    0 < weight H w s := by
  obtain ⟨t,ht,hst⟩ := mem_biUnion.mp (mem_erase.mp hs).2
  refine sum_pos' (fun u hu => ?_) ⟨t,ht,?_⟩
  · split
    · exact div_nonneg (hw u hu).le (by positivity)
    exact le_rfl
  rw [if_pos (mem_powerset.mp hst)]
  exact div_pos (hw t ht) (by positivity)

theorem expand (H : Finset (Finset X)) (w : Vector (Finset X)) (a y : Finset X) :
    agreement H w a y = ∑ s ∈ H.biUnion powerset, sign a s * sign y s * weight H w s := by
  simp only [weight,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun t ht => ?_
  have he : (H.biUnion powerset).filter (fun s => s ⊆ t) = t.powerset := by
    ext s
    simp only [mem_filter,mem_powerset]
    exact and_iff_right_of_imp (fun h => mem_biUnion.mpr ⟨t,ht,mem_powerset.mpr h⟩)
  simp only [mul_ite,mul_zero,← sum_filter,he,← sum_mul,local_sum]
  split <;> simp [mul_div_cancel₀]

variable [Fintype X] {P : I → Vector (Finset X)}

def worth (H : Finset (Finset X)) (w : Vector (Finset X)) := reward (groups H) (weight H w)

theorem worth_atom (H : Finset (Finset X)) (w : Vector (Finset X)) (a y : Finset X) :
    worth H w a (Pi.single y 1) = ∑ s ∈ groups H, sign a s * sign y s * weight H w s := by
  rw [sum_subtype _ (fun _ => Iff.rfl)]
  simp only [worth,reward,LinearMap.comp_apply,value,LinearMap.sum_apply,LinearMap.smul_apply,
    smul_eq_mul,LinearMap.proj_apply,extract,LinearMap.pi_apply,coeff_apply]
  refine sum_congr rfl fun s _ => ?_
  simp [Pi.single_apply,mul_comm,mul_left_comm,mul_assoc]

theorem eval (H : Finset (Finset X)) (w : Vector (Finset X)) (a y : Finset X) :
    agreement H w a y = worth H w a (Pi.single y 1) + weight H w ∅ := by
  rw [expand,worth_atom]
  by_cases h : H.Nonempty
  · obtain ⟨t,ht⟩ := h
    have he : ∅ ∈ H.biUnion powerset := mem_biUnion.mpr ⟨t,ht,mem_powerset.mpr (empty_subset _)⟩
    rw [← sum_erase_add _ _ he]
    simp [groups,sign]
  simp [not_nonempty_iff_eq_empty.mp h,groups,weight]

def matched (H : Finset (Finset X)) (w : Vector (Finset X)) (p : Vector (Finset X)) :=
  winners fun a => ∑ y, p y * agreement H w a y

theorem optimal (H : Finset (Finset X)) (w : Vector (Finset X)) (p : Vector (Finset X)) :
    matched H w p = Rewards.optimal (worth H w) p := by
  ext a
  simp only [matched,winners,Rewards.optimal,Set.mem_ofPred_eq,eval,mul_add,sum_add_distrib,
    sum_basis,add_le_add_iff_right]

theorem exact_agreement (hw : ∀ t ∈ H, 0 < w t) (hr : Rewards.Rich P (worth H w)) :
    Exact P (fun i => matched H w (P i)) #(groups H) := by
  simp_rw [optimal]
  exact sharp (by simp [groups]) (fun s hs => (positive hw s hs).ne') hr

/-- Hamming accuracy rewards every singleton match. -/
theorem hamming (X : Type*) [Fintype X] [DecidableEq X] :
    let H := (univ : Finset X).image (fun i => ({i} : Finset X))
    Exact (fun p : Rewards.Simplex (Finset X) => p.val)
      (fun p => matched H (fun _ => 1) p.val) (Fintype.card X) := by
  intro H
  have h : groups H = H := by
    ext s
    simp only [groups,H,mem_erase,mem_biUnion,mem_image,mem_univ,true_and,mem_powerset]
    constructor
    · rintro ⟨hne,t,⟨i,rfl⟩,hs⟩
      exact ⟨i,((subset_singleton_iff.mp hs).resolve_left hne).symm⟩
    · rintro ⟨i,rfl⟩
      exact ⟨singleton_ne_empty _,_,⟨i,rfl⟩,Subset.refl _⟩
  have he : #(groups H) = Fintype.card X := by
    rw [h,show H = _ from rfl,card_image_of_injective _ (by intro i j; simp),card_univ]
  rw [← he]
  exact exact_agreement (fun _ _ => one_pos) (Rewards.full _)

end ConvexReports.Walsh
