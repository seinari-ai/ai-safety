import Approx.Star

/-! # A one-sided MAP dimension drop at a polynomial budget

With m positive and m negative leaves, choose the hub weight √(2m).
An inactive pair pays for the level correction without charging the star.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Chain Rewards

namespace APCut
variable {X : Type*} [DecidableEq X] [Fintype X] {a : X} {m : ℕ} {ε : ℝ}

/-- A zero-sum vector of squared length 2m, away from the hub. -/
theorem leaves (a : X) (hn : 2*m+1 ≤ Fintype.card X) :
    ∃ z : Vector X, z a = 0 ∧ (∀ i, |z i| ≤ 1) ∧ (∑ i, z i) = 0 ∧ ∑ i, (z i)^2 = 2*(m:ℝ) := by
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq (show 2*m ≤ #(univ.erase a) by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  obtain ⟨t,ht,hk⟩ := exists_subset_card_eq (show m ≤ #s by omega)
  let u := s \ t
  have hu : #u = m := by rw [show u = _ from rfl,card_sdiff_of_subset ht]; omega
  let z (i : X) : ℝ := (if i ∈ t then 1 else 0) - (if i ∈ u then 1 else 0)
  have ha : a ∉ s := fun h => notMem_erase _ _ (hs h)
  refine ⟨z,by simp [z,u,ha,show a ∉ t from fun h => ha (ht h)],fun i => ?_,?_,?_⟩
  · unfold z; split_ifs <;> norm_num
  · simp [z,sum_sub_distrib,hk,hu]
  have h (i : X) : (z i)^2 = (if i ∈ t then 1 else 0) + (if i ∈ u then 1 else 0) := by
    by_cases hi : i ∈ t
    · simp [z,hi,show i ∉ u from fun h => (mem_sdiff.mp h).2 hi]
    by_cases hj : i ∈ u <;> norm_num [z,hi,hj]
  simp [h,sum_add_distrib,hk,hu,two_mul]

theorem cert (a : X) (hm : 0 < m) (hn : 2*m+1 ≤ Fintype.card X) :
    ∃ (v : Vector (Finset X)) (g : Vector (Finset X) →ₗ[ℝ] ℝ),
      (∀ x, tied (mapScore X) x → g x = 0) ∧ (∀ y, g (Pi.single y 1) ≤ 1) ∧
      g v = Fintype.card X * Real.sqrt (2*(m:ℝ)) ∧
      ∀ o, |mapScore X o v| ≤ 1 + Real.log (Fintype.card X) := by
  obtain ⟨s,hs,he⟩ := exists_subset_card_eq (show 2 ≤ #(univ.erase a) by
    rw [card_erase_of_mem (mem_univ _),card_univ]; omega)
  obtain ⟨z,ha,hz,h₀,h₂⟩ := leaves a hn
  obtain ⟨v,hv⟩ := contain_onto per_hit_ne (star a z)
  let b := Real.sqrt (2*(m:ℝ))
  let w (i : X) := (if i = a then b else 0) + z i
  have hw : w a = b := by simp [w,ha]
  have hb : b^2 = 2*(m:ℝ) := Real.sq_sqrt (by positivity)
  have hw₀ : ∑ i, w i = b := by simp [w,sum_add_distrib,h₀]
  have hw₂ : ∑ i, (w i)^2 = 4*(m:ℝ) := by
    have h (i) : (w i)^2 = (if i = a then b^2 else 0) + (z i)^2 := by
      by_cases hi : i = a <;> simp [hi,w,ha]
    simp only [h,sum_add_distrib,sum_ite_eq',mem_univ,if_true,h₂,hb]; ring
  have hwz : ∑ i, w i * z i = 2*(m:ℝ) := by
    refine Eq.trans (sum_congr rfl (g := fun i => (z i)^2) fun i _ => ?_) h₂
    by_cases hi : i = a <;> simp [hi,w,ha,pow_two]
  let g := price w s (4*m) (2*m)
  have hg : ∀ x, tied (mapScore X) x → g x = 0 := vanishes w a he hw₂ (by rw [hw₀,hb]; ring)
  have hp : (0:ℝ) < 4*m := by positivity
  refine ⟨v,(4*(m:ℝ))⁻¹ • g,fun x hx => by simp [hg x hx],fun y => ?_,?_,bound ha hz hv⟩
  · rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hp,mul_one]
    exact atom_bound w s hp.le (by positivity) _
  have ht : trace X v = 0 := by
    have he (i : X) : M {i} v = 0 := by rw [show M {i} v = star a z {i} from congrFun hv _]; simp [star]
    simp [trace,LinearMap.sum_apply,he]
  have hs' : M s v = 0 := by
    rw [show M s v = star a z s from congrFun hv _]
    simp [star,show a ∉ s from fun h => notMem_erase _ _ (hs h)]
  simp only [g,price,LinearMap.smul_apply,LinearMap.sub_apply,LinearMap.add_apply,smul_eq_mul,
    ht,hs',evaluation ha hv,hw,hwz]
  rw [← div_eq_inv_mul,div_eq_iff hp.ne']
  unfold b; ring

end APCut

/-- Every allowed size of the star gives a simultaneous rank deletion test. -/
theorem map_drops (X : Type*) [DecidableEq X] [Fintype X] {m : ℕ} (hm : 0 < m)
    (hn : 2*m+1 ≤ Fintype.card X) {ε : ℝ} (hε : 0 ≤ ε)
    (ht : 2*(1 + Real.log (Fintype.card X)) ≤ ε * (Fintype.card X * Real.sqrt (2*(m:ℝ)))) :
    dim (mapScore X) hε < Fintype.card X + (Fintype.card X).choose 2 - 2 := by
  have hJ : ∀ j ∈ ({1,2} : Finset ℕ), j ≤ Fintype.card X := by simp; omega
  have hr : rank (mapScore X) (ref X) = Fintype.card X + (Fintype.card X).choose 2 - 2 := by
    simpa only [count,sum_pair (by decide : 1 ≠ (2:ℕ)),card_pair (by decide : 1 ≠ (2:ℕ)),
      Nat.choose_one_right,mapScore,binary] using exact_size (X := X) reciprocal_dec per_hit_ne hJ
  let _ : Nonempty X := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,g,hz,hu,he,hv⟩ := APCut.cert (Classical.arbitrary X) hm hn
  have hp : (0:ℝ) < Fintype.card X := by exact_mod_cast Fintype.card_pos
  rw [← hr]
  refine cut_ratio hε _ v g hz (by rw [he]; positivity) hu (fun i j => ?_)
  rw [he]; linarith [(abs_le.mp (hv i)).2,(abs_le.mp (hv j)).1]

end ConvexReports.Approx
