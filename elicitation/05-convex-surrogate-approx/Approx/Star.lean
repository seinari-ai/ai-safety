import Approx.APCut
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # A signed star changes each MAP score by at most a harmonic sum -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.APCut
open Chain Rewards

variable {X : Type*} [DecidableEq X] [Fintype X] {a : X} {z : Vector X}
    {v : Vector (Finset X)}

def star (a : X) (z : Vector X) (s : Finset X) : ℝ :=
  if a ∈ s ∧ #s = 2 then -∑ i ∈ s, z i else 0

omit [Fintype X] in
theorem edge (ha : z a = 0) (i j : X) : star a z {i,j} =
    -((if i = a then z j else 0) + (if j = a then z i else 0)) := by
  by_cases hi : i = a <;> by_cases hj : j = a
  · simp [hi,hj,star,ha]
  · subst i; simp [star,hj,card_pair (Ne.symm hj),ha]
  · subst j; simp [star,hi,card_pair hi,ha]
  · simp [star,Ne.symm hi,Ne.symm hj,hi,hj]

omit [Fintype X] in
theorem star_sum (ha : z a = 0) (hz : ∀ i, |z i| ≤ 1) (s : Finset X) :
    |∑ t ∈ s.powerset, star a z t| ≤ #s := by
  let f (i : X) : Finset X := {a,i}
  have hs : (∑ t ∈ s.powerset ∩ s.image f, star a z t) = ∑ t ∈ s.powerset, star a z t := by
    apply sum_subset inter_subset_left
    intro t ht hn
    apply if_neg
    rintro ⟨hi,he⟩
    obtain ⟨j,_,hj⟩ := exists_eq_insert_iff.mpr (show ({a} : Finset X) ⊆ t ∧ #{a}+1 = #t by
      simp [hi,he])
    apply hn
    refine mem_inter.mpr ⟨ht,mem_image.mpr ⟨j,mem_powerset.mp ht ?_,?_⟩⟩
    · rw [← hj]; simp
    · rw [← hj]; exact pair_comm ..
  rw [← hs]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_card_nsmul _ _ 1 ?_).trans ?_)
  · intro t ht; obtain ⟨i,hi,rfl⟩ := mem_image.mp (mem_inter.mp ht).2
    simp [f,edge ha,ha,hz]
  · rw [nsmul_eq_mul,mul_one]; exact Nat.cast_le.mpr ((card_le_card inter_subset_right).trans card_image_le)

theorem prefix_bound (ha : z a = 0) (hz : ∀ i, |z i| ≤ 1)
    (h : contain per_hit v = star a z) (s : Finset X) (hs : 0 < #s) :
    |scalar {1,2} per_hit reciprocal v s| ≤ ((#s:ℝ))⁻¹ := by
  have he (t : Finset X) : (if #t ∈ ({1,2} : Finset ℕ) then star a z t else 0) = star a z t := by
    by_cases ht : #t = 2 <;> simp [star,ht]
  simp only [scalar,h,he,abs_mul,abs_of_pos (drop_pos _)]
  refine (mul_le_mul_of_nonneg_left (star_sum ha hz s) (drop_pos _).le).trans ?_
  have hp : (0:ℝ) < #s := by exact_mod_cast hs
  simp only [drop,reciprocal,if_neg hs.ne',if_neg (Nat.succ_ne_zero _),Nat.cast_add,Nat.cast_one]
  field_simp; linarith

omit [Fintype X] in
theorem walk_bound (f : Finset X → ℝ) (h : ∀ s, 0 < #s → |f s| ≤ ((#s:ℝ))⁻¹)
    {l : List X} {s : Finset X} (hl : l.Nodup) (hs : ∀ i ∈ l, i ∉ s) :
    |walk f s l| ≤ (harmonic (#s + l.length):ℝ) - harmonic #s := by
  induction l generalizing s with
  | nil => simp [walk]
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    have hx := hs i (by simp)
    have hh := ih (s := insert i s) hl (fun j hj hh => (mem_insert.mp hh).elim
      (fun he => hi (he ▸ hj)) (hs j (List.mem_cons_of_mem _ hj)))
    rw [walk]
    refine (abs_add_le ..).trans ((add_le_add (h _ (card_pos.mpr (insert_nonempty _ _))) hh).trans_eq ?_)
    rw [List.length_cons,card_insert_of_notMem hx,show #s + 1 + l.length = #s + (l.length+1) by omega,
      harmonic_succ #s]
    push_cast; ring

theorem bound (ha : z a = 0) (hz : ∀ i, |z i| ≤ 1) (h : contain per_hit v = star a z)
    (o : Order X) : |mapScore X o v| ≤ 1 + Real.log (Fintype.card X) := by
  have hl := (valid.mp o.property).nodup_iff.mpr (nodup_toList _)
  have he : o.val.length = Fintype.card X := by rw [(valid.mp o.property).length_eq,length_toList,card_univ]
  rw [mapScore,realize]
  exact le_trans (walk_bound _ (prefix_bound ha hz h) hl (by simp))
    (by simpa [he] using harmonic_le_one_add_log (Fintype.card X))

theorem evaluation (ha : z a = 0) (h : contain per_hit v = star a z)
    (w : Vector X) : quad w v = -2 * w a * (∑ i, w i * z i) := by
  have he (i j : X) : w i * w j * M {i,j} v =
      (if i = a then -(w a * (w j * z j)) else 0) +
      (if j = a then -(w a * (w i * z i)) else 0) := by
    rw [show M {i,j} v = star a z {i,j} from congrFun h _,edge ha]
    by_cases hi : i = a <;> by_cases hj : j = a <;> simp [hi,hj,ha] <;> ring
  rw [expand]; simp only [he,sum_add_distrib]
  rw [sum_comm (f := fun i j => if i = a then -(w a * (w j * z j)) else 0)]
  simp only [sum_ite_eq',mem_univ,if_true,sum_neg_distrib,← mul_sum]
  ring

end ConvexReports.Approx.APCut
