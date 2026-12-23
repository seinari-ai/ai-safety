import Approx.Swaps
import Approx.Bridge
import Approx.Cube

/-!
# Inverse-polynomial error still costs superpolynomial dimension

Intersections of k miss predicates generate the parity of k bits. Condition
on one zero miss moment per layer, including the total at layer zero. On the
resulting flat, every parity test has small operator norm. Duality and the
moment barrier force the codimension to grow with the entire layer.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Chain Rewards Walsh Cube

variable {X : Type*} [DecidableEq X] [Fintype X] {k : ℕ} {ε D : ℝ}

def anchor (X : Type*) [DecidableEq X] [Fintype X] (j : ℕ) : Finset X :=
  ((univ : Finset X).toList.take j).toFinset

theorem anchor_size (s : Finset X) : #(anchor X #s) = #s := by
  rw [anchor,List.toFinset_card_of_nodup ((nodup_toList _).sublist (List.take_sublist ..)),
    List.length_take,length_toList,card_univ,Nat.min_eq_left (card_le_univ _)]

def taps (X : Type*) [DecidableEq X] [Fintype X] (k : ℕ) :=
  LinearMap.pi fun j : Fin (k+1) => emptyMass (anchor X j.val)

theorem taps_zero {v : Vector (Finset X)} (h : taps X k v = 0) : ∑ y, v y = 0 := by
  have hz : anchor X 0 = ∅ := card_eq_zero.mp (anchor_size ∅)
  have h₀ : emptyMass (anchor X 0) v = 0 := congrFun h 0
  simpa [hz,emptyMass_apply,zeta] using h₀

theorem taps_bound (hD : 0 ≤ D) {v : Vector (Finset X)} (hz : taps X k v = 0)
    (h : ∀ a b : Order X, |MRR X a v - MRR X b v| ≤ D)
    (s : Finset X) (hs : #s ≤ k) : |emptyMass s v| ≤ factor k * D := by
  have e : emptyMass (anchor X #s) v = 0 := congrFun hz ⟨#s,Nat.lt_succ_of_le hs⟩
  have he := emptyMass_span hD h (anchor_size s).symm
  rw [e,sub_zero] at he
  exact he.trans (mul_le_mul_of_nonneg_right (factor_le hs) hD)

omit [Fintype X] in
theorem bit_miss (i : X) (y s : Finset X) :
    bit y i * missed y s = 2 * missed y (insert i s) - missed y s := by
  by_cases hi : i ∈ y <;> by_cases h : Disjoint s y <;>
    simp [bit,hi,missed,h,disjoint_insert_left]; ring

theorem blend {v : Vector (Finset X)}
    (h : ∀ s : Finset X, #s ≤ k → |emptyMass s v| ≤ D)
    (t s : Finset X) (hs : #t + #s ≤ k) :
    |∑ y, v y * (sign y t * missed y s)| ≤ 3^#t * D := by
  induction t using Finset.induction_on generalizing s with
  | empty => simpa [sign,emptyMass,test_apply] using h s (by simpa using hs)
  | @insert i t hi ih =>
    rw [card_insert_of_notMem hi] at hs ⊢
    have h₁ := ih (insert i s) (by have := card_insert_le i s; omega)
    have h₂ := ih s (by omega)
    have he (y : Finset X) : v y * (sign y (insert i t) * missed y s) =
        2 * (v y * (sign y t * missed y (insert i s))) - v y * (sign y t * missed y s) := by
      rw [show sign y (insert i t) = bit y i * sign y t from prod_insert hi,
        mul_right_comm (bit y i),bit_miss]
      ring
    simp only [he,sum_sub_distrib,← mul_sum,pow_succ]
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_of_pos (show (0:ℝ) < 2 by norm_num)]
    linarith

theorem parity_bound {v : Vector (Finset X)}
    (h : ∀ s : Finset X, #s ≤ k → |emptyMass s v| ≤ D) (i : Layer X k) :
    |∑ y, v y * chars i y| ≤ 3^k * D := by
  simpa [i.property,missed,chars] using blend h i.val ∅ (by simp [i.property])

omit [Fintype X] in
theorem sign_abs (y t : Finset X) : |sign y t| = 1 := by
  unfold sign
  rw [Finset.abs_prod]
  exact prod_eq_one fun i _ => by unfold bit; split <;> norm_num

def tolerance (k : ℕ) (ε : ℝ) := 32 * 3^k * factor k * ε ≤ 1

/-- For every k and every allowed tolerance the price map would
approximate all binomial(n,k) order-k parities in d+k+1 dimensions. -/
theorem hard {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hε : 0 ≤ ε) (ht : tolerance k ε)
    (hc : Via (laws (Finset X)) (fun i => near (MRR X) ε i.val) E) :
    (((Fintype.card X).choose k):ℝ)^4 ≤
      8 * (Fintype.card X).choose k * (128*7^k*((finrank ℝ E:ℝ)+k+1))^4 := by
  obtain ⟨H,h⟩ := width hc ((hit_tie reciprocal_dec _).mpr (fun _ _ _ => rfl))
  let F := H.prod (taps X k)
  let x (y : Finset X) (i : Layer X k) := chars i y
  have hm : moments x 4 (7^k) := Cube.moment
  have hd : 0 < finrank ℝ (Dual ℝ E × Coord (k+1)) := by
    rw [finrank_prod,dim_coord]; omega
  have test (v : Vector (Finset X)) (hv : F v = 0) (i : Layer X k) :
      |∑ y, v y * x y i| ≤ (Fintype.card (Finset X):ℝ)/16 * ‖v‖ := by
    by_cases hz : v = 0
    · simp [hz]
    have hp := norm_pos_iff.mpr hz
    have hu (y) : |v y| ≤ ‖v‖ := (Real.norm_eq_abs _).symm.le.trans (norm_le_pi_norm v y)
    have hH : H v = 0 := congrArg Prod.fst hv
    have hF : taps X k v = 0 := congrArg Prod.snd hv
    have hh := h v hH (taps_zero hF) _ _ hp hp (fun y => (abs_le.mp (hu y)).1)
      (fun y => (abs_le.mp (hu y)).2)
    refine (parity_bound (taps_bound (by positivity) hF hh) i).trans ?_
    unfold tolerance at ht
    linarith only [mul_le_mul_of_nonneg_right ht
      (show (0:ℝ) ≤ Fintype.card (Finset X) * ‖v‖ by positivity)]
  have hh := barrier (by decide : 0 < 4) x (fun y i => sign_abs y i.val) (by positivity) hm hd
    (H := F) test
  simpa only [Layer,Fintype.card_finset_len,finrank_prod,Subspace.dual_finrank_eq,
    dim_coord,Nat.cast_add,Nat.cast_one,add_assoc] using hh

theorem lower (X : Type*) [DecidableEq X] [Fintype X] (hε : 0 ≤ ε) (ht : tolerance k ε) :
    (((Fintype.card X).choose k):ℝ)^4 ≤
      8 * (Fintype.card X).choose k * (128*7^k*((dim (MRR X) hε:ℝ)+k+1))^4 := by
  simpa only [dim_coord] using hard hε ht (via (spec (MRR X) hε))

end ConvexReports.Approx
