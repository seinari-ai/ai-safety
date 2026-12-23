import Approx.APFront
import Approx.Sketch

/-! # Unit-scale tensors for the average-precision prefix kernel -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.AP
open JL Chain

variable {X : Type*} [DecidableEq X] [Fintype X] {j : ℕ} {y : Finset X}

def flag (s : Finset X) (i : X) : ℝ := if i ∈ s then 1 else 0

def lift (s : Finset X) : Vector (X ⊕ X × X) :=
  Sum.elim (flag s) (fun u => flag s u.1 * flag s u.2)

def phi (s : Finset X) (u : X ⊕ X × X) := lift s u / #s

theorem flag_dot (s t : Finset X) : dot (flag s) (flag t) = (#(s ∩ t):ℝ) := by
  rw [dot]
  rw [show s ∩ t = univ.filter (fun i => i ∈ s ∩ t) by ext; simp,← sum_boole]
  apply sum_congr rfl; intro i _; simp [flag]; split_ifs <;> simp_all

theorem inner (s t : Finset X) : dot (phi s) (phi t) =
    ((#(s ∩ t):ℝ) * (#(s ∩ t)+1)) / (#s * (#t:ℝ)) := by
  have he := flag_dot s t
  unfold dot at he
  have hh : dot (lift s) (lift t) = (#(s ∩ t):ℝ) * (#(s ∩ t)+1) := by
    rw [dot,Fintype.sum_sum_type,Fintype.sum_prod_type]
    simp only [lift,Sum.elim_inl,Sum.elim_inr,he]
    rw [mul_add,mul_one,add_comm]
    congr 1
    rw [← he,sum_mul]
    apply sum_congr rfl; intro i _; rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [← hh,dot,dot,Finset.sum_div]
  exact sum_congr rfl fun _ _ => div_mul_div_comm ..

theorem energy (s : Finset X) : sq (phi s) ≤ 2 := by
  rw [show sq (phi s) = dot (phi s) (phi s) by simp [sq,dot,pow_two],inner,inter_self]
  by_cases hs : #s = 0
  · simp [hs]
  have hh : (1:ℝ) ≤ #s := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hs
  rw [div_le_iff₀ (by positivity)]; nlinarith

def tick (a : Order X) (y : Finset X) (i : ℕ) := drop reciprocal (i+1) *
    (((hits a (i+1) y:ℝ) + (hits a (i+1) y).choose 2) * per_hit #y)

theorem tensor (a : Order X) (hj : j < Fintype.card X) (hy : 0 < #y) :
    tick a y j = dot (phi (front a (j+1))) (phi y) / (2*(j+2:ℝ)) := by
  rw [tick,inner,size _ hj,drop,reciprocal,reciprocal,if_neg (Nat.succ_ne_zero _),
    if_neg (Nat.succ_ne_zero _),per_hit,if_neg hy.ne']
  have hh := triangle (hits a (j+1) y)
  change _ = ((hits a (j+1) y:ℝ) * (hits a (j+1) y + 1) / (((j+1:ℕ):ℝ) * #y)) / _
  rw [← hh]; push_cast; field_simp; ring

theorem lower (a : Order X) (y : Finset X) (i : ℕ) : 0 ≤ tick a y i := by
  unfold tick; apply mul_nonneg (drop_pos _).le
  unfold per_hit; split <;> positivity

theorem small (a : Order X) (hj : j < Fintype.card X) (hy : 0 < #y) :
    tick a y j ≤ 1 / (2 * (#y:ℝ)) := by
  have hh : hits a (j+1) y ≤ j+1 := (card_le_card inter_subset_left).trans_eq (size _ hj)
  unfold tick
  apply le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr hh) (Nat.cast_le.mpr (Nat.choose_le_choose 2 hh)))
    (by rw [per_hit,if_neg hy.ne']; positivity)) (drop_pos _).le)
  rw [drop,reciprocal,reciprocal,if_neg (Nat.succ_ne_zero _),if_neg (Nat.succ_ne_zero _),
    per_hit,if_neg hy.ne']
  have h := triangle (j+1)
  push_cast at h ⊢
  apply le_of_eq; field_simp; linarith

theorem large (a : Order X) (j : ℕ) (hy : 0 < #y) : tick a y j ≤ #y * drop reciprocal (j+1) := by
  have hh : hits a (j+1) y ≤ #y := card_le_card inter_subset_right
  have hz : (1:ℝ) ≤ #y := by exact_mod_cast hy
  rw [tick,mul_comm (#y:ℝ),per_hit,if_neg hy.ne']
  apply mul_le_mul_of_nonneg_left _ (drop_pos _).le
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity)]
  apply le_trans (add_le_add (Nat.cast_le.mpr hh) (Nat.cast_le.mpr (Nat.choose_le_choose 2 hh)))
  nlinarith [triangle #y]

end ConvexReports.Approx.AP
