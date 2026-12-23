import Approx.APTensor
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # A sliding prefix window and its exact error account

Short prefixes pay by count, long ones telescope the reciprocal drop,
and prefixes in the window pay a logarithmic price for Gram error.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx.AP
open Chain

variable {L r u v i : ℕ}

def scale (L : ℕ) := 2^L
def bill (L : ℕ) := 3 * L * scale L

structure Cover (L r u v : ℕ) : Prop where
  depth : 0 < L
  pos : 0 < r
  left : u * scale L ≤ r
  right : r * scale L ≤ v
  span : v+1 ≤ (u+1)*scale L^3

theorem scale_pos (L : ℕ) : 0 < scale L := by unfold scale; positivity

theorem bill_pos (h : 0 < L) : 0 < bill L := by unfold bill; have := scale_pos L; positivity

theorem Cover.order (h : Cover L r u v) : u ≤ v :=
  (Nat.le_mul_of_pos_right _ (scale_pos L)).trans (h.left.trans
    ((Nat.le_mul_of_pos_right _ (scale_pos L)).trans h.right))

def pot (L r u v i : ℕ) : ℝ := (min i u:ℕ) / (2 * (r:ℝ)) -
    (r:ℝ) * reciprocal (max i v + 1) + log ((min (max i u) v:ℕ) + 1:ℝ) / (2 * bill L)

theorem opening (h : Cover L r u v) (hi : i < u) :
    pot L r u v (i+1) - pot L r u v i = 1 / (2*(r:ℝ)) := by
  have hv := h.order
  have hh := hi.trans_le hv
  simp only [pot,min_eq_left hi.le,min_eq_left (Nat.succ_le_of_lt hi),max_eq_right hh.le,
    max_eq_right (Nat.succ_le_of_lt hh),max_eq_right hi.le,max_eq_right (Nat.succ_le_of_lt hi),
    Nat.cast_succ]; ring

theorem suffix (h : Cover L r u v) (hi : v ≤ i) :
    pot L r u v (i+1) - pot L r u v i = r * drop reciprocal (i+1) := by
  have hh := h.order.trans hi
  simp only [pot,min_eq_right hh,min_eq_right (Nat.le_succ_of_le hh),max_eq_left hi,
    max_eq_left (Nat.le_succ_of_le hi),max_eq_left hh,max_eq_left (Nat.le_succ_of_le hh),
    min_eq_right hi,min_eq_right (Nat.le_succ_of_le hi),drop]; ring

theorem log_rise (i : ℕ) : 1 / (i+2:ℝ) ≤ log ((i:ℝ)+1+1) - log (i+1:ℝ) := by
  have h := log_le_sub_one_of_pos (show 0 < ((i:ℝ)+1)/(i+1+1) by positivity)
  rw [log_div (by positivity) (by positivity),show ((i:ℝ)+1)/(i+1+1) - 1 = -(1/(i+2)) by
    field_simp; ring] at h
  linarith

theorem middle (r : ℕ) (hl : u ≤ i) (hr : i < v) :
    (1:ℝ) / bill L / (2*(i+2:ℝ)) ≤ pot L r u v (i+1) - pot L r u v i := by
  simp only [pot,min_eq_right hl,min_eq_right (Nat.le_succ_of_le hl),max_eq_right hr.le,
    max_eq_right (Nat.succ_le_of_lt hr),max_eq_left hl,max_eq_left (Nat.le_succ_of_le hl),
    min_eq_left hr.le,min_eq_left (Nat.succ_le_of_lt hr),Nat.cast_succ]
  exact le_trans (le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)) ((div_le_div_of_nonneg_right (log_rise i) (show (0:ℝ) ≤ 2*bill L by positivity)).trans_eq (by ring))

theorem log_price (h : Cover L r u v) (i : ℕ) :
    log ((min (max i u) v:ℕ)+1:ℝ) - log (u+1:ℝ) ≤ 3 * (L:ℝ) := by
  have hh : ((min (max i u) v:ℕ)+1:ℝ) ≤ ((u:ℝ)+1) * (2:ℝ)^(3*L) := by
    rw [mul_comm 3 L,pow_mul]; exact_mod_cast (Nat.succ_le_succ (min_le_right (max i u) v)).trans h.span
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity),log_pow] at ht; rw [Nat.cast_mul,Nat.cast_ofNat] at ht
  linarith [mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2))
    (Nat.cast_nonneg L : (0:ℝ) ≤ L)]

theorem cost (h : Cover L r u v) (i : ℕ) :
    pot L r u v i - pot L r u v 0 ≤ (2:ℝ)/scale L := by
  have hp := h.pos
  have hl := h.depth
  have hq := scale_pos L
  have ha : (min i u:ℕ) / (2 * (r:ℝ)) ≤ 1 / (2 * (scale L:ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [show ((min i u:ℕ):ℝ)*scale L ≤ r by
      exact_mod_cast (Nat.mul_le_mul_right _ (min_le_right i u)).trans h.left]
  have hb : (r:ℝ)*reciprocal (v+1) ≤ 1 / (scale L:ℝ) := by
    rw [reciprocal,if_neg (Nat.succ_ne_zero _),← mul_div_assoc,mul_one,
      div_le_div_iff₀ (by positivity) (by positivity),one_mul]
    exact_mod_cast Nat.le_succ_of_le h.right
  have hc : (log ((min (max i u) v:ℕ)+1:ℝ) - log (u+1:ℝ)) / (2*bill L) ≤ 1 / (2 * (scale L:ℝ)) := by
    unfold bill; simp only [Nat.cast_mul,Nat.cast_ofNat]; rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (log_price h i) (Nat.cast_nonneg (scale L) : (0:ℝ) ≤ _)]
  have hd : 0 ≤ (r:ℝ)*reciprocal (max i v+1) := by
    rw [reciprocal,if_neg (Nat.succ_ne_zero _)]; positivity
  simp only [pot,min_eq_left (Nat.zero_le u),max_eq_right (Nat.zero_le u),max_eq_right (Nat.zero_le v),min_eq_left h.order,Nat.cast_zero,zero_div]
  apply le_trans _ ((add_le_add (add_le_add ha hb) hc).trans_eq (show (1:ℝ)/(2*scale L) + 1/scale L + 1/(2*scale L) = 2/scale L by ring))
  rw [sub_div]; linarith only [hd]

end ConvexReports.Approx.AP
