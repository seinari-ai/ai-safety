import Approx.APFront

/-! # A pair of disjoint relevance sets forces a constant loss

Promote a prescribed core of k certain hits on either side. Every prefix
improves weakly. Up to k the two improvements total at least 1/(2n)
per position, whatever the proposed common order.
-/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.AP
open Chain Targets

variable {X : Type*} [Fintype X] [DecidableEq X] {s t y z : Finset X} {j k : ℕ} {ε : ℝ}

def benefit (a : Order X) (s y : Finset X) (i : ℕ) : ℝ := drop reciprocal (i+1) *
    ((((hits (promote a s) (i+1) y:ℝ) + (hits (promote a s) (i+1) y).choose 2) -
    ((hits a (i+1) y:ℝ) + (hits a (i+1) y).choose 2)) * per_hit #y)

theorem change (a : Order X) (s y : Finset X) :
    mapScore X (promote a s) (Pi.single y 1) - mapScore X a (Pi.single y 1) =
    ∑ i ∈ range (Fintype.card X), benefit a s y i := by
  rw [formula,formula,← sum_sub_distrib]
  apply sum_congr rfl; intros; unfold benefit; ring

theorem nonneg (a : Order X) (hs : s ⊆ y) (hj : j < Fintype.card X) : 0 ≤ benefit a s y j := by
  have hh := grows a hs hj
  refine mul_nonneg (drop_pos _).le (mul_nonneg (sub_nonneg.mpr ?_) ?_)
  · exact add_le_add (Nat.cast_le.mpr hh) (Nat.cast_le.mpr (Nat.choose_le_choose _ hh))
  unfold per_hit; split <;> positivity

theorem balance {u v n : ℕ} (h : u+v ≤ n) :
    (u:ℝ) + u.choose 2 + ((v:ℝ) + v.choose 2) ≤ n + (n.choose 2:ℝ) := by
  have hl : (u:ℝ) + v ≤ n := by exact_mod_cast h
  have he := mul_le_mul hl (add_le_add_left hl 1) (by positivity) (by positivity)
  linarith [triangle n,triangle u,triangle v,show 0 ≤ (u:ℝ)*v by positivity]

theorem charge (a : Order X) (hs : s ⊆ y) (hj : j+1 ≤ #s) :
    drop reciprocal (j+1) * ((j+1:ℕ) + (((j+1).choose 2):ℝ) -
      ((hits a (j+1) y:ℝ) + (hits a (j+1) y).choose 2)) ≤ Fintype.card X * benefit a s y j := by
  have hy := card_le_card hs
  have hp : 0 < #y := by omega
  have he := nonneg (j := j) a hs (lt_of_lt_of_le (by omega) (card_le_univ y))
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_univ y)) he)
  rw [benefit,early a hs hj,per_hit,if_neg hp.ne']
  have : (0:ℝ) < #y := by exact_mod_cast hp
  apply le_of_eq; field_simp

theorem joint (a : Order X) (hs : s ⊆ y) (ht : t ⊆ z) (hd : Disjoint y z)
    (hj : j+1 ≤ #s) (hj' : j+1 ≤ #t) :
    (1:ℝ)/2 ≤ Fintype.card X * (benefit a s y j + benefit a t z j) := by
  have hf : j+1 ≤ Fintype.card X := hj.trans (card_le_univ _)
  have hm : hits a (j+1) y + hits a (j+1) z ≤ j+1 := by
    have hh : Disjoint (front a (j+1) ∩ y) (front a (j+1) ∩ z) :=
      hd.mono inter_subset_right inter_subset_right
    exact (card_union_of_disjoint hh).symm.trans_le ((card_le_card
      (union_subset inter_subset_left inter_subset_left)).trans_eq (size _ hf))
  have he : drop reciprocal (j+1) * (((j+1:ℕ):ℝ) + (j+1).choose 2) = 1/2 := by
    have h₀ := triangle (j+1)
    rw [drop,reciprocal,reciprocal,if_neg (Nat.succ_ne_zero _),if_neg (Nat.succ_ne_zero _)]
    push_cast at h₀ ⊢; field_simp; linarith
  linarith only [he,charge a hs hj,charge a ht hj',mul_le_mul_of_nonneg_left (balance hm)
    (drop_pos (j+1)).le]

theorem price (a : Order X) (hs : s ⊆ y) (ht : t ⊆ z) (hd : Disjoint y z)
    (hk : k ≤ #s) (hk' : k ≤ #t)
    (hl : mapScore X (promote a s) (Pi.single y 1) - mapScore X a (Pi.single y 1) ≤ ε)
    (hr : mapScore X (promote a t) (Pi.single z 1) - mapScore X a (Pi.single z 1) ≤ ε) :
    (k:ℝ) ≤ 4 * Fintype.card X * ε := by
  rw [change] at hl hr
  have step (y s : Finset X) (hs : s ⊆ y)
      (h : ∑ i ∈ range (Fintype.card X), benefit a s y i ≤ ε) :
      ∑ i ∈ range k, benefit a s y i ≤ ε :=
    le_trans (sum_le_sum_of_subset_of_nonneg (range_mono (hk.trans (card_le_univ _)))
      (fun _ hi _ => nonneg _ hs (mem_range.mp hi))) h
  have he := sum_le_sum (s := range k) (fun j hj => joint a hs ht hd
    ((Nat.succ_le_of_lt (mem_range.mp hj)).trans hk) ((Nat.succ_le_of_lt (mem_range.mp hj)).trans hk'))
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib] at he
  linarith [mul_le_mul_of_nonneg_left (add_le_add (step y s hs hl) (step z t ht hr))
    (Nat.cast_nonneg (α := ℝ) (Fintype.card X))]

end ConvexReports.Approx.AP
