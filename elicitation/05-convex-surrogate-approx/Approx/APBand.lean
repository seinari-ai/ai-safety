import Approx.APWindow
import Approx.Entropy

/-! # Address each nonempty outcome by one size band -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.AP
open Entropy

variable {L n r i : ℕ}

def level (L n i : ℕ) := n / scale L ^ i

def lo (L n i : ℕ) := level L n i / (scale L * scale L)
def hi (L n i : ℕ) := level L n i * scale L

theorem base (h : 0 < L) : 2 ≤ scale L := by
  unfold scale; simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ L from h)

theorem address (h : 0 < L) (hp : 0 < r) (hn : r ≤ n) :
    ∃ j : Fin n, Cover L r (lo L n j.val) (hi L n j.val) := by
  let q := scale L
  have hq : 0 < q := scale_pos L
  let i := Nat.log q (n/r)
  have hr : 0 < n/r := Nat.div_pos hn hp
  have hx : q^i ≤ n/r := Nat.pow_log_le_self q hr.ne'
  have hx' : n/r < q^(i+1) := Nat.lt_pow_succ_log_self (base h) _
  have he : i < n := calc
    _ < 2^i := Nat.lt_two_pow_self
    _ ≤ q^i := Nat.pow_le_pow_left (base h) _
    _ ≤ _ := hx.trans (Nat.div_le_self ..)
  let m := level L n i
  have hm : r ≤ m := (Nat.le_div_iff_mul_le (by positivity : 0 < q^i)).mpr
    ((Nat.mul_comm ..).trans_le ((Nat.le_div_iff_mul_le hp).mp hx))
  have hl : m/q < r := by
    unfold m level; rw [Nat.div_div_eq_div_mul,← pow_succ]
    exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr
      (((Nat.div_lt_iff_lt_mul hp).mp hx').trans_eq (Nat.mul_comm ..))
  refine ⟨⟨i,he⟩,h,hp,?_,Nat.mul_le_mul_right q hm,?_⟩
  · apply le_trans _ hl.le
    apply (Nat.le_div_iff_mul_le hq).mpr
    rw [mul_assoc]; exact Nat.div_mul_le_self ..
  have hs : m < (lo L n i+1)*(q*q) := (Nat.div_lt_iff_lt_mul (by positivity)).mp
    (Nat.lt_succ_self (lo L n i))
  change m*q < (lo L n i + 1)*q^3
  exact (Nat.mul_lt_mul_of_pos_right hs hq).trans_eq (by ring)

variable {X : Type*} [Fintype X]

theorem alphabet (h : 0 < L) (i : ℕ) :
    Fintype.card (Small X (hi L (Fintype.card X) i)) ≤
      2^bits (Fintype.card X) (i-1) := by
  apply entropy
  intro s
  cases i with
  | zero => simpa using card_le_univ s.val
  | succ i =>
    rw [Nat.add_sub_cancel]
    apply le_trans s.property
    apply le_trans _ (Nat.div_le_div_left (Nat.pow_le_pow_left (base h) i) (by positivity))
    rw [hi,level,pow_succ,← Nat.div_div_eq_div_mul]; exact Nat.div_mul_le_self ..

def width (L n i : ℕ) := 2048 * bill L ^ 2 * (bits n (i-1) + 1)

theorem total (L n : ℕ) : (∑ i : Fin n, width L n i.val) ≤ 22528 * bill L ^ 2 * n := by
  simp only [width,← mul_sum]
  exact (Nat.mul_le_mul_left _ (all n)).trans_eq (by ring)

end ConvexReports.Approx.AP
