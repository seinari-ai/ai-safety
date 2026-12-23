import Pure.ObjectiveSlice
import Pure.ObjectiveProjection

/-! A fixed horizontal grid implements the strip mask at all scales.
A transverse slice meets boundedly many cells of each marked strip. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset
noncomputable section
variable {S : Finset F} {a t b l : ℝ} {g : F → ℝ}

abbrev Key := ℤ × ℤ
def key (l : ℝ) (q : F) : Key := (cell l (q.x 0),cell l (q.x 1))
def keep (l : ℝ) (g : F → ℝ) (p : F) (i : Key) : Prop :=
  |i.1*l/4-p.x 0+g p*(i.2*l/4-p.x 1)| ≤ 2*l
instance (l : ℝ) (g : F → ℝ) (p : F) (i : Key) : Decidable (keep l g p i) := by unfold keep; infer_instance

def marked (S : Finset F) (l : ℝ) (g : F → ℝ) (φ : ℝ → ℝ) (b : ℝ) :=
  ∑ p ∈ S, ∑ q ∈ S, if keep l g p (key l q) then φ (offset p q/b) else 0

theorem mask (hl : 0 < l) {p : F} (hp : |g p| ≤ 1) (q : F) :
    (|q.x 0-p.x 0+g p*(q.x 1-p.x 1)| ≤ l → keep l g p (key l q)) ∧
    (keep l g p (key l q) → |q.x 0-p.x 0+g p*(q.x 1-p.x 1)| ≤ 3*l) := by
  have x := quant hl (q.x 0); have y := quant hl (q.x 1)
  have u : |g p*(q.x 1-snap l (q.x 1))| ≤ l/4 := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hp).trans (abs_le.mpr ⟨by linarith,by linarith⟩)
  change (_ → |snap l (q.x 0)-p.x 0+g p*(snap l (q.x 1)-p.x 1)| ≤ 2*l) ∧
    (|snap l (q.x 0)-p.x 0+g p*(snap l (q.x 1)-p.x 1)| ≤ 2*l → _)
  simp only [abs_le] at u ⊢; constructor <;> intro h <;> constructor <;> linarith

def sl (a b : ℝ) (q : F) := (⌊(q.x 1-a*q.x 0)/b⌋ : ℤ)*b

theorem slab (hb : 0 < b) (a : ℝ) (q : F) : |q.x 1-a*q.x 0-sl a b q| ≤ b := by
  unfold sl; rw [abs_le]; constructor <;> linarith [(le_div_iff₀ hb).mp (Int.floor_le ((q.x 1-a*q.x 0)/b)),
    (div_lt_iff₀ hb).mp (Int.lt_floor_add_one ((q.x 1-a*q.x 0)/b))]

def pts (S : Finset F) (a b t : ℝ) := S.filter (fun q => sl a b q=t)
def tiles (S : Finset F) (l a b t : ℝ) := (pts S a b t).image (key l)
def lines (S : Finset F) (l : ℝ) (g : F → ℝ) (i : Key) := S.filter (fun p => keep l g p i)

private theorem transv {x y : ℝ} (hl : 0 < l) (ha : |a| ≤ 1/2) {u : ℝ} (hu : |u| ≤ 1)
    (s : |y-a*x| ≤ 2*l) (r : |x+u*y| ≤ 6*l) : |x| ≤ 15*l+3*l ∧ |y| ≤ 15*l+3*l := by
  have z := abs_sub (y-a*x) (-(a*x))
  rw [sub_neg_eq_add,sub_add_cancel,abs_neg,abs_mul] at z
  have j := abs_sub (x+u*y) (u*y); rw [add_sub_cancel_right,abs_mul] at j
  constructor <;> linarith [mul_le_of_le_one_left (abs_nonneg y) hu,mul_le_mul_of_nonneg_right ha (abs_nonneg x)]

theorem few (S : Finset F) (hb : 0 < b) (bl : b ≤ l) (ha : |a| ≤ 1/2) (t : ℝ)
    {p : F} (hg : |g p| ≤ 1) : (((tiles S l a b t).filter (keep l g p)).card:ℝ) ≤ 180^2 := by
  let E := (tiles S l a b t).filter (keep l g p)
  have hl := hb.trans_le bl
  by_cases ne : E.Nonempty
  · obtain ⟨i,hi⟩ := ne
    obtain ⟨q,hq,rfl⟩ := mem_image.mp (mem_filter.mp hi).1
    have maps (j : Key) (hj : j ∈ E) : j-key l q ∈ bins (6*l) l ×ˢ bins (6*l) l := by
      obtain ⟨r,hr,rfl⟩ := mem_image.mp (mem_filter.mp hj).1
      have s := slab hb a q; rw [(mem_filter.mp hq).2] at s
      have z := slab hb a r; rw [(mem_filter.mp hr).2] at z
      have x := (mask hl hg q).2 (mem_filter.mp hi).2
      have y := (mask hl hg r).2 (mem_filter.mp hj).2
      obtain ⟨l₁,l₂⟩ := transv (x := r.x 0-q.x 0) (y := r.x 1-q.x 1) hl ha hg
        (abs_le.mpr (by rw [abs_le] at s z; constructor <;> linarith))
        (abs_le.mpr (by rw [abs_le] at x y; constructor <;> linarith))
      exact mem_product.mpr ⟨bins_mem hl (by linarith : |r.x 0-q.x 0| ≤ 3*(6*l)),
        bins_mem hl (by linarith : |r.x 1-q.x 1| ≤ 3*(6*l))⟩
    have bound := card_le_card_of_injOn (fun j => j-key l q) maps (fun _ _ _ _ h => sub_left_inj.mp h)
    apply (Nat.cast_le.mpr bound).trans
    rw [card_product,Nat.cast_mul,← sq]
    have v := bins_size hl (by linarith : l ≤ 6*l); rw [mul_div_cancel_right₀ _ hl.ne'] at v
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  · change (E.card:ℝ) ≤ _; simp [not_nonempty_iff_eq_empty.mp ne]

theorem charges (S : Finset F) (hb : 0 < b) (bl : b ≤ l) (ha : |a| ≤ 1/2) (t : ℝ)
    (hg : ∀ p ∈ S, |g p| ≤ 1) :
    (∑ i ∈ tiles S l a b t, proj (lines S l g i) a t b) ≤ 180^2*proj S a t b := by
  let R (p q : F) := if |(c p+a*d p)-(c q+a*d q)| ≤ 100*b ∧ |(z p+t*d p)-(z q+t*d q)| ≤ 100*b then (1:ℝ) else 0
  have h (i : Key) : proj (lines S l g i) a t b ≤ ∑ p ∈ S, if keep l g p i then ∑ q ∈ S, R p q else 0 := by
    rw [← sum_filter]; apply sum_le_sum; intro p _
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => by split <;> norm_num)
  apply (sum_le_sum (fun i _ => h i)).trans
  rw [sum_comm,proj,coll,mul_sum]; apply sum_le_sum; intro p hp
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (few S hb bl ha t (hg p hp)) (sum_nonneg (fun q _ => by unfold R; split <;> norm_num))

#print axioms charges
end
end ObjectiveTransport.Triple.CPZProof.Slice
