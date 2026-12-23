import Approx.Features

/-!
# A one-sided miss polynomial

On the positive counts a shifted, doubled Chebyshev polynomial stays in
[−1,1]. At zero it first gains a constant advantage in degree √n and then
squares that advantage at every doubling. No approximation to a probability
law is used and the guarantee holds on individual relevance vectors.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Chain

def wave : ℕ → ℝ → ℝ
  | 0, x => x
  | r+1, x => 2*(wave r x)^2 - 1

theorem inside (r : ℕ) {x : ℝ} (hl : -1 ≤ x) (hu : x ≤ 1) :
    -1 ≤ wave r x ∧ wave r x ≤ 1 := by
  induction r with
  | zero => exact ⟨hl,hu⟩
  | succ r ih =>
    rw [wave]; constructor
    · nlinarith [sq_nonneg (wave r x)]
    · nlinarith [ih.1,ih.2]

theorem outside (r : ℕ) {x : ℝ} : 1 + 4^r*x ≤ wave r (1+x) := by
  induction r with
  | zero => simp [wave]
  | succ r ih =>
    rw [wave,pow_succ]
    nlinarith [sq_nonneg (wave r (1+x)-1)]

theorem amplify (r l : ℕ) {x : ℝ} (h : 3 ≤ wave r x) :
    3^(2^l) ≤ wave (r+l) x := by
  induction l with
  | zero => simpa using h
  | succ l ih =>
    rw [← Nat.add_assoc,wave,pow_succ,pow_mul]
    have ha : (1:ℝ) ≤ 3 ^ (2^l) := one_le_pow₀ (by norm_num)
    nlinarith

def edge (n : ℕ) : ℝ := 1 + 2/(n : ℝ)

theorem boost {n r : ℕ} (l : ℕ) (hn : 0 < n) (hr : n ≤ 4^r) :
    3^(2^l) ≤ wave (r+l) (edge n) := by
  apply amplify
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : (n:ℝ) ≤ 4^r := by exact_mod_cast hr
  refine le_trans ?_ (outside r (x := 2/n))
  rw [← mul_div_assoc,← sub_le_iff_le_add',le_div_iff₀ hn']
  linarith

variable {X : Type*} [DecidableEq X] [Fintype X]

def arg (s y : Finset X) : ℝ := edge (Fintype.card X) - (2 / Fintype.card X : ℝ) * #(s ∩ y)

def mask (r : ℕ) (s y : Finset X) : ℝ :=
  -(1 + wave r (arg s y)) / (1 + wave r (edge (Fintype.card X)))

theorem mask_degree (r : ℕ) (s : Finset X) : low (2^r) (mask r s) := by
  have h : low (2^r) (fun y => wave r (arg s y)) := by
    induction r with
    | zero =>
      rw [pow_zero]
      exact (low.const _).sub ((low.hits s).scale _)
    | succ r ih =>
      rw [pow_succ,mul_two]
      simp only [wave,pow_two]
      exact ((ih.mul ih).scale 2).sub (low.const 1)
  unfold mask
  simpa only [div_eq_inv_mul,neg_one_mul] using
    (((low.const 1).add h).scale (-1)).scale ((1 + wave r (edge (Fintype.card X)))⁻¹)

theorem mask_error [Nonempty X] {r : ℕ} {b : ℝ} (hb : 0 ≤ b)
    (h : b ≤ wave r (edge (Fintype.card X))) (s y : Finset X) :
    0 ≤ missed y s - mask r s y ∧ missed y s - mask r s y ≤ 2/(1+b) := by
  have he : 0 < 1 + wave r (edge (Fintype.card X)) := by linarith
  by_cases hd : Disjoint s y
  · have ha : arg s y = edge (Fintype.card X) := by simp [arg,disjoint_iff_inter_eq_empty.mp hd]
    simp only [mask,ha,missed,if_pos hd,neg_div,div_self he.ne',sub_self]
    exact ⟨le_rfl,by positivity⟩
  have hn : 0 < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hn' : (1:ℝ) ≤ #(s ∩ y) := by
    exact_mod_cast card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr hd))
  have hu : (#(s ∩ y) : ℝ) ≤ Fintype.card X := by exact_mod_cast card_le_univ (s ∩ y)
  have ha : -1 ≤ arg s y ∧ arg s y ≤ 1 := by
    have ht : (0:ℝ) < 2 / Fintype.card X := by positivity
    have hq := mul_le_mul_of_nonneg_left hu ht.le
    rw [div_mul_cancel₀ _ hn.ne'] at hq
    unfold arg edge
    constructor <;> linarith [mul_le_mul_of_nonneg_left hn' ht.le]
  obtain ⟨h₁,h₂⟩ := inside r ha.1 ha.2
  simp only [missed,if_neg hd,mask,zero_sub,neg_div,neg_neg]
  exact ⟨div_nonneg (by linarith) he.le,div_le_div₀ (by linarith) (by linarith)
    (by positivity) (by linarith)⟩

end ConvexReports.Approx
