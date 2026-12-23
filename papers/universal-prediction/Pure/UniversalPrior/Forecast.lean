import Pure.UniversalPrior.Core
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-! Transfer a rise over a block to simultaneous errors in both forecasts for
an actual bit. The crossing argument uses a linear barrier, so a large capital
later in the block cannot dilute the relative error. -/
namespace UniversalPrior

theorem pref_succ (α : ℕ → Bool) (n : ℕ) : pref α (n+1) = pref α n ++ [α n] := by
  unfold pref
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

variable {r : Word → ℝ}

/-- Each bit can at most double capital. -/
theorem bound_between (hr : Super r) (α : ℕ → Bool) (k : ℕ) (hk : 0 < k)
    (h : ∀ n, r (pref α (n*k)) ≤ 3) : ∃ C, ∀ n, r (pref α n) ≤ C := by
  have hbit (n : ℕ) : r (pref α (n+1)) ≤ 2 * r (pref α n) := by
    rw [pref_succ]
    apply le_trans _ (hr.step _)
    cases α n
    · exact le_add_of_nonneg_right (hr.nonneg _)
    · exact le_add_of_nonneg_left (hr.nonneg _)
  have hblock (q i : ℕ) : r (pref α (q*k+i)) ≤ 2^i * 3 := by
    induction i with
    | zero => simpa using h q
    | succ i ih =>
      refine (hbit (q*k+i)).trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left ih (by norm_num)
  refine ⟨2^(k-1) * 3, fun n => ?_⟩
  have h' := hblock (n/k) (n%k)
  rw [Nat.div_add_mod'] at h'
  exact h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    (Nat.le_pred_of_lt (Nat.mod_lt n hk))) (by norm_num))

/-- For `r(x) = 2^|x| M(x)`, these are `M(xb)/M(x)` and
`M(xb)/(M(x0)+M(x1))` at `x = pref α n`, `b = α n`. -/
def ErrorAt (r : Word → ℝ) (α : ℕ → Bool) (ε : ℝ) (n : ℕ) : Prop :=
  1/2 + ε < r (pref α (n+1)) / (2 * r (pref α n)) ∧
  1/2 + ε < r (pref α (n+1)) / (r (pref α n ++ [false]) + r (pref α n ++ [true]))

def Errors (r : Word → ℝ) (α : ℕ → Bool) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ N, ∃ n ≥ N, ErrorAt r α ε n

/-- The first step above the affine barrier starts below its final height. -/
private theorem crossing (f : ℕ → ℝ) (s k : ℕ) {a d : ℝ} (hd : 0 ≤ d)
    (h0 : f s ≤ a) (hk : a + k*d < f (s+k)) :
    ∃ n, s ≤ n ∧ n < s+k ∧ f n ≤ a + k*d ∧ f n + d < f (n+1) := by
  by_contra h
  have barrier (i : ℕ) (hi : i ≤ k) : f (s+i) ≤ a + i*d := by
    induction i with
    | zero => simpa using h0
    | succ i ih =>
      have hprev := ih (by omega)
      have hcap := hprev.trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_succ_le hi)) hd))
      have hstep : f (s+i+1) ≤ f (s+i) + d :=
        le_of_not_gt fun hg => h ⟨s+i, by omega, by omega, hcap, hg⟩
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc a]
      exact hstep.trans (add_le_add hprev le_rfl)
  exact hk.not_ge (barrier k le_rfl)

/-- Each qualifying block contains its own witness, with the explicit error
`3/(16k(m+1))` from the overshoot argument. -/
theorem block_error (hr : Super r) (hp : ∀ x, 0 < r x) (α : ℕ → Bool)
    {s k : ℕ} (hk : 0 < k) {m : ℝ} (hm : 0 < m)
    (lo : r (pref α s) ≤ 2 + 5/(4*m)) (hi : 2 + 2/m < r (pref α (s+k))) :
    ∃ n, s ≤ n ∧ n < s+k ∧ ErrorAt r α (3/(16*k*(m+1))) n := by
  have heq : 2 + 5/(4*m) + k*(3/(4*k*m)) = 2 + 2/m := by field_simp; ring
  rw [← heq] at hi
  obtain ⟨n, hn, hlt, hcap, hstep⟩ := crossing (fun j => r (pref α j)) s k
    (d := 3/(4*k*m)) (by positivity) lo hi
  rw [heq] at hcap
  have hraw : 1/2 + 3/(16*k*(m+1)) < r (pref α (n+1)) / (2*r (pref α n)) := by
    apply (lt_div_iff₀ (mul_pos (by norm_num) (hp _))).mpr
    refine lt_of_le_of_lt ?_ hstep
    calc
      _ = r (pref α n) + 3/(16*k*(m+1)) * (2*r (pref α n)) := by ring
      _ ≤ r (pref α n) + 3/(16*k*(m+1)) * (2*(2 + 2/m)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hcap (by norm_num)) (by positivity))
      _ = _ := by field_simp; ring
  exact ⟨n, hn, hlt, hraw, hraw.trans_le (div_le_div_of_nonneg_left
    (hr.nonneg _) (add_pos (hp _) (hp _)) (hr.step _))⟩

private theorem digit_error (hr : Super r) (hp : ∀ x, 0 < r x) (α : ℕ → Bool)
    {i k : ℕ} (hk : 0 < k) (lo : r (pref α (i*k)) ≤ 2 + 1/(2:ℝ)^k)
    (hi : 2 + 2/(2:ℝ)^k < r (pref α ((i+1)*k))) :
    ∃ n, i*k ≤ n ∧ n < (i+1)*k ∧ ErrorAt r α (3/(16*k*((2:ℝ)^k+1))) n := by
  rw [Nat.succ_mul] at hi ⊢
  apply block_error hr hp α hk (by positivity) _ hi
  refine lo.trans (add_le_add le_rfl ?_)
  field_simp
  norm_num

theorem errors (hr : Super r) (hp : ∀ x, 0 < r x) (α : ℕ → Bool) (k : ℕ) (hk : 0 < k)
    (h : ∀ N, ∃ n ≥ N, r (pref α (n*k)) ≤ 2 + 1/(2:ℝ)^k ∧
      2 + 2/(2:ℝ)^k < r (pref α ((n+1)*k))) : Errors r α := by
  refine ⟨3/(16*k*((2:ℝ)^k+1)), by positivity, fun N => ?_⟩
  obtain ⟨i, hi, lo, high⟩ := h N
  obtain ⟨n, hn, _, he⟩ := digit_error hr hp α hk lo high
  exact ⟨n, hi.trans ((Nat.le_mul_of_pos_right i hk).trans hn), he⟩

open scoped Classical in
/-- Positive lower density, expressed by a uniform affine count bound. -/
def DenseErrors (r : Word → ℝ) (α : ℕ → Bool) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ B K : ℕ, ∀ n,
    n ≤ B * (((Finset.range n).filter (ErrorAt r α ε)).card + K)

/-- One hit in each qualifying block suffices. The incomplete final block
costs one more unit of slack, independent of the prefix length. -/
private theorem transfer_density {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {L : ℕ} (hL : 0 < L) (hd : ∃ B K : ℕ, ∀ n, n ≤ B * (((Finset.range n).filter P).card + K))
    (h : ∀ i, P i → ∃ j, i*L ≤ j ∧ j < (i+1)*L ∧ Q j) :
    ∃ B K : ℕ, ∀ n, n ≤ B * (((Finset.range n).filter Q).card + K) := by
  obtain ⟨B, K, hd⟩ := hd
  have hB : 0 < B := Nat.pos_of_ne_zero fun he => by simpa [he] using hd 1
  have counts (n : ℕ) : ((Finset.range n).filter P).card ≤
      ((Finset.range (n*L)).filter Q).card := by
    induction n with
    | zero => simp
    | succ n ih =>
      have sub := Finset.filter_subset_filter Q
        (Finset.range_mono (Nat.mul_le_mul_right L (Nat.le_succ n)))
      rw [Finset.range_add_one, Finset.filter_insert]
      split
      · rename_i hn
        obtain ⟨j, hj, hj', hQ⟩ := h n hn
        have hsub := Finset.insert_subset (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj', hQ⟩) sub
        have hc := Finset.card_le_card hsub
        rw [Finset.card_insert_of_notMem (by simp [hj.not_gt])] at hc
        rw [Finset.card_insert_of_notMem (by simp)]
        exact (Nat.succ_le_succ ih).trans hc
      · exact ih.trans (Finset.card_le_card sub)
  refine ⟨L * B, K + 1, fun n => ?_⟩
  have hc := (counts (n/L)).trans (Finset.card_le_card (Finset.filter_subset_filter Q
    (Finset.range_mono (Nat.div_mul_le_self n L))))
  refine (Nat.lt_mul_div_succ n hL).le.trans ?_
  rw [mul_assoc, ← add_assoc, Nat.mul_add B _ 1, Nat.mul_one]
  exact Nat.mul_le_mul_left L (Nat.add_le_add ((hd _).trans
    (Nat.mul_le_mul_left B (Nat.add_le_add_right hc K))) hB)

/-- Pairs of digits are tested on the disjoint `2*k` grid. Each qualifying
pair witnesses an error in its first digit, hence at a distinct bit. -/
theorem errorsDensity (hr : Super r) (hp : ∀ x, 0 < r x) (α : ℕ → Bool) (k : ℕ) (hk : 0 < k)
    (P : ℕ → Prop) [DecidablePred P]
    (hd : ∃ B K : ℕ, ∀ n, n ≤ B * (((Finset.range n).filter P).card + K))
    (h : ∀ i, P i → r (pref α (2*i*k)) ≤ 2 + 1/(2:ℝ)^k ∧
      2 + 2/(2:ℝ)^k < r (pref α ((2*i+1)*k))) : DenseErrors r α := by
  classical
  refine ⟨3/(16*k*((2:ℝ)^k+1)), by positivity, transfer_density (L := 2*k) (by positivity) hd ?_⟩
  intro i hi
  obtain ⟨lo, high⟩ := h i hi
  obtain ⟨n, hn, hlt, he⟩ := digit_error hr hp α hk lo high
  refine ⟨n, by rwa [← mul_assoc, mul_comm i], hlt.trans_le ?_, he⟩
  rw [← mul_assoc, mul_comm (i+1) 2]
  exact Nat.mul_le_mul_right k (by omega)

end UniversalPrior
