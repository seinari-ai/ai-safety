module

public import BSG.RecoverMatrix
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-! Bounds and exactness of the local equation correction. -/

@[expose] public section
namespace BSG.Correction
open Matrix Finset

variable {n m p : ℕ}

abbrev Vec (n : ℕ) := Fin n → ℚ

def Whole (q : ℚ) := ∃ z : ℤ, q = z

private theorem Whole.mul {x y : ℚ} (h : Whole x) (g : Whole y) : Whole (x*y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g
  exact ⟨a*b, (Int.cast_mul ..).symm⟩

private theorem Whole.sub {x y : ℚ} (h : Whole x) (g : Whole y) : Whole (x-y) := by
  obtain ⟨a,rfl⟩ := h; obtain ⟨b,rfl⟩ := g
  exact ⟨a-b, (Int.cast_sub ..).symm⟩

private theorem Whole.sum {f : Vec n} (h : ∀ i, Whole (f i)) : Whole (∑ i, f i) := by
  choose z hz using h
  exact ⟨∑ i, z i, by simp [hz]⟩

private theorem Whole.lower {x : ℚ} (h : Whole x) (hne : x ≠ 0) : 1 ≤ |x| := by
  obtain ⟨z,rfl⟩ := h
  exact_mod_cast Int.one_le_abs (show z ≠ 0 by exact_mod_cast hne)

private def Integral (A : QMat n m) := ∀ i j, Whole (A i j)

private theorem Integral.mul {A : QMat n m} {B : QMat m p} (a : Integral A) (b : Integral B) :
    Integral (A*B) := by
  intro i j; rw [Matrix.mul_apply]
  exact Whole.sum fun l => (a i l).mul (b l j)

private theorem Integral.tr {A : QMat n n} (a : Integral A) : Whole A.trace :=
  Whole.sum fun i => a i i

private theorem Integral.mv {A : QMat n m} {b : Vec m} (a : Integral A) (h : ∀ i, Whole (b i)) :
    ∀ i, Whole ((A *ᵥ b) i) := fun i => Whole.sum fun l => (a i l).mul (h l)

private theorem id_whole : Integral (1 : QMat n n) := by
  intro i j; rw [Matrix.one_apply]; split
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private theorem block_whole {M : QMat n n} (h : Integral M) (j : ℕ) : Integral (block M j) := by
  induction j with
  | zero => rw [block]; exact id_whole
  | succ j ih =>
    intro i l
    rw [block, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    have t := h.mul ih
    exact (t.tr.mul (id_whole i l)).sub (Whole.mul ⟨(j : ℤ)+1, by simp⟩ (t i l))

theorem sum_bound {D U : ℚ} (hn : (n : ℚ) ≤ D) (hu : 0 ≤ U) {f : Vec n}
    (h : ∀ i, |f i| ≤ U) : |∑ i, f i| ≤ D * U := by
  refine (abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => h i)).trans ?_)
  simpa using mul_le_mul_of_nonneg_right hn hu

theorem dot_bound {D U V : ℚ} (hn : (n : ℚ) ≤ D) (hu : 0 ≤ U) (hv : 0 ≤ V)
    {f g : Vec n} (h : ∀ i, |f i| ≤ U) (k : ∀ i, |g i| ≤ V) :
    |∑ i, f i * g i| ≤ D * (U * V) := by
  refine sum_bound hn (mul_nonneg hu hv) fun i => ?_
  rw [abs_mul]; exact mul_le_mul (h i) (k i) (abs_nonneg _) hu

private theorem id_bound (i l : Fin n) : |(1 : QMat n n) i l| ≤ 1 := by
  rw [Matrix.one_apply]; split <;> simp

private theorem block_bound {M : QMat n n} {D : ℚ} (hd : 2 ≤ D) (hn : (n : ℚ)+1 ≤ D)
    (hm : ∀ i l, |M i l| ≤ D^5) {j : ℕ} (hj : j ≤ n+1) :
    ∀ i l, |block M j i l| ≤ D^(8*j) := by
  have h0 : 0 ≤ D := by linarith
  have hn' : (n : ℚ) ≤ D := by linarith
  induction j with
  | zero => simp only [block, mul_zero, pow_zero]; exact id_bound
  | succ j ih =>
    have hB := ih (by omega)
    have hT (i l) : |(M * block M j) i l| ≤ D^6 * D^(8*j) := by
      rw [Matrix.mul_apply]
      refine (dot_bound hn' (by positivity) (by positivity) (hm i) (fun r => hB r l)).trans ?_
      exact le_of_eq (by ring)
    have ht : |(M * block M j).trace| ≤ D*(D^6 * D^(8*j)) :=
      sum_bound hn' (by positivity) fun i => hT i i
    have hj' : |(j : ℚ)+1| ≤ D := by
      rw [abs_of_nonneg (by positivity)]
      exact (add_le_add_left (by exact_mod_cast (show j ≤ n by omega) : (j : ℚ) ≤ n) _).trans hn
    intro i l
    rw [block, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    refine (add_le_add (mul_le_mul ht (id_bound i l) (abs_nonneg _) (by positivity))
      (mul_le_mul hj' (hT i l) (abs_nonneg _) h0)).trans ?_
    calc
      _ = 2 * (D*(D^6 * D^(8*j))) := by ring
      _ ≤ D * (D*(D^6 * D^(8*j))) := mul_le_mul_of_nonneg_right hd (by positivity)
      _ = D^(8*(j+1)) := by ring

private theorem gram_zero {A : QMat n m} (h : A * Aᵀ = 0) : A = 0 := by
  ext i l
  have t := congrFun (congrFun h i) i
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at t
  exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_self_nonneg (A i j))).mp t l (Finset.mem_univ l))

private theorem block_kills {A : QMat n m} {j : ℕ}
    (h : (A*Aᵀ)*block (A*Aᵀ) j = 0) : block (A*Aᵀ) j * A = 0 := by
  apply gram_zero
  rw [transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (block _ _) A, block_comm, h, Matrix.zero_mul]

private theorem tr_ne {A : QMat n m} {j : ℕ}
    (h : (A*Aᵀ)*block (A*Aᵀ) (j+1) = 0) (h' : (A*Aᵀ)*block (A*Aᵀ) j ≠ 0) :
    ((A*Aᵀ)*block (A*Aᵀ) j).trace ≠ 0 := by
  intro ht
  have k := block_kills h
  rw [block, ht, zero_smul, zero_sub, Matrix.neg_mul, Matrix.smul_mul, neg_eq_zero,
    smul_eq_zero] at k
  have e := k.resolve_left (by positivity)
  apply h'
  apply gram_zero
  rw [transpose_mul, transpose_mul, transpose_transpose]
  have c := congrArg Matrix.transpose (block_comm (A*Aᵀ) j)
  simp only [transpose_mul, transpose_transpose] at c
  rw [← c, ← Matrix.mul_assoc, ← Matrix.mul_assoc, e, Matrix.zero_mul, Matrix.zero_mul]

def move (A : QMat n m) (e : Vec n) (j : ℕ) : Vec m :=
  let M := A * Aᵀ
  let B := block M j
  ((j+1 : ℚ) / (M * B).trace) • (Aᵀ *ᵥ B *ᵥ e)

/-- Small residuals force the integral obstruction to vanish. The first block
annihilated by the Gram matrix kills `A`, so its product with the residual is
its product with the integer right hand side. -/
theorem solve_near {A : QMat n m} {b e : Vec n} {x : Vec m} {D δ : ℚ}
    (hA : ∀ i l, Whole (A i l)) (hb : ∀ i, Whole (b i)) (herr : e = b - A *ᵥ x)
    (hd : 2 ≤ D) (hn : (n : ℚ)+1 ≤ D) (hm : (m : ℚ) ≤ D)
    (ha : ∀ i l, |A i l| ≤ D^2) (hδ : 0 < δ) (he : ∀ i, |e i| ≤ D*δ)
    (hsmall : D^(8*(n+1)+2)*δ < 1) :
    ∃ j ≤ n, A *ᵥ move A e j = e ∧ ∀ l, |move A e j l| ≤ D^(8*(n+1)+6)*δ := by
  let M := A * Aᵀ
  have h0 : 0 ≤ D := by linarith
  have h1 : 1 ≤ D := by linarith
  have hn' : (n : ℚ) ≤ D := by linarith
  have hi : Integral M := Integral.mul hA (fun i l => hA l i)
  have hM (i l) : |M i l| ≤ D^5 := by
    unfold M; rw [Matrix.mul_apply]
    refine (dot_bound hm (by positivity) (by positivity) (ha i) (ha l)).trans ?_
    exact le_of_eq (by ring)
  have hres (j : ℕ) (hj : j ≤ n+1) (i : Fin n) :
      |(block M j *ᵥ e) i| ≤ D^(8*(n+1)+2)*δ := by
    have hu (l) := (block_bound hd hn hM hj i l).trans
      (pow_le_pow_right₀ h1 (Nat.mul_le_mul_left 8 hj))
    refine (dot_bound hn' (by positivity) (by positivity) hu he).trans ?_
    exact le_of_eq (by ring)
  have hz (j : ℕ) (hj : j ≤ n+1) (h : M * block M j = 0) : block M j *ᵥ e = 0 := by
    have hbe : block M j *ᵥ e = block M j *ᵥ b := by
      rw [herr, Matrix.mulVec_sub, Matrix.mulVec_mulVec, block_kills h, Matrix.zero_mulVec, sub_zero]
    have hw : ∀ i, Whole ((block M j *ᵥ e) i) := by
      rw [hbe]; exact (block_whole hi j).mv hb
    funext i
    exact by_contra fun hne => (not_le.mpr ((hres j hj i).trans_lt hsmall)) ((hw i).lower hne)
  have hex : ∃ j, M * block M j = 0 := ⟨n+1, by rw [block_end, mul_zero]⟩
  have hfirst := Nat.find_spec hex
  have hle := Nat.find_min' hex (m := n+1) (by rw [block_end, mul_zero])
  have hmin := @Nat.find_min _ _ hex
  cases hj : Nat.find hex with
  | zero =>
    rw [hj] at hfirst
    have hzero := hz 0 (by omega) hfirst
    rw [block, Matrix.one_mulVec] at hzero
    refine ⟨0, Nat.zero_le _, ?_, ?_⟩
    · simp [move, hzero]
    · intro l; simp [move, hzero]; positivity
  | succ j =>
    rw [hj] at hfirst hle hmin
    have hprev : M * block M j ≠ 0 := hmin (Nat.lt_succ_self j)
    have ht := tr_ne hfirst hprev
    have ht' : 1 ≤ |(M * block M j).trace| := (hi.mul (block_whole hi j)).tr.lower ht
    refine ⟨j, by omega, ?_, ?_⟩
    · have h := hz (j+1) hle hfirst
      rw [block, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, sub_eq_zero] at h
      unfold move; dsimp only
      rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec _ A, Matrix.mulVec_mulVec]
      change ((j+1 : ℚ) / (M * block M j).trace) • ((M * block M j) *ᵥ e) = e
      rw [div_eq_inv_mul, ← smul_smul, ← h, inv_smul_smul₀ ht]
    · intro l
      have hj' : (j : ℚ)+1 ≤ D := (add_le_add_left
        (by exact_mod_cast (show j ≤ n by omega) : (j : ℚ) ≤ n) _).trans hn
      have hq : |(j+1 : ℚ) / (M * block M j).trace| ≤ D := by
        rw [abs_div, abs_of_nonneg (by positivity : 0 ≤ (j+1 : ℚ))]
        exact (div_le_self (by positivity) ht').trans hj'
      have hdot := dot_bound hn' (by positivity) (by positivity) (fun i => ha i l) (hres j (by omega))
      unfold move; dsimp only [Pi.smul_apply, smul_eq_mul]
      rw [abs_mul]
      refine (mul_le_mul hq hdot (abs_nonneg _) h0).trans ?_
      exact le_of_eq (by ring)

end BSG.Correction
