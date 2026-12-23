module

public import BSG.RecoverAlg
public import BSG.RecoverBounds
public import BSG.RatBounds

/-! Connect the list implementation to the rational matrix proof. Each selected
row is multiplied by a common denominator; inactive rows are zero. -/

@[expose] public section
namespace BSG.Correction
open Matrix Groundwork

variable {n m : ℕ}

def mat (n m : ℕ) (A : Mat) : QMat n m := Matrix.of fun i j => (atZ A i j : ℚ)

def vec (n : ℕ) (x : List ℚ) : Vec n := fun i => val x i

private theorem sum_map {R : Type} [AddCommMonoid R] (n : ℕ) (f : ℕ → R) :
    ((List.range n).map f).sum = ∑ i : Fin n, f i := by
  rw [← List.sum_toFinset f List.nodup_range, List.toFinset_range, Finset.sum_range]

private theorem tab_get (f : ℕ → ℕ → ℤ) (i : Fin n) (j : Fin m) :
    atZ (tab n m f) i j = f i j := by
  simp [atZ, tab]

private theorem mat_mul (n : ℕ) (A B : Mat) :
    mat n n (mul n A B) = mat n n A * mat n n B := by
  ext i j
  simp only [mat, Matrix.of_apply, mul, tab_get, sum_map, Matrix.mul_apply,
    Int.cast_sum, Int.cast_mul]

private theorem mat_tr (n : ℕ) (A : Mat) : (tr n A : ℚ) = (mat n n A).trace := by
  simp only [tr, sum_map, Int.cast_sum, Matrix.trace, Matrix.diag_apply, mat, Matrix.of_apply]

private theorem mat_gram (n m : ℕ) (A : Mat) :
    mat n n (gram n m A) = mat n m A * (mat n m A)ᵀ := by
  ext i j
  simp only [mat, Matrix.of_apply, gram, tab_get, sum_map, Matrix.mul_apply,
    Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]

private theorem mat_adj (n : ℕ) (C : Mat) (j : ℕ) :
    mat n n (adj n C j) = block (mat n n C) j := by
  induction j with
  | zero =>
    ext i l
    simp [adj, block, mat, tab_get, Matrix.one_apply, Fin.val_inj]
  | succ j ih =>
    rw [adj, block, ← ih, ← mat_mul, ← mat_tr]
    ext i l
    simp [step, mat, tab_get, Matrix.one_apply, Fin.val_inj, apply_ite]

variable {rs : List Row} {x y : List ℚ} {δ : ℚ} {r : Row}

def system (rs : List Row) (x : List ℚ) (δ : ℚ) : QMat rs.length x.length :=
  mat rs.length x.length (coeffs rs x δ)

def residual (rs : List Row) (x : List ℚ) (δ : ℚ) : Vec rs.length := fun i => err rs x δ i

def rhs (rs : List Row) (x : List ℚ) (δ : ℚ) : Vec rs.length := fun i =>
  factor x δ (row rs i) * (row rs i).2

theorem candidate_length (rs : List Row) (x : List ℚ) (δ : ℚ) (j : ℕ) :
    (candidate rs x δ j).length = x.length := by simp [candidate]

theorem candidate_vec (rs : List Row) (x : List ℚ) (δ : ℚ) (j : ℕ) :
    vec x.length (candidate rs x δ j) = vec x.length x +
      move (system rs x δ) (residual rs x δ) j := by
  unfold move system
  dsimp only
  rw [← mat_gram, ← mat_adj, ← mat_mul, ← mat_tr]
  funext l
  simp [vec, candidate, val, -Matrix.mulVec_mulVec, sum_map, Matrix.mulVec,
    dotProduct, mat, residual]

theorem eval_sum (hr : r.1.length = m) (hy : y.length = m) :
    rowEval r y = ∑ i : Fin m, val r.1 i * vec m y i := by
  unfold rowEval
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [hr, hy]
  · intro i hi hi'
    rw [List.getElem_zipWith, List.getElem_ofFn]
    have h : i < m := by simpa using hi'
    simp [vec, val, List.getElem?_eq_getElem (show i < r.1.length by omega),
      List.getElem?_eq_getElem (show i < y.length by omega)]

theorem row_mem (rs : List Row) (i : Fin rs.length) : row rs i ∈ rs := by
  simp [row]

theorem val_mem {a : List ℚ} (h : a.length = m) (i : Fin m) : val a i ∈ a := by
  simp [val, List.getElem?_eq_getElem (show i.val < a.length by omega)]

theorem scale_pos (r : Row) : 0 < scale r := by
  apply List.prod_pos
  intro d hd
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp hd
  exact q.den_pos

private theorem prod_le (a : List ℚ) : (a.map Rat.den).prod ≤ 2^len a := by
  induction a with
  | nil => simp; exact Nat.one_le_pow _ _ (by decide)
  | cons q a ih =>
    rw [List.map_cons, List.prod_cons, len_cons, pow_add, pow_add]
    exact (Nat.mul_le_mul (den_lt_two_pow_len q).le ih).trans
      (Nat.le_mul_of_pos_right _ (by decide))

theorem scale_bound (r : Row) : scale r ≤ 2^len r := by
  obtain ⟨a,b⟩ := r
  simpa [scale, len_cons, len_pair, add_comm (len b)] using prod_le (b :: a)

private theorem factor_whole (x : List ℚ) (δ : ℚ) {q : ℚ} (hq : q ∈ r.2 :: r.1) :
    Whole (factor x δ r * q) := by
  have hd : q.den ∣ factor x δ r := by
    unfold factor; split
    · exact List.dvd_prod (List.mem_map.mpr ⟨q,hq,rfl⟩)
    · exact dvd_zero _
  obtain ⟨c,hc⟩ := hd
  refine ⟨c * q.num, ?_⟩
  rw [hc, Nat.mul_comm, Nat.cast_mul, mul_assoc, Rat.den_mul_eq_num, Int.cast_mul, Int.cast_natCast]

theorem system_whole (rs : List Row) (x : List ℚ) (δ : ℚ) (i : Fin rs.length) (l : Fin x.length) :
    Whole (system rs x δ i l) := ⟨_,rfl⟩

theorem rhs_whole (rs : List Row) (x : List ℚ) (δ : ℚ) (i : Fin rs.length) :
    Whole (rhs rs x δ i) := factor_whole x δ (List.mem_cons_self ..)

theorem system_apply (hr : ∀ r ∈ rs, r.1.length = x.length) (δ : ℚ)
    (i : Fin rs.length) (l : Fin x.length) :
    system rs x δ i l = factor x δ (row rs i) * val (row rs i).1 l := by
  simp only [system, mat, coeffs, Matrix.of_apply, tab_get]
  obtain ⟨z,hz⟩ := factor_whole x δ (r := row rs i)
    (List.mem_cons_of_mem _ (val_mem (hr _ (row_mem rs i)) l))
  rw [hz, Rat.num_intCast]

theorem system_eval (hr : ∀ r ∈ rs, r.1.length = x.length) (δ : ℚ)
    (hy : y.length = x.length) (i : Fin rs.length) :
    (system rs x δ *ᵥ vec x.length y) i = factor x δ (row rs i) * rowEval (row rs i) y := by
  rw [eval_sum (hr _ (row_mem rs i)) hy, Finset.mul_sum]
  simp only [Matrix.mulVec, dotProduct, system_apply hr, mul_assoc]

theorem residual_eq (hr : ∀ r ∈ rs, r.1.length = x.length) (δ : ℚ) :
    residual rs x δ = rhs rs x δ - system rs x δ *ᵥ vec x.length x := by
  funext i
  rw [Pi.sub_apply, system_eval hr δ rfl]
  simp [residual, err, rhs, mul_sub]

end BSG.Correction
