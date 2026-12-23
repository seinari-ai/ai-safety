import Pure.TransportRetained

/-! Finite refinement of two binomial clocks, including unequal meshes.
Any unit-Lipschitz payoff sees at most the mean gap plus the two sums of
squared slot probabilities. No limit or infinite sampling space is used. -/
namespace TransportGame.Pool.Crossing
open Finset Real
open scoped Classical
noncomputable section
variable {n m : ℕ} {p q : ℝ} {f : ℕ → ℝ}

def Lip (f : ℕ → ℝ) := ∀ i, |f (i+1)-f i| ≤ 1

def action (p : ℝ) (f : ℕ → ℝ) (i : ℕ) := f i+p*(f (i+1)-f i)

def run (p : ℝ) : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0, f => f
  | n+1, f => action p (run p n f)

theorem eval_run (p : ℝ) (n : ℕ) (f : ℕ → ℝ) (i : ℕ) :
    avg (iid (bit p) n) (fun u => f (i+cnt u)) = run p n f i := by
  induction n generalizing i with
  | zero => simp [avg,iid,joint,cnt,run]
  | succ n ih =>
    rw [iid_cons,avg,Fintype.sum_bool]; simp only [count_cons,if_true,Bool.false_eq_true,if_false,zero_add,← Nat.add_assoc]
    rw [ih,ih,run,action]; simp only [bit,if_true,Bool.false_eq_true,if_false]; ring

theorem run_add (p : ℝ) (m n : ℕ) (f : ℕ → ℝ) : run p (m+n) f = run p m (run p n f) := by
  induction m with
  | zero => simp [run]
  | succ m ih => rw [Nat.succ_add,run,ih,run]

theorem contract {a b r s : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (b₀ : |a| ≤ r) (b₁ : |b| ≤ r)
    (eq : s = a+p*(b-a)) : |s| ≤ r := by
  rw [eq,show a+p*(b-a)=(1-p)*a+p*b by ring]
  refine (abs_add_le _ _).trans ?_; rw [abs_mul,abs_mul,abs_of_nonneg hp.1,abs_of_nonneg (sub_nonneg.mpr hp.2)]
  linarith only [mul_le_mul_of_nonneg_left b₀ (sub_nonneg.mpr hp.2),mul_le_mul_of_nonneg_left b₁ hp.1]

theorem run_lip (hp : p ∈ Set.Icc (0:ℝ) 1) (l : Lip f) (n : ℕ) : Lip (run p n f) := by
  induction n with
  | zero => exact l
  | succ n ih => intro i; rw [run]; exact contract hp (ih i) (ih (i+1)) (by unfold action; ring)

theorem homogeneous (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (l : Lip f) (n i : ℕ) :
    |run p n f i-run q n f i| ≤ n*|p-q| := by
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    rw [run,run,Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ (action p (run q n f) i) _).trans (add_le_add (contract hp (ih i) (ih (i+1)) (by unfold action; ring)) ?_)
    unfold action; rw [add_sub_add_left_eq_sub,← sub_mul,abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (run_lip hq l n i)

theorem first_order (hp : p ∈ Set.Icc (0:ℝ) 1) (l : Lip f) (n i : ℕ) :
    |run p n f i-action (n*p) f i| ≤ ((n:ℝ)*p)^2 := by
  have move (k a : ℕ) : |run p k f a-f a| ≤ k*p := by
    have e (m : ℕ) : run 0 m f = f := by induction m <;> simp_all [run,funext_iff,action]
    simpa only [e,sub_zero,abs_of_nonneg hp.1] using homogeneous hp (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩) l k a
  induction n with
  | zero => simp [run,action]
  | succ n ih =>
    let e := run p n f i-action (n*p) f i
    let d := (run p n f (i+1)-f (i+1))-(run p n f i-f i)
    have b : |d| ≤ n*p+n*p := by unfold d; exact (abs_sub _ _).trans (add_le_add (move n _) (move n _))
    rw [run,Nat.cast_succ,show action p (run p n f) i-action (((n:ℝ)+1)*p) f i = e+p*d by unfold e d action; ring]
    refine (abs_add_le _ _).trans ?_; rw [abs_mul,abs_of_nonneg hp.1]; unfold e
    linarith only [ih,mul_le_mul_of_nonneg_left b hp.1,sq_nonneg p]

theorem refine_count (hp : p ∈ Set.Icc (0:ℝ) 1) (l : Lip f) (n : ℕ) (hm : 0 < m) (i : ℕ) :
    |run p n f i-run (p/m) (n*m) f i| ≤ n*p^2 := by
  have mp : 0 < (m:ℝ) := by positivity
  have hv : p/m ∈ Set.Icc (0:ℝ) 1 := ⟨div_nonneg hp.1 mp.le,div_le_one mp |>.mpr (hp.2.trans (by exact_mod_cast hm : (1:ℝ) ≤ m))⟩
  induction n generalizing i with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_mul,Nat.add_comm (n*m) m,run_add (p/m) m,run,Nat.cast_succ,add_mul,one_mul]
    refine (abs_sub_le _ (action p (run (p/m) (n*m) f) i) _).trans (add_le_add (contract hp (ih i) (ih (i+1)) (by unfold action; ring)) ?_)
    have a := first_order hv (run_lip hv l (n*m)) m i; rw [mul_div_cancel₀ _ mp.ne',abs_sub_comm] at a; exact a

theorem compare_count (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1) (l : Lip f) (n m : ℕ) :
    |run p n f 0-run q m f 0| ≤ |n*p-m*q|+n*p^2+m*q^2 := by
  have zero (k : ℕ) : run 0 k f = f := by
    induction k with
    | zero => rfl
    | succ k ih => rw [run,ih]; ext; simp [action]
  have hv : (0:ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl,zero_le_one⟩
  rcases n.eq_zero_or_pos with e|hn
  · subst n; have a := homogeneous hv hq l m 0; rw [zero] at a
    simp only [run,Nat.cast_zero,zero_mul,zero_sub,abs_neg,add_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m)] at *
    exact a.trans (le_add_of_nonneg_right (by positivity))
  rcases m.eq_zero_or_pos with e|hm
  · subst m; have a := homogeneous hp hv l n 0; rw [zero] at a
    simp only [run,Nat.cast_zero,zero_mul,sub_zero,add_zero,abs_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at *
    exact a.trans (le_add_of_nonneg_right (by positivity))
  have rate {r : ℝ} {k : ℕ} (hr : r ∈ Set.Icc (0:ℝ) 1) (hk : 0 < k) : r/k ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hr.1 (by positivity),(div_le_one (by positivity : 0 < (k:ℝ))).mpr (hr.2.trans (by exact_mod_cast (show 1 ≤ k from hk)))⟩
  have a := homogeneous (rate hp hm) (rate hq hn) l (n*m) 0
  rw [Nat.cast_mul,← abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)*m),← abs_mul,show (n:ℝ)*m*(p/m-q/n) = n*p-m*q by field_simp] at a
  have b := refine_count hp l n hm 0
  have c := refine_count hq l m hn 0
  rw [Nat.mul_comm m n,abs_sub_comm] at c
  exact (abs_sub_le _ _ _).trans (add_le_add ((abs_sub_le _ _ _).trans ((add_le_add b a).trans_eq (add_comm _ _))) c)

theorem compare_ref {y : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) (n : ℕ)
    (f : ℕ → ℝ) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) :
    avg (iid (bit (p*y)) n) (fun x => f (cnt x)) ≤
      avg (iid (bit p) ⌊(n:ℝ)*y⌋₊) (fun x => f (cnt x)) + (4*n*p^2*y+p) := by
  have l : Lip f := fun i => abs_le.mpr (by constructor <;> linarith [(hf i).1,(hf i).2,(hf (i+1)).1,(hf (i+1)).2])
  have xy : p*y ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hp.1 hy.1,mul_le_one₀ hp.2 hy.1 hy.2⟩
  have a := (abs_le.mp (compare_count xy hp l n ⌊(n:ℝ)*y⌋₊)).2
  have e (r : ℝ) (m : ℕ) : avg (iid (bit r) m) (fun x => f (cnt x)) = run r m f 0 := by simpa using eval_run r m f 0
  rw [e,e]; have h := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hy.1)
  have b := mul_le_mul_of_nonneg_right h hp.1
  rw [abs_of_nonneg (by linarith only [b] : 0 ≤ n*(p*y)-⌊(n:ℝ)*y⌋₊*p)] at a
  have k : y^2 ≤ y := by nlinarith [hy.1,hy.2]
  linarith only [a,mul_le_mul_of_nonneg_right h (sq_nonneg p),mul_le_mul_of_nonneg_left k (show 0 ≤ (n:ℝ)*p^2 by positivity),
    mul_nonneg (show 0 ≤ (n:ℝ)*p^2 by positivity) hy.1,mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one ((n:ℝ)*y)).le hp.1]

#print axioms compare_count
#print axioms compare_ref
end
end TransportGame.Pool.Crossing
