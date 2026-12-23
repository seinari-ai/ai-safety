import Pure.TransportFullTail
import Pure.TransportThin
import Pure.TransportCompensated

/-! The deletion term is the *left* discrete derivative. Specialize the
marked reserve estimate to arbitrary fixed supplier tapes and thresholds. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Threshold
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] {M H n : ℕ} {y : D → ℝ}

theorem deletion_thinned (k : ℕ) (x : Word n) (F : ℝ → ℝ) (G : ℕ → ℝ)
    (eq : ∀ z : Word n, thin z F = G (k+cnt z)) :
    deletion x F = (cnt x:ℝ)*G (k+cnt x-1) := by
  let A := univ.filter fun i => x i = true
  have e (i : Fin n) (hi : i ∈ A) : cnt (Function.update x i false) + 1 = cnt x := by
    have h : (univ.filter fun j => Function.update x i false j = true) = A.erase i := by
      ext j; by_cases t : j = i <;> simp [A,t]
    unfold cnt; rw [h,card_erase_add_one hi]
  unfold deletion; rw [← sum_filter]
  calc
    _ = ∑ _i ∈ A, G (k+cnt x-1) := by
      apply sum_congr rfl; intro i hi; rw [eq,show k+cnt (Function.update x i false) = k+cnt x-1 by have := e i hi; omega]
    _ = _ := by rw [sum_const,nsmul_eq_mul]; rfl

theorem deletion_resp (b k : ℕ) (x : Word n) :
    deletion x (response b k) = (cnt x:ℝ)*grad b (k+cnt x-1) :=
  deletion_thinned k x _ _ (thin_resp b k)

theorem prior_mono (x : Word n) : Monotone (prior x) := by
  induction n with
  | zero => intro i j h; simp [prior]
  | succ n ih =>
    intro i j h; cases i with
    | zero => simp [prior]
    | succ i => cases j with
      | zero => omega
      | succ j => simpa only [prior,add_le_add_iff_left] using ih (Fin.tail x) (Nat.le_of_succ_le_succ h)

variable (V : D → G → ℝ) (tapes : D → Word n) (b : D → ℕ) (m : ℕ → Full D M H → G → ℝ)

def v (j : ℕ) (x : Full D M H) (a : D) := prior (tapes a) ⌊atTime V (m j x) a⌋₊

def u (j : ℕ) (x : Full D M H) (a : D) := cnt (stock x (j+1) a)

def d (y : D → ℝ) (V : D → G → ℝ) (tapes : D → Word n) (b : D → ℕ) (m : ℕ → Full D M H → G → ℝ)
    (j : ℕ) (x : Full D M H) :=
  (∑ a, (((j:ℝ)+1)/M*y a*grad (b a) (v V tapes m j x a+u j x a) -
    (u j x a:ℝ)*grad (b a) (v V tapes m j x a+u j x a-1))) / ((j:ℝ)+1)

theorem d_eq_tick (y : D → ℝ) (V : D → G → ℝ) (tapes : D → Word n) (b : D → ℕ)
    (m : ℕ → Full D M H → G → ℝ) (j : ℕ) (x : Full D M H) {Q : D → ℝ} (hq : Q ∈ stdSimplex ℝ D) :
    d y V tapes b m j x = Compensated.tick M ((j:ℝ)+1) Q y (u j x)
      (Compensated.residual (fun a => grad (b a)) (fun a => v V tapes m j x a+u j x a)) := by
  rw [Compensated.charge _ _ _ hq _ _ _ (by positivity)]; rfl

theorem tape_tail (hm : 1 ≤ (M:ℝ)) (hh : 0 < H) (hy : y ∈ stdSimplex ℝ D)
    (V : D → G → ℝ) (tapes : D → Word n) (b : D → ℕ) (m : ℕ → Full D M H → G → ℝ) {z : ℝ} (hz : 1 ≤ z) :
    avg (joint (markedLaw M H y)) (Slots.mark (fun x => ¬admissible x ∨
      budget G M H z ≤ ∑ j ∈ range H, d y V tapes b m j x)) ≤ (H:ℝ)/(4*(M:ℝ)^3)+2*exp (-z) := by
  let F := fun a (t : ℝ) => response (b a) (prior (tapes a) ⌊t⌋₊)
  have mono (a : D) (h : ℝ) : Monotone (fun z => F a z h) :=
    fun _ _ le => resp_mono _ _ (prior_mono _ (Nat.floor_mono le))
  have eq (x : Full D M H) : sumScore (pathScore y V F m) x = ∑ j ∈ range H, d y V tapes b m j x := by
    unfold sumScore; apply sum_congr rfl; intro j hj
    simp only [pathScore,numerator,thin_rate hm hh y (show j+1 ≤ H by exact mem_range.mp hj),Nat.cast_succ,
      F,thin_resp,deletion_resp,d,v,u]
  have a := full_tail hm hh hy V F m mono (fun _ _ _ => resp_abs ..) hz
  simp_rw [eq] at a; exact a

#print axioms deletion_resp
#print axioms d_eq_tick
#print axioms tape_tail
end
end TransportGame.Pool.Reserve
