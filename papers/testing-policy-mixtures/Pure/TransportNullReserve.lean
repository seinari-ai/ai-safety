import Pure.TransportNullNoise
import Pure.TransportReserveTail

/-! The initial reserve is the bitwise union of two independent colored
arrays. Its marks integrate away; the OR rate accounts for doubles. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Compensated
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {M H n : ℕ} {p t T z : ℝ} {y : D → ℝ}

def either (r : ℝ) := 2*r-r^2

theorem stock_law (hh : 0 < H) (M : ℕ) (y : D → ℝ) (f : Grid D (M*H) → ℝ) :
    avg (joint (markedLaw M H y)) (fun u => f (stock u H)) =
    avg (joint (fun i => iid (bit (either (y i/(2*(M:ℝ)^2)))) (M*H))) f := by
  let p := rates M H y
  have e (u : Full D M H) : stock u H = join (bits u true) (bits u false) := by
    funext i j; simp [stock,join,current,alive,bits]
  simp_rw [e]; unfold markedLaw; rw [split_marks hh p (fun _ w h => f (join w h)),
    avg_const (show schedules D (M*H) H ∈ stdSimplex ℝ _ from joint_mem fun _ => joint_mem fun _ => uniform_mem hh)]
  let w := fun i => Slots.mass (p i)
  let u := fun (_ : D) (x : Word (M*H) × Word (M*H)) (j : Fin (M*H)) => x.1 j || x.2 j
  refine (pair_joint w w (fun x => f (fun i => u i (x i)))).trans ?_
  refine joint_map (fun i => pair (w i) (w i)) _ u (fun i g => ?_) f
  let a := fun j => bit (p i j)
  let m := fun (_ : Fin (M*H)) (x : Bool × Bool) => x.1 || x.2
  rw [pair_avg]; refine (pair_joint a a (fun x => g (fun j => m j (x j)))).trans ?_
  refine joint_map (fun j => pair (a j) (a j)) _ m (fun j l => ?_) g
  rw [pair_avg]; simp [a,p,rates,avg,bit,m,either]; ring

theorem either_bound (hp : p ∈ Set.Icc (0:ℝ) 1) :
    either (p/2) ∈ Set.Icc (0:ℝ) 1 ∧ either (p/2) ≤ p := by
  unfold either; constructor
  · constructor <;> nlinarith [hp.1,hp.2]
  · nlinarith

theorem null_bias {q : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (g : ℕ → ℝ) (hg : ∀ i, |g i| ≤ 1) (n : ℕ) :
    run (either (p*q/2)) n (primitive g) 0 - run p ⌊n*q⌋₊ (primitive g) 0 ≤ p+3*n*p^2*q := by
  have a : p*q ∈ Set.Icc (0:ℝ) 1 := ⟨mul_nonneg hp.1 hq.1,mul_le_one₀ hp.2 hq.1 hq.2⟩
  have b := either_bound a
  have h := (abs_le.mp (compare_count b.1 hp (primitive_lip hg) n ⌊n*q⌋₊)).2
  have q2 : q^2 ≤ q := by nlinarith [hq.1,hq.2]
  have d := mul_le_mul_of_nonneg_left q2 (show 0 ≤ (n:ℝ)*p^2 by positivity)
  have r := Nat.floor_le (mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) hq.1)
  have s := Nat.lt_floor_add_one ((n:ℝ)*q)
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ b.1.1 b.2 2) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  have l : |(n:ℝ)*either (p*q/2)-⌊n*q⌋₊*p| ≤ p+n*p^2*q/4 := by
    rw [abs_le]; unfold either; constructor <;> linarith only [mul_le_mul_of_nonneg_right r hp.1,mul_le_mul_of_nonneg_right s.le hp.1,d,
      mul_nonneg (show 0 ≤ (n:ℝ)*p^2 by positivity) hq.1,hp.1,sq_nonneg (p*q),mul_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n) (sq_nonneg (p*q))]
  linarith only [h,l,d,k,mul_le_mul_of_nonneg_right r (sq_nonneg p),mul_nonneg (show 0 ≤ (n:ℝ)*p^2 by positivity) hq.1]

theorem cost_tail {U : Type} [Fintype U] {w : D → U → ℝ} (v : ∀ i, w i ∈ stdSimplex ℝ U)
    (F : D → U → ℝ) (c : D → ℝ) (hz : 1 ≤ z) (ht : z ≤ T) (budget : ∑ i, c i ≤ T)
    (mom : ∀ i t, |t| ≤ 1 → avg (w i) (fun x => exp (t*F i x)) ≤ exp (2*c i*t^2)) :
    avg (joint w) (fun x => if 3*√T*√z ≤ ∑ i, F i (x i) then 1 else 0) ≤ exp (-z) := by
  have tp : 0 < T := by linarith
  let t := √z/√T
  have t0 : 0 ≤ t := by unfold t; positivity
  have t1 : |t| ≤ 1 := by rw [abs_of_nonneg t0]; exact (div_le_one (by positivity : 0<√T)).mpr (sqrt_le_sqrt ht)
  have a := sum_mgf v F (fun i => 2*c i*t^2) (fun i => mom i t t1)
  rw [← sum_mul,← mul_sum] at a
  apply exp_event (joint_mem v) t0 a
  refine le_trans (add_le_add_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left budget (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg t)) z) ?_
  have zp : 0 < z := by linarith
  unfold t; rw [div_pow,sq_sqrt zp.le,sq_sqrt tp.le]; field_simp; linarith only [sq_sqrt zp.le]

#print axioms stock_law
#print axioms null_bias
#print axioms cost_tail
end
end TransportGame.Pool.Reserve
