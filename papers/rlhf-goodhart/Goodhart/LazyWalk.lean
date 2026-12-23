import Goodhart.Exponent

/-! A lazy nearest-neighbor walk on the integers. Work with expectations directly to keep
support bookkeeping out of the moment and heat-kernel estimates. The center is a maximum
for every even unimodal test when the holding probability dominates either step. -/

noncomputable section
namespace Goodhart.Heat
open Finset Real

structure Step where
  s : ℝ
  nonneg : 0 ≤ s
  lazy : 3*s ≤ 1

namespace Step
variable (P : Step)

lemma hold : 0 ≤ 1-2*P.s := by linarith [P.nonneg,P.lazy]

def step (f : ℤ → ℝ) (k : ℤ) := (1-2*P.s)*f k + P.s*(f (k+1)+f (k-1))

def run : ℕ → (ℤ → ℝ) → ℤ → ℝ
  | 0,f => f
  | n+1,f => P.step (run n f)

lemma advance (n : ℕ) (f : ℤ → ℝ) : P.run (n+1) f = P.run n (P.step f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih]; rfl

lemma const (n : ℕ) (a : ℝ) : P.run n (fun _ => a) = fun _ => a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [run,ih]; funext k; unfold step; ring

lemma add (n : ℕ) (f g : ℤ → ℝ) (k : ℤ) :
    P.run n (fun i => f i + g i) k = P.run n f k + P.run n g k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [run,step,ih]; ring

lemma sub (n : ℕ) (f g : ℤ → ℝ) (k : ℤ) :
    P.run n (fun i => f i - g i) k = P.run n f k - P.run n g k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [run,step,ih]; ring

lemma mul (n : ℕ) (a : ℝ) (f : ℤ → ℝ) (k : ℤ) :
    P.run n (fun i => a * f i) k = a * P.run n f k := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp only [run,step,ih]; ring

lemma sum {ι : Type} (n : ℕ) (s : Finset ι) (f : ℤ → ι → ℝ) (k : ℤ) :
    P.run n (fun i => ∑ j ∈ s, f i j) k = ∑ j ∈ s, P.run n (fun i => f i j) k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [P.const]
  | @insert a s h ih => simp only [sum_insert h,P.add,ih]

lemma shift (n : ℕ) (a : ℤ) (f : ℤ → ℝ) (k : ℤ) :
    P.run n (fun i => f (i+a)) k = P.run n f (k+a) := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    simp only [run,step,ih,show k+1+a = k+a+1 by omega,show k-1+a = k+a-1 by omega]

lemma mono (n : ℕ) {f g : ℤ → ℝ} (h : ∀ k, f k ≤ g k) (k : ℤ) : P.run n f k ≤ P.run n g k := by
  induction n generalizing k with
  | zero => exact h _
  | succ n ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) P.hold)
      (mul_le_mul_of_nonneg_left (add_le_add (ih _) (ih _)) P.nonneg)

lemma bound (n : ℕ) {f : ℤ → ℝ} {a : ℝ} (h : ∀ k, f k ≤ a) (k : ℤ) : P.run n f k ≤ a := by
  simpa only [P.const] using P.mono n (g := fun _ => a) h k

lemma positive (n : ℕ) {f : ℤ → ℝ} (h : ∀ k, 0 ≤ f k) (k : ℤ) : 0 ≤ P.run n f k := by
  simpa only [P.const] using P.mono n (f := fun _ => 0) h k

def Peak (f : ℤ → ℝ) := (∀ k, f (-k) = f k) ∧ ∀ k : ℕ, f (k+1) ≤ f k

lemma step_peak {f : ℤ → ℝ} (hf : Peak f) : Peak (P.step f) := by
  constructor
  · intro k
    rw [step,step,show -k+1 = -(k-1) by omega,show -k-1 = -(k+1) by omega,hf.1,hf.1,hf.1,add_comm (f (k-1))]
  · intro k
    cases k with
    | zero =>
      simp only [step,Nat.cast_zero,zero_add,zero_sub,hf.1,sub_self]
      have h := hf.2 0
      simp only [Nat.cast_zero,zero_add] at h
      have h1 : f (1+1) ≤ f 1 := hf.2 1
      linarith [mul_nonneg (show 0 ≤ 1-3*P.s by linarith [P.lazy]) (sub_nonneg.mpr h),
        mul_nonneg P.nonneg (sub_nonneg.mpr h1)]
    | succ k =>
      simp only [step,Nat.cast_succ,add_sub_cancel_right]
      apply add_le_add (mul_le_mul_of_nonneg_left (hf.2 (k+1)) P.hold)
      apply mul_le_mul_of_nonneg_left _ P.nonneg
      exact add_le_add (hf.2 (k+2)) (hf.2 k)

lemma peak {f : ℤ → ℝ} (hf : Peak f) (n : ℕ) : Peak (P.run n f) := by
  induction n with
  | zero => exact hf
  | succ n ih => exact P.step_peak ih

lemma center {f : ℤ → ℝ} (hf : Peak f) (n : ℕ) (k : ℤ) : P.run n f k ≤ P.run n f 0 := by
  have hh := P.peak hf n
  have he (j : ℕ) : P.run n f j ≤ P.run n f 0 := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (hh.2 _).trans ih
  cases k with
  | ofNat k => exact he k
  | negSucc k => rw [Int.negSucc_eq,hh.1]; exact he (k+1)

lemma decreasing {f : ℤ → ℝ} (hf : Peak f) : Antitone (fun n => P.run n f 0) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [run,step]
  linarith [mul_le_mul_of_nonneg_left (P.center hf n (0+1)) P.nonneg,
    mul_le_mul_of_nonneg_left (P.center hf n (0-1)) P.nonneg]

/-- Absolute displacement. -/
def dist (k : ℤ) := (k.natAbs : ℝ)

lemma dist_sq (k : ℤ) : dist k ^ 2 = (k:ℝ)^2 := by
  cases k <;> simp [dist,Int.negSucc_eq]

lemma second (n : ℕ) (k : ℤ) : P.run n (fun i => dist i ^ 2) k = dist k ^ 2 + 2*P.s*n := by
  induction n generalizing k with
  | zero => simp [run]
  | succ n ih => simp only [run,step,ih]; simp only [dist_sq,Int.cast_sub,Int.cast_add,Int.cast_one,Nat.cast_succ]; ring

def rms (n : ℕ) := √(2*P.s*n)
lemma rms_nonneg (n : ℕ) : 0 ≤ P.rms n := sqrt_nonneg _
lemma rms_sq (n : ℕ) : P.rms n ^ 2 = 2*P.s*n := sq_sqrt (by have := P.nonneg; positivity)
lemma dist_zero : dist 0 = 0 := by simp [dist]

lemma first_le (n : ℕ) (hr : 0 < P.rms n) : P.run n dist 0 ≤ P.rms n := by
  have h := P.mono n (f := fun i => (2*P.rms n)*dist i)
    (g := fun i => dist i ^ 2 + P.rms n ^ 2) (fun i => by nlinarith [sq_nonneg (dist i-P.rms n)]) 0
  rw [P.mul,P.add,P.const,P.second,dist_zero,← P.rms_sq] at h
  exact le_of_mul_le_mul_left (by linarith : 2*P.rms n * _ ≤ 2*P.rms n * P.rms n) (by positivity)

end Step
end Goodhart.Heat
