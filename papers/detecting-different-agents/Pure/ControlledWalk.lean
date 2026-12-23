import Pure.ControlledExtract

/-! A bounded stopping test. The terminal functional is a positive linear
map, so the tail and stopped-moment arguments use finite sums alone. -/
namespace Controlled.Coin
open Machine Bandit
noncomputable section

def walk (j : ℕ) (timeout : Bool) : (k : ℕ) → ℤ → Test Unit Bool k
  | 0, z => .stop (if z = j then true else if z = -(j:ℤ) then false else timeout)
  | k+1, z => if z = j then .stop true else if z = -(j:ℤ) then .stop false else
      .ask () fun b => if b then walk j timeout k (z+1) else walk j timeout k (z-1)

def terminal (p : ℝ) (j : ℕ) : ℕ → ℤ → (ℤ → ℝ) →ₗ[ℝ] ℝ
  | 0, z => LinearMap.proj z
  | k+1, z => if z = j ∨ z = -(j:ℤ) then LinearMap.proj z else
      p • terminal p j k (z+1) + (1-p) • terminal p j k (z-1)

variable {p : ℝ} {j k : ℕ} {z : ℤ}

theorem terminal_step (p : ℝ) (j k : ℕ) (z : ℤ) (f : ℤ → ℝ) :
    terminal p j (k+1) z f = if z = j ∨ z = -(j:ℤ) then f z else
    mix p (terminal p j k (z+1) f) (terminal p j k (z-1) f) := by
  rw [terminal]; split <;> rfl

theorem terminal_mono (hp : 0 ≤ p) (hu : p ≤ 1) (hz : -(j:ℤ) ≤ z ∧ z ≤ j)
    {f g : ℤ → ℝ} (h : ∀ i, -(j:ℤ) ≤ i → i ≤ j → f i ≤ g i) :
    terminal p j k z f ≤ terminal p j k z g := by
  induction k generalizing z with
  | zero => exact h _ hz.1 hz.2
  | succ k ih =>
    rw [terminal_step,terminal_step]; split
    · exact h _ hz.1 hz.2
    · exact add_le_add (mul_le_mul_of_nonneg_left (ih (by omega)) hp)
        (mul_le_mul_of_nonneg_left (ih (by omega)) (sub_nonneg.mpr hu))

theorem harmonic (p : ℝ) (j k : ℕ) (f : ℤ → ℝ) (h : ∀ i, mix p (f (i+1)) (f (i-1)) = f i) (z) :
    terminal p j k z f = f z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih => rw [terminal_step,ih,ih,h,ite_self]

theorem const (p : ℝ) (j k : ℕ) (z) (x : ℝ) : terminal p j k z (fun _ => x) = x :=
  harmonic _ _ _ _ (fun _ => by unfold mix; ring) _

def error (j : ℕ) (timeout : Bool) (z : ℤ) : ℝ :=
  if z = j then 0 else if z = -(j:ℤ) then 1 else if timeout then 0 else 1

def late (j : ℕ) (z : ℤ) : ℝ := if z = j ∨ z = -(j:ℤ) then 0 else 1

def lead (z : ℤ) := (z:ℝ)

theorem outcome (p : ℝ) (j k : ℕ) (b : Bool) (z) :
    terminal p j k z (error j b) = 1 - coined p (walk j b k z) := by
  induction k generalizing z with
  | zero =>
    change error j b z = _
    simp only [error,walk,coined,win]; split_ifs <;> simp_all
  | succ k ih =>
    rw [terminal_step,walk]
    by_cases t : z = j
    · simp [t,error,coined,win]
    by_cases s : z = -(j:ℤ)
    · simp only [s] at t ⊢; simp [t,error,coined,win]
    simp only [t,s,false_or,if_false,ih,coined,win,if_true,Bool.false_eq_true]
    unfold mix; ring

theorem drift (p : ℝ) (j k : ℕ) (b : Bool) (z) :
    terminal p j k z lead = lead z + (2*p-1) * tosses p (walk j b k z) := by
  induction k generalizing z with
  | zero => simp [terminal,tosses,walk,time]
  | succ k ih =>
    rw [terminal_step,walk]
    by_cases t : z = j
    · simp [t,tosses,time]
    by_cases s : z = -(j:ℤ)
    · simp only [s] at t ⊢; simp [t,tosses,time]
    simp only [t,s,false_or,if_false,ih,tosses,time,if_true,Bool.false_eq_true,lead,Int.cast_add,
      Int.cast_sub,Int.cast_one,mix]; ring

theorem tail (hp : 0 ≤ p) (hu : p ≤ 1) (j k : ℕ) (b : Bool) (z) :
    k * terminal p j k z (late j) ≤ tosses p (walk j b k z) := by
  induction k generalizing z with
  | zero => simp [walk,tosses,time]
  | succ k ih =>
    rw [walk]
    by_cases t : z = j ∨ z = -(j:ℤ)
    · rw [terminal_step,if_pos t,late,if_pos t]; split_ifs <;> simp [tosses,time]; omega
    have u : terminal p j (k+1) z (late j) ≤ 1 := by
      have all (n : ℕ) (i : ℤ) : terminal p j n i (late j) ≤ 1 := by
        induction n generalizing i with
        | zero => change late j i ≤ 1; unfold late; split <;> norm_num
        | succ n ig =>
          rw [terminal_step]; split
          · unfold late; split <;> norm_num
          · unfold mix; linarith only [mul_le_mul_of_nonneg_left (ig (i+1)) hp,
              mul_le_mul_of_nonneg_left (ig (i-1)) (sub_nonneg.mpr hu)]
      exact all _ _
    simp only [terminal_step,if_neg t,if_neg (not_or.mp t).1,if_neg (not_or.mp t).2,
      tosses,time,if_true,Bool.false_eq_true,if_false,Nat.cast_succ,mix] at u ⊢
    unfold tosses at ih
    linarith only [u,mul_le_mul_of_nonneg_left (ih (z+1)) hp,
      mul_le_mul_of_nonneg_left (ih (z-1)) (sub_nonneg.mpr hu)]

theorem reflect (hj : 0 < j) (p : ℝ) (k : ℕ) (b : Bool) (z : ℤ) :
    coined (1-p) (walk j b k (-z)) = 1 - coined p (walk j (!b) k z) ∧
    tosses (1-p) (walk j b k (-z)) = tosses p (walk j (!b) k z) := by
  induction k generalizing z with
  | zero =>
    by_cases t : z = j
    · simp [t,show -(j:ℤ) ≠ j by omega,walk,coined,win,tosses,time]
    by_cases s : z = -(j:ℤ)
    · simp [s,show -(j:ℤ) ≠ j by omega,walk,coined,win,tosses,time]
    cases b <;> simp [walk,t,s,show -z ≠ j by omega,coined,win,tosses,time]
  | succ k ih =>
    rw [walk,walk]
    by_cases t : z = j
    · simp [t,show -(j:ℤ) ≠ j by omega,coined,win,tosses,time]
    by_cases s : z = -(j:ℤ)
    · simp [s,show -(j:ℤ) ≠ j by omega,coined,win,tosses,time]
    simp only [if_neg t,if_neg s,if_neg (show -z ≠ j by omega),if_neg (show -z ≠ -(j:ℤ) by omega),
      show -z+1 = -(z-1) by omega,show -z-1 = -(z+1) by omega,coined,tosses,win,time,if_true,Bool.false_eq_true,if_false]
    have l := ih (z-1); have r := ih (z+1)
    unfold coined tosses at l r
    rw [l.1,r.1,l.2,r.2]; unfold mix; constructor <;> ring

#print axioms reflect
end
end Controlled.Coin
