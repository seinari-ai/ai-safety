import Pure.UniversalPrior.Arithmetic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.Induction

/-! Fixed-width binary digits, most significant bit first, and the
supermartingale inequality over a full block of binary steps. -/
namespace UniversalPrior

/-- The low `k` bits of `a`, including leading zeroes. -/
def bits : ℕ → ℕ → Word
  | 0, _ => []
  | k+1, a => bits k (a / 2) ++ [decide (a % 2 = 1)]

@[simp] theorem bits_nil (a : ℕ) : bits 0 a = [] := rfl

theorem bits_succ (k a : ℕ) :
    bits (k+1) a = bits k (a / 2) ++ [decide (a % 2 = 1)] := rfl

@[simp] theorem bits_length (k a : ℕ) : (bits k a).length = k := by
  induction k generalizing a <;> simp [bits, *]

@[simp] theorem bits_even (k a : ℕ) : bits (k+1) (2*a) = bits k a ++ [false] := by
  simp [bits_succ]

@[simp] theorem bits_odd (k a : ℕ) : bits (k+1) (2*a+1) = bits k a ++ [true] := by
  rw [bits_succ, show (2*a+1)/2 = a by omega, show (2*a+1)%2 = 1 by omega]
  rfl

@[simp] theorem bits_zero (k : ℕ) : bits k 0 = List.replicate k false := by
  induction k <;> simp [bits_succ, List.replicate_succ', *]

@[simp] theorem bits_last (k : ℕ) : bits k (2^k - 1) = List.replicate k true := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have : 0 < 2^k := Nat.two_pow_pos k
    rw [pow_succ', show 2 * 2^k - 1 = 2 * (2^k - 1) + 1 by omega, bits_odd, ih,
      List.replicate_succ']

/-- Primitive recursion over the positions, avoiding recursion on a changing input. -/
theorem bits_prim : Primrec₂ bits := by
  have h : Primrec₂ (fun (p : ℕ × ℕ) (i : ℕ) => decide (p.2 / 2^i % 2 = 1)) :=
    Primrec.eq.decide.comp (Primrec.nat_mod.comp
      (Primrec.nat_div.comp (Primrec.snd.comp .fst) (prim_pow2.comp .snd)) (.const 2)) (.const 1)
  refine (Primrec.list_reverse.comp (Primrec.list_map (Primrec.list_range.comp .fst) h)).to₂.of_eq ?_
  intro k a
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    rw [bits_succ, ← ih, List.range_succ_eq_map]
    simp [Function.comp_def, Nat.div_div_eq_div_mul, pow_succ']

theorem bits_inj {k a b : ℕ} (ha : a < 2^k) (hb : b < 2^k) :
    bits k a = bits k b → a = b := by
  induction k generalizing a b with
  | zero => simp only [pow_zero] at *; omega
  | succ k ih =>
    rw [pow_succ'] at ha hb
    rw [bits_succ, bits_succ, List.append_singleton_inj, decide_eq_decide]
    rintro ⟨h, h'⟩
    have := ih (a := a / 2) (b := b / 2) (by omega) (by omega) h
    omega

theorem bits_surj (x : Word) : ∃ a < 2^x.length, bits x.length a = x := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨0, Nat.zero_lt_one, rfl⟩
  | append_singleton x b ih =>
    obtain ⟨a, ha, h⟩ := ih
    rw [List.length_append, List.length_singleton, pow_succ']
    cases b
    · exact ⟨2*a, by omega, by rw [bits_even, h]⟩
    · exact ⟨2*a+1, by omega, by rw [bits_odd, h]⟩

open Finset

/-- The step inequality works for signed functions as well. Applying it to
both signs gives equality for additive mass. -/
private theorem avg_le {r : Word → ℝ}
    (h : ∀ x, r (x ++ [false]) + r (x ++ [true]) ≤ 2 * r x) (x : Word) (k : ℕ) :
    ∑ a ∈ range (2^k), r (x ++ bits k a) ≤ (2:ℝ)^k * r x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have pairs (n : ℕ) : ∑ a ∈ range (2*n), r (x ++ bits (k+1) a) ≤
        2 * ∑ a ∈ range n, r (x ++ bits k a) := by
      induction n with
      | zero => simp
      | succ n hn =>
        rw [Nat.mul_succ, sum_range_succ, sum_range_succ, sum_range_succ (n := n),
          bits_even, bits_odd, ← List.append_assoc, ← List.append_assoc, mul_add, add_assoc]
        exact add_le_add hn (h _)
    rw [pow_succ', pow_succ', mul_assoc]
    exact (pairs _).trans (mul_le_mul_of_nonneg_left ih (by positivity))

theorem superavg {r : Word → ℝ} (hr : Super r) (x : Word) (k : ℕ) :
    ∑ a ∈ range (2^k), r (x ++ bits k a) ≤ (2:ℝ)^k * r x := avg_le hr.step x k

theorem addavg {r : Word → ℝ}
    (h : ∀ x, r (x ++ [false]) + r (x ++ [true]) = 2 * r x) (x : Word) (k : ℕ) :
    ∑ a ∈ range (2^k), r (x ++ bits k a) = (2:ℝ)^k * r x := by
  refine le_antisymm (avg_le (fun y => (h y).le) x k) ?_
  simpa only [sum_neg_distrib, mul_neg, neg_le_neg_iff] using
    avg_le (r := fun y => -r y) (fun y => by rw [← neg_add, h, mul_neg]) x k

end UniversalPrior
