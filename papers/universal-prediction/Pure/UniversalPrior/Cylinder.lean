import Pure.UniversalPrior.Arithmetic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.List.Induction

/-! Conditional fair-coin mass of finite lists of marks and their increasing limits.
Marks count with multiplicity. The search supplies the root bound. -/
namespace UniversalPrior

noncomputable def cyl (x y : Word) : ℝ :=
  if y <+: x then 1 else if x <+: y then 1 / (2 : ℝ) ^ (y.length - x.length) else 0

noncomputable def paid (D : List Word) (x : Word) : ℝ := (D.map (cyl x)).sum

@[simp] theorem paid_nil (x : Word) : paid [] x = 0 := rfl

theorem paid_cons (y : Word) (D : List Word) (x : Word) :
    paid (y :: D) x = cyl x y + paid D x := by simp [paid]

@[simp] theorem cyl_self (x : Word) : cyl x x = 1 := by simp [cyl]

theorem cyl_nn (x y : Word) : 0 ≤ cyl x y := by
  unfold cyl
  split_ifs <;> positivity

theorem paid_nn (D : List Word) (x : Word) : 0 ≤ paid D x := by
  induction D with
  | nil => simp
  | cons y D ih => rw [paid_cons]; exact add_nonneg (cyl_nn x y) ih

private def cylQ (x y : Word) : ℕ × ℕ :=
  if y <+: x then (1, 0) else if x <+: y then (1, 2 ^ (y.length - x.length) - 1) else (0, 0)

def cost (D : List Word) (x : Word) : ℕ × ℕ :=
  D.foldr (fun y a => qadd (cylQ x y) a) (0, 0)

open Primrec

theorem prim_prefix : PrimrecRel (fun x y : Word => x <+: y) :=
  (Primrec.eq.comp fst (list_take.comp (list_length.comp fst) snd)).of_eq
    (fun _ => List.prefix_iff_eq_take.symm)

private theorem prim_cylQ : Primrec₂ cylQ :=
  Primrec.ite (prim_prefix.comp snd fst) (const (1, 0)) <|
    Primrec.ite prim_prefix ((const 1).pair (nat_sub.comp
      (prim_pow2.comp (nat_sub.comp (list_length.comp snd) (list_length.comp fst))) (const 1)))
      (const (0, 0))

theorem prim_cost : Primrec₂ cost :=
  list_foldr (h := fun (p : List Word × Word) q => qadd (cylQ p.2 q.1) q.2) fst (const (0, 0))
    (prim_qadd.comp (prim_cylQ.comp (snd.comp fst) (fst.comp snd)) (snd.comp snd))

private theorem val_cylQ (x y : Word) : val (cylQ x y) = cyl x y := by
  have h : 1 ≤ (2 : ℕ) ^ (y.length - x.length) := Nat.one_le_pow _ _ (by decide)
  unfold cylQ cyl val
  split_ifs <;> simp [Nat.cast_sub h]

theorem val_cost (D : List Word) (x : Word) : val (cost D x) = paid D x := by
  induction D with
  | nil => simp [cost, val]
  | cons y D ih =>
    change val (qadd (cylQ x y) (cost D x)) = _
    rw [val_qadd, val_cylQ, ih, paid_cons]

@[simp] theorem cyl_root (y : Word) : cyl [] y = 1 / (2 : ℝ) ^ y.length := by
  cases y <;> simp [cyl]

private theorem cyl_bits (a b : Bool) (x y : Word) :
    cyl (a :: x) (b :: y) = if a = b then cyl x y else 0 := by
  by_cases e : a = b
  · simp [e, cyl]
  · simp [e, Ne.symm e, cyl]

theorem cyl_add (x y : Word) :
    cyl (x ++ [false]) y + cyl (x ++ [true]) y = 2 * cyl x y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simp [cyl]; ring
    | cons b y => cases b <;> simp [cyl_bits, pow_succ]
  | cons a x ih =>
    cases y with
    | nil => simp [cyl]; ring
    | cons b y =>
      simp only [List.cons_append, cyl_bits]
      split <;> simp [ih]

theorem paid_add (D : List Word) (x : Word) :
    paid D (x ++ [false]) + paid D (x ++ [true]) = 2 * paid D x := by
  induction D with
  | nil => simp
  | cons y D ih =>
    rw [paid_cons, paid_cons, paid_cons, add_add_add_comm, cyl_add, ih, mul_add]

/-- Moving to either child can at most double the conditional mass. -/
theorem paid_le_root (D : List Word) (x : Word) : paid D x ≤ 2 ^ x.length * paid D [] := by
  induction x using List.reverseRecOn with
  | nil => simp
  | append_singleton x b ih =>
    rw [List.length_append, List.length_singleton, pow_succ', mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ih (by positivity))
    rw [← paid_add]
    cases b
    · exact le_add_of_nonneg_right (paid_nn _ _)
    · exact le_add_of_nonneg_left (paid_nn _ _)

/-- The supremum of the two child masses can be approached at a common stage. -/
private theorem lub_add {D : ℕ → List Word} {p : Word → ℝ}
    (hm : ∀ x, Monotone (fun s => paid (D s) x))
    (hl : ∀ x, IsLUB (Set.range fun s => paid (D s) x) (p x)) (x : Word) :
    p (x ++ [false]) + p (x ++ [true]) = 2 * p x := by
  have ub (x : Word) (n : ℕ) : paid (D n) x ≤ p x := (hl x).1 ⟨n, rfl⟩
  apply le_antisymm
  · apply le_sub_iff_add_le.mp
    apply (hl _).2
    rintro _ ⟨s, rfl⟩
    apply le_sub_iff_add_le.mpr
    apply le_sub_iff_add_le'.mp
    apply (hl _).2
    rintro _ ⟨t, rfl⟩
    apply le_sub_iff_add_le'.mpr
    refine (add_le_add (hm _ (le_max_left s t)) (hm _ (le_max_right s t))).trans ?_
    rw [paid_add]
    exact mul_le_mul_of_nonneg_left (ub _ _) (by positivity)
  · rw [mul_comm, ← le_div_iff₀ (by positivity : (0 : ℝ) < 2)]
    apply (hl x).2
    rintro _ ⟨s, rfl⟩
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2), mul_comm, ← paid_add]
    exact add_le_add (ub _ _) (ub _ _)

/-- Uniform lower enumeration of conditional masses. No effective modulus is needed. -/
theorem paid_limit {budget : ℕ → ℝ} (D : ℕ → ℕ → List Word) (hp : Primrec₂ D)
    (hm : ∀ i x, Monotone (fun s => paid (D i s) x))
    (hb : ∀ i s, paid (D i s) [] ≤ budget i) :
    ∃ p : ℕ → Word → ℝ, Lower (fun z : ℕ × Word => p z.1 z.2) ∧
      (∀ i x, 0 ≤ p i x) ∧
      (∀ i x, p i (x ++ [false]) + p i (x ++ [true]) = 2 * p i x) ∧
      (∀ i, p i [] ≤ budget i) ∧
      ∀ i x, IsLUB (Set.range fun s => paid (D i s) x) (p i x) := by
  let p (i : ℕ) (x : Word) := sSup (Set.range fun s => paid (D i s) x)
  have hl (i : ℕ) (x : Word) : IsLUB (Set.range fun s => paid (D i s) x) (p i x) := by
    refine isLUB_csSup (Set.range_nonempty _) ?_
    refine ⟨2 ^ x.length * budget i, ?_⟩
    rintro _ ⟨s, rfl⟩
    exact (paid_le_root _ _).trans (mul_le_mul_of_nonneg_left (hb i s) (by positivity))
  refine ⟨p, ?_, ?_, fun i => lub_add (hm i) (hl i), ?_, hl⟩
  · refine ⟨fun z => cost (D z.1.1 z.2) z.1.2,
        prim_cost.comp (hp.comp (fst.comp fst) snd) (snd.comp fst), ?_, ?_⟩
    · intro z n
      rw [val_cost]
      exact (hl _ _).1 ⟨n, rfl⟩
    · intro z q hq
      obtain ⟨_, ⟨s, rfl⟩, hs⟩ := (lt_isLUB_iff (hl z.1 z.2)).mp hq
      exact ⟨s, by rw [val_cost]; exact hs⟩
  · exact fun i x => (paid_nn (D i 0) x).trans ((hl i x).1 ⟨0, rfl⟩)
  · intro i
    apply (hl i []).2
    rintro _ ⟨s, rfl⟩
    exact hb i s

end UniversalPrior
