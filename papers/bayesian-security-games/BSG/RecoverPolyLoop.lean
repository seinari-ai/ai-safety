module

public import BSG.RatSize
public import Mathlib.Algebra.BigOperators.Group.List.Basic

/-! Machine bounds for the loops in linear correction. Indices sent to a polynomial-time
map have binary encodings. For a range, bounding an arbitrary index by the range length
makes its unary encoding available to the body as well. -/

@[expose] public section
namespace Groundwork

variable {α β γ δ : Type} [Enc α] [Enc β] [Enc γ] [Enc δ]

theorem Unary.powConst {n : α → ℕ} (hn : Unary n) (k : ℕ) : Unary fun x => n x ^ k := by
  induction k with
  | zero => simpa only [pow_zero] using (Unary.const (α := α) 1)
  | succ k ih => simpa only [pow_succ] using ih.mul hn

namespace PolyT

theorem mapRangeUnary {n : α → ℕ} {f : α → ℕ → β} (hn : Unary n)
    (hf : Unary (fun p : α × ℕ => min p.2 (n p.1)) →
      PolyT fun p : α × ℕ => f p.1 (min p.2 (n p.1))) :
    PolyT fun x => (List.range (n x)).map (f x) := by
  have h := hn.comp (id' (α := α × ℕ)).fst
  refine (map (f := fun x i => f x (min i (n x)))
    (hf (h.of_le (min' id'.snd h.poly) (fun _ => min_le_right _ _))) (range hn)).congr ?_
  exact fun x => List.map_congr_left fun i hi => by rw [min_eq_left (List.mem_range.mp hi).le]

/-- Turn recursion with polynomially bounded intermediate words into a machine fold. -/
theorem boundedRec {n b : α → ℕ} {f : α → ℕ → β} {g : α → β → ℕ → β}
    (hn : Unary n) (h0 : PolyT fun x => f x 0)
    (hg : PolyT fun p : α × β × ℕ => g p.1 p.2.1 p.2.2)
    (hs : ∀ x i, g x (f x i) i = f x (i+1)) (hb : Unary b)
    (hsize : ∀ x i, i ≤ n x → len (f x i) ≤ b x) :
    PolyT fun x => f x (n x) := by
  have hfold (x : α) (i : ℕ) : (List.range i).foldl (g x) (f x 0) = f x i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [List.range_succ, List.foldl_append, ih]; exact hs x i
  obtain ⟨t, ht, _, hlen⟩ := PolyT.len_bound hb
  refine (foldl (g := g) (range hn) h0 hg ⟨t, ht, fun x i => ?_⟩).congr fun x => hfold x _
  rw [List.take_range, hfold]
  apply (hsize x _ (min_le_right _ _)).trans
  have := hlen x
  rw [len_units, List.length_replicate] at this
  omega

@[fun_prop] theorem zipWith {f : α → β → γ → δ} {l : α → List β} {r : α → List γ}
    (hf : PolyT fun p : α × β × γ => f p.1 p.2.1 p.2.2) (hl : PolyT l) (hr : PolyT r) :
    PolyT fun x => List.zipWith (f x) (l x) (r x) := by
  refine (map (f := fun x p => f x p.1 p.2) hf (hl.zip hr)).congr fun x => ?_
  rw [List.map_zip_eq_zipWith]; rfl

@[fun_prop] theorem prodNat {l : α → List ℕ} (hl : PolyT l) :
    PolyT fun x => (l x).prod := by
  obtain ⟨t, ht, _, hlen⟩ := hl.len_bound
  simp only [List.prod_eq_foldl]
  exact foldl_add (g := fun _ c e => c * e) hl (const 1) (by fun_prop)
    ⟨t, ht, fun x c e he => (len_mul_le c e).trans
      (Nat.add_le_add_left ((len_le_of_mem he).trans (hlen x)) _)⟩

end PolyT

/-- An integer addition increases the longer word by at most one binary digit. -/
theorem len_addZ_le (a b : ℤ) : len (a + b) ≤ max (len a) (len b) + 3 := by
  have h := Int.natAbs_add_le a b
  rcases le_total a.natAbs b.natAbs with hab | hab
  · have := PolyT.len_le_of_le_dbl (a := (a + b).natAbs) (c := b.natAbs) (by omega)
    simp only [len_nat, len_int] at *; omega
  · have := PolyT.len_le_of_le_dbl (a := (a + b).natAbs) (c := a.natAbs) (by omega)
    simp only [len_nat, len_int] at *; omega

theorem len_mulZ_le (a b : ℤ) : len (a * b) ≤ len a + len b := by
  have := PolyT.len_mul_le a.natAbs b.natAbs
  simp only [len_int, len_nat, Int.natAbs_mul] at *; omega

@[fun_prop] theorem PolyT.sumZ {l : α → List ℤ} (hl : PolyT l) :
    PolyT fun x => (l x).sum := by
  obtain ⟨t, ht, _, hlen⟩ := hl.len_bound
  simp only [List.sum_eq_foldl]
  refine PolyT.foldl_add (g := fun _ c e => c + e) hl (PolyT.const 0) (by fun_prop)
    ⟨fun n => t n + 3, ht.add (PB.const 3), fun x c e he => ?_⟩
  have := (len_le_of_mem he).trans (hlen x)
  apply (len_addZ_le c e).trans
  change _ ≤ len c + (t (len x) + 3)
  omega

end Groundwork
