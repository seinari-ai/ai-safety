module

public import ToTuring.Lib.Unary

/-! Find adjacent grid indices with opposite answers. Monotonicity of
an oracle is unnecessary. The two outer answers can be assigned by hand. -/

@[expose] public section

namespace BSG.Bisect
open Groundwork

def step (U : ℕ) (p : ℕ → Bool) (a b : ℕ) :=
  bif decide (a+b < U) && p (a+b) then a+b else a

def jumps (n : ℕ) := ((List.range n).map fun i => 2^i : List ℕ).reverse

def search (U : ℕ) (p : ℕ → Bool) := (jumps U.size).foldl (step U p) 0

variable {U : ℕ} {p : ℕ → Bool}

private theorem halve (n a : ℕ) (ha : a < U) (hp : a = 0 ∨ p a = true)
    (hb : U ≤ a + 2^n ∨ p (a + 2^n) = false) :
    let k := (jumps n).foldl (step U p) a
    k < U ∧ (k = 0 ∨ p k = true) ∧ (k + 1 = U ∨ p (k+1) = false) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero] at hb
    change a < U ∧ _ ∧ (a + 1 = U ∨ p (a+1) = false)
    exact ⟨ha,hp,hb.imp_left (by omega)⟩
  | succ n ih =>
    have hj : jumps (n+1) = 2^n :: jumps n := by simp [jumps,List.range_succ]
    rw [hj,List.foldl_cons]
    by_cases hv : a + 2^n < U ∧ p (a+2^n) = true
    · have hstep : step U p a (2^n) = a + 2^n := by simp [step,hv.1,hv.2]
      rw [hstep]
      apply ih _ hv.1 (.inr hv.2)
      rwa [pow_succ, mul_two, ← add_assoc] at hb
    · have hstep : step U p a (2^n) = a := by
        by_cases h : a+2^n < U
        · have h' := Bool.eq_false_iff.mpr fun he => hv ⟨h,he⟩
          simp [step,h']
        · simp [step,h]
      rw [hstep]
      apply ih _ ha hp
      exact or_iff_not_imp_left.mpr fun h => Bool.eq_false_iff.mpr fun he => hv ⟨lt_of_not_ge h,he⟩

theorem spec (hU : 0 < U) (p : ℕ → Bool) :
    let k := search U p
    k < U ∧ (k = 0 ∨ p k = true) ∧ (k + 1 = U ∨ p (k+1) = false) :=
  halve U.size 0 hU (.inl rfl) (.inl (by simpa using (Nat.lt_size_self U).le))

variable {α : Type} [Enc α] {bound : α → ℕ} {query : α × ℕ → Bool}

private theorem poly_jumps {n : α → ℕ} (hn : Unary n) : PolyT fun x => jumps (n x) := by
  have h : PolyT fun x => ((List.range (n x)).map fun i => 2 ^ min i (n x) : List ℕ) := by
    apply PolyT.map _ (PolyT.range hn)
    apply PolyT.two_pow
    exact (hn.comp PolyT.id'.fst).of_le (PolyT.min' PolyT.id'.snd (hn.poly.comp PolyT.id'.fst))
      fun _ => min_le_right _ _
  exact h.reverse.congr fun x => congrArg List.reverse (List.map_congr_left fun _ hi => by
    rw [min_eq_left (List.mem_range.mp hi).le])

theorem poly (hu : PolyT bound) (hp : PolyT query) :
    PolyT fun x => search (bound x) (fun n => query (x,n)) := by
  have hn : Unary fun x => (bound x).size := by
    simpa only [Nat.size_eq_bits_len] using Unary.of_length hu.bits
  obtain ⟨b,hb,_,hlen⟩ := hu.len_bound
  refine PolyT.foldl_add (g := fun x => step (bound x) (fun n => query (x,n))) (poly_jumps hn)
    (PolyT.const 0) ?_ ⟨b,hb,?_⟩
  · unfold step
    exact PolyT.cond' (PolyT.and' (by fun_prop) (hp.comp (by fun_prop))) (by fun_prop) (by fun_prop)
  · intro x c e _
    unfold step
    cases h : (decide (c+e < bound x) && query (x,c+e)) with
    | false => exact Nat.le_add_right _ _
    | true =>
      have hl := (of_decide_eq_true (Bool.and_eq_true_iff.mp h).1 : c+e < bound x)
      exact (len_nat_mono hl.le).trans ((hlen x).trans (Nat.le_add_left _ _))

end BSG.Bisect
