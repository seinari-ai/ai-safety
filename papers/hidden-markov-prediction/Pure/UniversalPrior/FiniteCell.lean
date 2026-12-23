import Pure.UniversalPrior.FiniteBounds
import Pure.UniversalPrior.RawRace
import Pure.UniversalPrior.WeakGuardDefs
import Pure.UniversalPrior.MuTests

/-! After a prescribed initial bit, any supported continuation suffices.
A finite table chooses one outgoing edge at each state. -/
namespace UniversalPrior.FiniteState
open Weak Primrec MeasureTheory
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

private def extend (f : S → Bool) (x : Bool) : ℕ → Word
  | 0 => [x]
  | n+1 => let y := extend f x n; y ++ [f (state c y)]

private theorem prim_extend (f : S → Bool) : Primrec₂ (extend c f) := by
  have h : Primrec₂ (fun (_ : Bool) (p : ℕ × Word) => p.2 ++ [f (state c p.2)]) :=
    list_concat.comp (snd.comp snd) (((dom_finite f).comp (prim_state c)).comp (snd.comp snd))
  refine (nat_rec (list_cons.comp .id (const [])) h).of_eq ?_
  intro x n; induction n with
  | zero => rfl
  | succ n ih => simp only [extend,ih]

theorem pattern (hs : Recurrent c) (x : Bool) : ∃ p : ℕ → Word, Primrec p ∧
    ∀ i, [x] <+: p i ∧ (p i).length = span i ∧ 0 < law c (p i) ∧ law c (p i) < 1 := by
  have h : ∀ s, ∃ b, 0 < c.step s b := by
    intro s; by_cases e : 0 < c.step s true
    · exact ⟨true,e⟩
    · exact ⟨false,by linarith [c.sum s]⟩
  choose f hf using h
  refine ⟨fun i => extend c f x (span i-1), (prim_extend c f).comp (const x) (nat_sub.comp prim_span (const 1)),?_⟩
  have aux (n : ℕ) : [x] <+: extend c f x n ∧ (extend c f x n).length = n+1 ∧
      0 < law c (extend c f x n) ∧ law c (extend c f x n) < 1 := by
    induction n with
    | zero =>
      have lt : c.step c.initial x < 1 := by cases x <;> linarith [hs.split true,hs.split false,c.sum c.initial]
      simp [extend,law,hs.split,lt]
    | succ n ih =>
      rw [extend]
      refine ⟨ih.1.trans (List.prefix_append _ _),by simp [ih.2.1],?_⟩
      rw [law_step]; exact ⟨mul_pos (hf _) ih.2.2.1,
        lt_of_le_of_lt (mul_le_of_le_one_left ih.2.2.1.le (step_le c _ _)) ih.2.2.2⟩
  intro i; simpa only [Nat.sub_add_cancel (show 1 ≤ span i by unfold span; omega)] using aux (span i-1)

/-- The initial state for this estimate is the selected row. It need
not coincide with the source's original initial state. -/
theorem pattern_bound (hs : Recurrent c) (p : ℕ → Word) (len : ∀ i, (p i).length = span i) :
    ∃ g : ℕ → ℕ, Primrec g ∧ ∀ k, law c (p (g k)) ≤ 1/(2:ℝ)^(2*k+5) := by
  obtain ⟨L,_,_,_,upper⟩ := bounds c hs
  let g (k : ℕ) := L*(2*k+5)
  refine ⟨g,nat_mul.comp (const L) (nat_add.comp (nat_mul.comp (const 2) .id) (const 5)),fun k => ?_⟩
  apply (Atomless.semi_below (source c).semi (List.take_prefix (g k) (p (g k)))).trans
  apply upper
  rw [List.length_take,len,min_eq_left (show g k ≤ span (g k) by unfold span; omega)]

theorem dyadic_margin {e : ℕ → ℕ} (he : Primrec e) :
    Lower (fun i => 1/(2:ℝ)^e i) ∧ Lower (fun i => 1-1/(2:ℝ)^e i) := by
  have k : Primrec (fun i => List.replicate (e i) false) := by
    simpa only [id_eq,List.map_const',List.length_range] using list_map
      (list_range.comp he) (g := fun _ _ => false) (const false)
  simpa only [FairCoin.law,List.length_replicate] using And.intro (FairCoin.source.lower.pull k) (FairCoin.source.upper.pull k)

#print axioms pattern
end UniversalPrior.FiniteState
