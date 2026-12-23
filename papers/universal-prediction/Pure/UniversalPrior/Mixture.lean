import Pure.UniversalPrior.Arithmetic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Data.List.Induction

/-! A single effective mixture forces high capital on every mark of one search.
The offers for different summands need not improve at the same stage. A witness
codes the number of summands and an independent offer index for each. -/
namespace UniversalPrior

open Finset Primrec

section Offers
variable {X : Type} [Primcodable X]

private def offer (a : (ℕ × X) × ℕ → ℕ × ℕ) (z : X × List ℕ) (m : ℕ) : ℕ × ℕ :=
  Nat.rec (motive := fun _ => ℕ × ℕ) (0, 0)
    (fun i t => qadd t (a ((i, z.1), z.2.getD i 0))) m

private theorem prim_offer {a : (ℕ × X) × ℕ → ℕ × ℕ} (ha : Primrec a) :
    Primrec₂ (offer a) :=
  nat_rec (g := fun (z : X × List ℕ) t => qadd t.2 (a ((t.1, z.1), z.2.getD t.1 0)))
    (const (0, 0)) (prim_qadd.comp (snd.comp snd)
      (ha.comp (((fst.comp snd).pair (fst.comp fst)).pair
        ((list_getD 0).comp (snd.comp fst) (fst.comp snd)))))

omit [Primcodable X] in
private theorem val_offer (a : (ℕ × X) × ℕ → ℕ × ℕ) (x : X) (l : List ℕ) (m : ℕ) :
    val (offer a (x, l) m) = ∑ i ∈ range m, val (a ((i, x), l.getD i 0)) := by
  induction m with
  | zero => simp [offer, val]
  | succ m ih =>
    rw [sum_range_succ, ← ih, ← val_qadd]
    rfl

/-- Effective countable addition, without a computable modulus of convergence. -/
theorem Lower.tsum {f : ℕ → X → ℝ} (hf : Lower (fun z : ℕ × X => f z.1 z.2))
    (hs : ∀ x, Summable fun i => f i x) : Lower (fun x => ∑' i, f i x) := by
  obtain ⟨a, ha, hle, hlt⟩ := hf
  refine ⟨fun z => offer a (z.1, (Denumerable.ofNat (List ℕ × ℕ) z.2).1)
    (Denumerable.ofNat (List ℕ × ℕ) z.2).2, ?_, ?_, ?_⟩
  · have hd := (Primrec.ofNat (List ℕ × ℕ)).comp (snd (α := X))
    exact (prim_offer ha).comp (fst.pair (fst.comp hd)) (snd.comp hd)
  · intro x k
    rw [val_offer]
    exact (sum_le_sum fun i _ => hle (i, x) _).trans
      ((hs x).sum_le_tsum _ fun i _ => (val_nonneg _).trans (hle (i, x) 0))
  · intro x q hq
    obtain ⟨m, hm⟩ := ((hs x).hasSum.tendsto_sum_nat.eventually_const_lt hq).exists
    let d := ((∑ i ∈ range m, f i x) - q) / (m + 1 : ℝ)
    have hd : 0 < d := div_pos (sub_pos.mpr hm) (by positivity)
    choose k hk using fun i => hlt (i, x) (f i x - d) (sub_lt_self _ hd)
    let l := List.ofFn (fun i : Fin m => k i.val)
    refine ⟨Encodable.encode (l, m), ?_⟩
    simp only [Denumerable.ofNat_encode, val_offer]
    have he : d * (m + 1 : ℝ) = (∑ i ∈ range m, f i x) - q :=
      div_mul_cancel₀ _ (by positivity)
    calc
      q < ∑ i ∈ range m, (f i x - d) := by
        rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]; linarith
      _ ≤ _ := sum_le_sum fun i hi => by
        simpa [l, List.getD_eq_getElem?_getD, List.getElem?_ofFn, mem_range.mp hi] using (hk i).le

/-- Multiply offers by a uniformly computable, positive rational scale. -/
theorem Lower.scale {f : X → ℝ} (hf : Lower f) {w : X → ℕ × ℕ} (hw : Primrec w)
    (hp : ∀ x, 0 < val (w x)) : Lower (fun x => val (w x) * f x) := by
  obtain ⟨a, ha, hle, hlt⟩ := hf
  refine ⟨fun z => qmul (w z.1) (a z), prim_qmul.comp (hw.comp fst) ha, ?_, ?_⟩
  · intro x n
    rw [val_qmul]; exact mul_le_mul_of_nonneg_left (hle x n) (hp x).le
  · intro x q hq
    obtain ⟨n, hn⟩ := hlt x _ ((div_lt_iff₀' (hp x)).mpr hq)
    exact ⟨n, by rw [val_qmul]; exact (div_lt_iff₀' (hp x)).mp hn⟩
end Offers

/-- A root budget suffices for convergence on the whole tree. -/
theorem sum_super (f : ℕ → Word → ℝ) (hn : ∀ i x, 0 ≤ f i x)
    (ha : ∀ i x, f i (x ++ [false]) + f i (x ++ [true]) ≤ 2 * f i x)
    (hb : ∀ n, ∑ i ∈ range n, f i [] ≤ 1) :
    (∀ x, Summable fun i => f i x) ∧ Super (fun x => ∑' i, f i x) := by
  have hs : ∀ x, Summable fun i => f i x := by
    intro x
    induction x using List.reverseRecOn with
    | nil => exact summable_of_sum_range_le (fun i => hn i []) hb
    | append_singleton x b ih =>
      refine Summable.of_nonneg_of_le (fun i => hn i _) (fun i => ?_) (ih.mul_left 2)
      cases b
      · exact (le_add_of_nonneg_right (hn i _)).trans (ha i x)
      · exact (le_add_of_nonneg_left (hn i _)).trans (ha i x)
  refine ⟨hs, ?_⟩
  refine ⟨fun x => tsum_nonneg fun i => hn i x,
    Real.tsum_le_of_sum_range_le (fun i => hn i []) hb, ?_⟩
  intro x
  rw [← (hs _).tsum_add (hs _), ← tsum_mul_left]
  exact ((hs _).add (hs _)).tsum_le_tsum (fun i => ha i x) ((hs x).mul_left 2)

/-- Dominance of the sum gives one coefficient for every coordinate. -/
theorem Dominant.family {r : Word → ℝ} (h : Dominant r) (f : ℕ → Word → ℝ)
    (hf : Lower (fun z : ℕ × Word => f z.1 z.2)) (hn : ∀ i x, 0 ≤ f i x)
    (ha : ∀ i x, f i (x ++ [false]) + f i (x ++ [true]) ≤ 2 * f i x)
    (hb : ∀ n, ∑ i ∈ range n, f i [] ≤ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ i x, c * f i x ≤ r x := by
  obtain ⟨hs, hu⟩ := sum_super f hn ha hb
  obtain ⟨c, hc, hdom⟩ := h _ hu (Lower.tsum hf hs)
  exact ⟨c, hc, fun i x => (mul_le_mul_of_nonneg_left
    ((hs x).le_tsum i fun j _ => hn j x) hc.le).trans (hdom x)⟩

/-- Search `i` has quota `5/2^(2i+3)`; its weight `2^(i+2)/5` spends at
most `2^(-i-1)` at the root. Choose the search *after* obtaining dominance. -/
theorem spike {r : Word → ℝ} (h : Dominant r) (p : ℕ → Word → ℝ)
    (hp : Lower (fun z : ℕ × Word => p z.1 z.2)) (hn : ∀ i x, 0 ≤ p i x)
    (ha : ∀ i x, p i (x++[false]) + p i (x++[true]) = 2*p i x)
    (hb : ∀ i, p i [] ≤ 5/(2:ℝ)^(2*i+3)) : ∃ i, ∀ x, p i x = 1 → 3 < r x := by
  let w : ℕ → ℕ × ℕ := fun i => (2 ^ (i + 2), 4)
  have hw : Primrec w := (prim_pow2.comp (nat_add.comp .id (const 2))).pair (const 4)
  have hw' (i) : val (w i) = 2 ^ (i + 2) / 5 := by norm_num [w, val]
  have hw0 (i) : 0 < val (w i) := by rw [hw']; positivity
  have hbudget (n) : ∑ i ∈ range n, val (w i) * p i [] ≤ 1 := by
    refine le_trans (b := ∑ i ∈ range n, 1 / 2 / (2 : ℝ)^i) (sum_le_sum fun i _ => ?_) ?_
    · refine (mul_le_mul_of_nonneg_left (hb i) (hw0 i).le).trans_eq ?_
      rw [hw', show 2*i+3 = (i+2)+(i+1) by omega, pow_add _ (i + 2) (i + 1), pow_succ _ i]
      field_simp
    · exact ((summable_geometric_two' 1).sum_le_tsum _ fun _ _ => by positivity).trans_eq
        (tsum_geometric_two' 1)
  obtain ⟨c, hc, hdom⟩ := h.family (fun i x => val (w i) * p i x)
    (hp.scale (hw.comp fst) (fun z => hw0 z.1)) (fun i x => mul_nonneg (hw0 i).le (hn i x))
    (fun i x => by rw [← mul_add, ha, mul_left_comm]) hbudget
  obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (15 / c) (show (1 : ℝ) < 2 by norm_num)
  refine ⟨i, fun x hx => lt_of_lt_of_le ?_ (hdom i x)⟩
  rw [hx, mul_one, hw', pow_add]
  linarith [(div_lt_iff₀' hc).mp hi]

end UniversalPrior
