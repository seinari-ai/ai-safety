import Reflection.Cube
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The crossing lemma plus compactness gives a product-cube theorem. Open, disjoint
requests for 0 and 1 in each coordinate have a common stochastic solution. The
index type need not be countable, and requests may depend on the whole oracle.
-/
noncomputable section
namespace Reflection
open Set

abbrev Prob := ↥(Set.Icc (0 : ℝ) 1)
abbrev Oracle (Q : Type*) := Q → Prob

variable {Q : Type*}

namespace Grid
private def scale (n : ℕ) (x : Point Q) : Oracle Q := fun i =>
  ⟨(min (x i) (n + 1) : ℕ) / ((n : ℝ) + 1), by
    refine ⟨by positivity, (div_le_one (by positivity)).mpr ?_⟩
    exact_mod_cast min_le_right (x i) (n + 1)⟩

private lemma near [DecidableEq Q] {s : Finset Q} {x y : Point Q} {n : ℕ}
    (hx : ∀ j, if j ∈ s then x j < n + 1 else x j = 0)
    (h : Corner s x y) (j : Q) :
    |(scale n y j : ℝ) - (scale n x j : ℝ)| ≤ 1 / ((n : ℝ) + 1) := by
  have hj := h j
  have h' := hx j
  have b : x j ≤ n ∧ x j ≤ y j ∧ y j ≤ x j + 1 := by
    by_cases hm : j ∈ s <;> simp [hm] at hj h' <;> omega
  simp only [scale, min_eq_left (show y j ≤ n + 1 by omega),
    min_eq_left (show x j ≤ n + 1 by omega), ← sub_div]
  rw [abs_of_nonneg (div_nonneg (sub_nonneg.mpr (by exact_mod_cast b.2.1)) (by positivity))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_le_iff_le_add']
  exact_mod_cast b.2.2

private abbrev Bundle (Q : Type*) := Oracle Q × (Q → Bool → Oracle Q)

private def approx (C : Q → Bool → Set (Oracle Q)) (i : Q) (n : ℕ) : Set (Bundle Q) :=
  ⋂ b, {w | w.2 i b ∈ C i b} ∩ ⋂ j,
    {w | |(w.2 i b j : ℝ) - (w.1 j : ℝ)| ≤ 1 / ((n : ℝ) + 1)}

private lemma approx_closed (C : Q → Bool → Set (Oracle Q)) (hc : ∀ i b, IsClosed (C i b))
    (i : Q) (n : ℕ) : IsClosed (approx C i n) := by
  refine isClosed_iInter fun b => ?_
  have he : Continuous (fun w : Bundle Q => w.2 i b) :=
    (continuous_apply b).comp ((continuous_apply i).comp continuous_snd)
  refine ((hc i b).preimage he).inter (isClosed_iInter fun j => ?_)
  have h₁ : Continuous (fun w : Bundle Q => (w.2 i b j : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp he)
  have h₂ : Continuous (fun w : Bundle Q => (w.1 j : ℝ)) :=
    continuous_subtype_val.comp ((continuous_apply j).comp continuous_fst)
  exact isClosed_le (h₁.sub h₂).abs continuous_const

private lemma approx_finite (C : Q → Bool → Set (Oracle Q))
    (cover : ∀ i x, x ∈ C i false ∨ x ∈ C i true)
    (low : ∀ i (x : Oracle Q), x i = 0 → x ∈ C i false)
    (high : ∀ i (x : Oracle Q), x i = 1 → x ∈ C i true)
    (t : Finset (Q × ℕ)) : (⋂ k ∈ t, approx C k.1 k.2).Nonempty := by
  classical
  let s := t.image Prod.fst
  let n := t.sup Prod.snd
  let l (i : Q) (y : Point Q) : Bool :=
    if y i = n + 1 then true else if scale n y ∈ C i false then false else true
  have hh (i : Q) (y : Point Q) (h : y i = n + 1) : scale n y i = 1 := by
    apply Subtype.ext
    simp [scale, h, div_self (show (n : ℝ) + 1 ≠ 0 by positivity)]
  have hl (i : Q) (y : Point Q) (h : y i = 0) : scale n y i = 0 := by
    apply Subtype.ext; simp [scale, h]
  have mem (i : Q) (y : Point Q) : scale n y ∈ C i (l i y) := by
    unfold l
    split
    · exact high i _ (hh _ _ ‹_›)
    split
    · assumption
    · exact (cover i _).resolve_left ‹_›
  obtain ⟨x, hx, hc⟩ := crossing (n + 1) s l
    (fun i _ y hy => by simp [l, hy, low i _ (hl i y hy)])
    (fun i _ y hy => by simp [l, hy])
  have pick : ∀ i b, ∃ y, i ∈ s → Corner s x y ∧ l i y = b := by
    intro i b
    by_cases hi : i ∈ s
    · obtain ⟨y, h⟩ := hc i hi b; exact ⟨y, fun _ => h⟩
    · exact ⟨x, fun h => (hi h).elim⟩
  choose y hy using pick
  refine ⟨(scale n x, fun i b => scale n (y i b)), ?_⟩
  simp only [mem_iInter, approx, mem_inter_iff, mem_ofPred_eq]
  intro k hk b
  obtain ⟨hb, he⟩ := hy k.1 b (Finset.mem_image_of_mem Prod.fst hk)
  refine ⟨by simpa only [he] using mem k.1 (y k.1 b), fun j => (near hx hb j).trans ?_⟩
  apply one_div_le_one_div_of_le (by positivity)
  exact add_le_add_left (Nat.cast_le.mpr (Finset.le_sup (f := Prod.snd) hk)) _

/-- Opposite-face closed covers on a product of intervals intersect. -/
theorem intersection (C : Q → Bool → Set (Oracle Q)) (hc : ∀ i b, IsClosed (C i b))
    (cover : ∀ i x, x ∈ C i false ∨ x ∈ C i true)
    (low : ∀ i (x : Oracle Q), x i = 0 → x ∈ C i false)
    (high : ∀ i (x : Oracle Q), x i = 1 → x ∈ C i true) :
    ∃ x, ∀ i b, x ∈ C i b := by
  obtain ⟨w, hw⟩ := CompactSpace.iInter_nonempty (t := fun k : Q × ℕ => approx C k.1 k.2)
    (fun k => approx_closed C hc k.1 k.2) (approx_finite C cover low high)
  simp only [approx, mem_iInter, mem_inter_iff, mem_ofPred_eq] at hw
  refine ⟨w.1, fun i b => ?_⟩
  have eq : w.2 i b = w.1 := by
    funext j
    apply Subtype.ext
    by_contra hn
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr (sub_ne_zero.mpr hn))
    exact hn.not_ge ((hw (i, n) b).2 j)
  exact eq ▸ (hw (i, 0) b).1

end Grid

/-- A positive request requires a yes answer; a negative one requires a no.
On the unforced region every mixing probability is allowed. -/
structure Requests (Q : Type*) where
  yes : Q → Set (Oracle Q)
  no : Q → Set (Oracle Q)
  yes_open : ∀ i, IsOpen (yes i)
  no_open : ∀ i, IsOpen (no i)
  disjoint : ∀ i x, x ∈ yes i → x ∈ no i → False

def Requests.Solved (r : Requests Q) (x : Oracle Q) : Prop :=
  ∀ i, (x ∈ r.yes i → x i = 1) ∧ (x ∈ r.no i → x i = 0)

theorem Requests.exists_solution (r : Requests Q) : ∃ x, r.Solved x := by
  classical
  let C (i : Q) (b : Bool) : Set (Oracle Q) :=
    if b then {x | x i = 1} ∪ (r.yes i)ᶜ else {x | x i = 0} ∪ (r.no i)ᶜ
  have closed (i : Q) (b : Bool) : IsClosed (C i b) := by
    cases b
    · exact (isClosed_eq (continuous_apply i) continuous_const).union (r.no_open i).isClosed_compl
    · exact (isClosed_eq (continuous_apply i) continuous_const).union (r.yes_open i).isClosed_compl
  have cover (i : Q) (x : Oracle Q) : x ∈ C i false ∨ x ∈ C i true := by
    by_cases h : x ∈ r.no i
    · exact .inr (.inr (fun hy => r.disjoint i x hy h))
    · exact .inl (.inr h)
  obtain ⟨x, hx⟩ := Grid.intersection C closed cover (fun _ _ h => .inl h) (fun _ _ h => .inl h)
  refine ⟨x, fun i => ⟨fun hy => ?_, fun hn => ?_⟩⟩
  · exact (show x i = 1 ∨ x ∉ r.yes i from hx i true).resolve_right (not_not.mpr hy)
  · exact (show x i = 0 ∨ x ∉ r.no i from hx i false).resolve_right (not_not.mpr hn)

/-- As a check on scope, the same construction yields the cube fixed-point theorem. -/
theorem cube_fixed {f : Oracle Q → Oracle Q} (hf : Continuous f) : ∃ x, f x = x := by
  let r : Requests Q := {
    yes := fun i => {x | x i < f x i}
    no := fun i => {x | f x i < x i}
    yes_open := fun i => isOpen_lt (continuous_apply i) ((continuous_apply i).comp hf)
    no_open := fun i => isOpen_lt ((continuous_apply i).comp hf) (continuous_apply i)
    disjoint := fun i x h h' => lt_asymm (show x i < f x i from h) h' }
  obtain ⟨x, hx⟩ := r.exists_solution
  refine ⟨x, ?_⟩
  funext i
  apply le_antisymm
  · exact le_of_not_gt fun h => h.not_ge ((show f x i ≤ 1 from (f x i).2.2).trans_eq
      ((hx i).1 h).symm)
  · exact le_of_not_gt fun h => h.not_ge (((hx i).2 h).trans_le
      (show 0 ≤ f x i from (f x i).2.1))

end Reflection
