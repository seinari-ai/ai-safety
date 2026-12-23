module

public import BSG.ProfileRows
public import Mathlib.Data.Finset.Max

/-! Convert joint probabilities into conditional strategies. Types of prior zero
choose a pure best response; this conversion preserves all defender gains. -/

@[expose] public section
namespace BSG.Profile
open Arxiv.«2610.08796»

def price (g : GameInput) (e : EquilibriumOutput) (i t : ℕ) :=
  -(pay g i t).1 + slope g i t * x e t

def cheapest (g : GameInput) (e : EquilibriumOutput) (i t : ℕ) :=
  (targets g).all fun s => decide (price g e i t ≤ price g e i s)

def best (g : GameInput) (e : EquilibriumOutput) (i : ℕ) :=
  ((targets g).find? (cheapest g e i)).getD 0

def prob (g : GameInput) (e : EquilibriumOutput) (i t : ℕ) : ℚ :=
  if priorAt g i = 0 then spike (best g e i) 1 t else entry e.2 i t / priorAt g i

def normalize (g : GameInput) (e : EquilibriumOutput) : EquilibriumOutput :=
  ((targets g).map (x e), (types g).map fun i => (targets g).map (prob g e i))

variable {g : GameInput} {e : EquilibriumOutput}

private theorem best_spec (hg : g.Valid) (e : EquilibriumOutput) (i : ℕ) :
    best g e i < g.numTargets ∧ ∀ s : Fin g.numTargets,
      price g e i (best g e i) ≤ price g e i s := by
  unfold best
  cases h : (targets g).find? (cheapest g e i) with
  | none =>
    obtain ⟨t, ht, hm⟩ := Finset.exists_min_image (Finset.range g.numTargets) (price g e i)
      ⟨0, Finset.mem_range.mpr hg.1⟩
    exfalso
    apply List.find?_eq_none.mp h t (List.mem_range.mpr (Finset.mem_range.mp ht))
    exact List.all_eq_true.mpr fun s hs => decide_eq_true (hm s (Finset.mem_range.mpr
      (List.mem_range.mp hs)))
  | some t =>
    have ht := List.find?_some h
    unfold cheapest at ht
    exact ⟨List.mem_range.mp (List.mem_of_find?_eq_some h), fun s =>
      of_decide_eq_true (List.all_eq_true.mp ht s (List.mem_range.mpr s.isLt))⟩

private theorem price_fin (i : Fin g.numTypes) (t : Fin g.numTargets) :
    price g e i t = cost g i t (x e t) := by simp only [price, slope, cost, pay_fin]

private theorem prior_pos (hg : g.Valid) (i : Fin g.numTypes) (hi : g.prior i ≠ 0) :
    0 < g.prior i := lt_of_le_of_ne (hg.2.2.2.2 i).1 (Ne.symm hi)

private theorem prob_sum (hg : g.Valid) (h : Near g e 0) (i : Fin g.numTypes) :
    (∑ t : Fin g.numTargets, prob g e i t) = 1 := by
  simp only [prob, priorAt_fin]
  by_cases hi : g.prior i = 0
  · let b : Fin g.numTargets := ⟨best g e i, (best_spec hg e i).1⟩
    simpa only [hi, ite_true, mul_one] using sum_spike b 1 (fun _ => 1)
  · simp only [hi, ite_false, div_eq_mul_inv, ← Finset.sum_mul, h.2.2.2.2.1 i, mul_inv_cancel₀ hi]

private theorem prob_nonneg (hg : g.Valid) (h : Near g e 0)
    (i : Fin g.numTypes) (t : Fin g.numTargets) : 0 ≤ prob g e i t := by
  simp only [prob, priorAt_fin, spike]
  split
  · split <;> simp
  · exact div_nonneg (h.2.2.2.1 i t) (hg.2.2.2.2 i).1

private theorem prior_mul (h : Near g e 0) (i : Fin g.numTypes) (t : Fin g.numTargets) :
    g.prior i * prob g e i t = entry e.2 i t := by
  simp only [prob, priorAt_fin]
  split
  next hi =>
    have hle := Finset.single_le_sum (f := fun s : Fin g.numTargets => entry e.2 i s)
      (fun s _ => h.2.2.2.1 i s) (Finset.mem_univ t)
    rw [h.2.2.2.2.1 i, hi] at hle
    rw [hi, zero_mul]
    exact le_antisymm (h.2.2.2.1 i t) hle
  next hi => exact mul_div_cancel₀ _ hi

private theorem best_response (hg : g.Valid) (h : Near g e 0)
    (i : Fin g.numTypes) (t s : Fin g.numTargets) (hp : 0 < prob g e i t) :
    cost g i t (x e t) ≤ cost g i s (x e s) := by
  by_cases hi : g.prior i = 0
  · simp only [prob, priorAt_fin, hi, ite_true, spike] at hp
    have heq : t.val = best g e i := by split at hp <;> simp_all only [lt_self_iff_false]
    rw [← price_fin, ← price_fin, heq]
    exact (best_spec hg e i).2 s
  · have hp' : 0 < entry e.2 i t := (prior_mul h i t) ▸ mul_pos (prior_pos hg i hi) hp
    simpa only [add_zero, x] using h.2.2.2.2.2.1 i t s hp'

theorem nash (hg : g.Valid) (h : Near g e 0) : g.IsBayesNash (normalize g e) := by
  have hc (t : Fin g.numTargets) : (normalize g e).1[t.val]?.getD 0 = x e t := by
    simp [normalize, targets]
  have hr (i : Fin g.numTypes) : (normalize g e).2[i.val]?.getD [] =
      (targets g).map (prob g e i) := by simp [normalize, types]
  have hp (i : Fin g.numTypes) (t : Fin g.numTargets) :
      ((targets g).map (prob g e i))[t.val]?.getD 0 = prob g e i t := by
    simp [targets]
  simp only [GameInput.IsBayesNash, hc, hr, hp]
  refine ⟨by simp [normalize, targets], by simp [normalize, types], ?_, h.1, ?_, ?_, ?_⟩
  · apply le_antisymm
    · simpa only [add_zero, x] using h.2.1
    · simpa only [add_zero, x] using h.2.2.1
  · intro i; exact ⟨by simp [targets], prob_sum hg h i, prob_nonneg hg h i⟩
  · intro i t s hpos
    have hcost := best_response hg h i t s hpos
    unfold cost at hcost
    linarith only [hcost]
  · intro t s ht hs
    simp only [prior_mul h]
    have hg' := h.2.2.2.2.2.2 t s ht hs
    simp only [gain, load, add_zero] at hg'
    rw [mul_comm, mul_comm _ ((g.defenderPayoff t).2 - (g.defenderPayoff t).1)]
    exact hg'

end BSG.Profile
