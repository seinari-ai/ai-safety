module

public import BSG.ProfileSpec
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Linarith

/-! Linear inequalities in the defender's coverages and the joint attack masses.
The list of candidate inequalities depends on the game alone. -/

@[expose] public section
namespace BSG.Profile
open Arxiv.«2610.08796»

def targets (g : GameInput) := List.range g.numTargets
def types (g : GameInput) := List.range g.numTypes

def x (e : EquilibriumOutput) (t : ℕ) := e.1[t]?.getD 0

def blocks (m n : ℕ) (q : ℕ → ℕ → ℚ) :=
  (List.range m).flatMap fun i => (List.range n).map (q i)

def pack (g : GameInput) (a : ℕ → ℚ) (q : ℕ → ℕ → ℚ) :=
  (targets g).map a ++ blocks g.numTypes g.numTargets q

def encode (g : GameInput) (e : EquilibriumOutput) := pack g (x e) (entry e.2)

def decode (g : GameInput) (l : List ℚ) : EquilibriumOutput :=
  ((targets g).map fun j => l[j]?.getD 0,
    (types g).map fun i => (targets g).map fun j =>
      l[g.numTargets + (i * g.numTargets + j)]?.getD 0)

private theorem blocks_succ (m n : ℕ) (q : ℕ → ℕ → ℚ) :
    blocks (m+1) n q = blocks m n q ++ (List.range n).map (q m) := by
  simp [blocks, List.range_succ]

@[simp] theorem length_blocks (m n : ℕ) (q : ℕ → ℕ → ℚ) :
    (blocks m n q).length = m * n := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    simp [blocks_succ, ih, Nat.succ_mul]

@[simp] theorem length_pack (g : GameInput) (a : ℕ → ℚ) (q : ℕ → ℕ → ℚ) :
    (pack g a q).length = g.numTargets + g.numTypes * g.numTargets := by
  simp [pack, targets]

theorem get_blocks {m n i j : ℕ} (q : ℕ → ℕ → ℚ) (hi : i < m) (hj : j < n) :
    (blocks m n q)[i * n + j]? = some (q i j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [blocks_succ]
    by_cases he : i = m
    · subst i
      rw [List.getElem?_append_right (by simp), length_blocks, Nat.add_sub_cancel_left,
        List.getElem?_map, List.getElem?_range hj]; rfl
    · have him : i < m := by omega
      have hm := Nat.mul_le_mul_right n him
      rw [Nat.succ_mul] at hm
      rw [List.getElem?_append_left (by rw [length_blocks]; omega), ih him]

theorem encode_decode (g : GameInput) (l : List ℚ)
    (hl : l.length = g.numTargets + g.numTypes * g.numTargets) :
    encode g (decode g l) = l := by
  apply List.ext_getElem?; intro k
  by_cases hk : k < l.length
  · by_cases h : k < g.numTargets
    · rw [encode, pack, List.getElem?_append_left (by simpa [targets]),
        List.getElem?_map, targets, List.getElem?_range h]
      simp [x, decode, targets, List.getElem?_range h, List.getElem?_eq_getElem hk]
    · let a := k - g.numTargets
      have ha : a < g.numTypes * g.numTargets := by omega
      have hn : 0 < g.numTargets := Nat.pos_of_ne_zero fun hz => by simp [hz] at ha
      have hi := (Nat.div_lt_iff_lt_mul hn).mpr ha
      have hj := Nat.mod_lt a hn
      have he : a / g.numTargets * g.numTargets + a % g.numTargets = a :=
        Nat.div_add_mod' a _
      rw [encode, pack, List.getElem?_append_right (by simp [targets, le_of_not_gt h]),
        List.length_map, targets, List.length_range]
      change (blocks _ _ _)[a]? = _
      conv_lhs => arg 2; rw [← he]
      rw [get_blocks _ hi hj]
      have hk' : g.numTargets + a = k := by omega
      simp [entry, decode, types, targets, List.getElem?_range hi, List.getElem?_range hj,
        he, hk', List.getElem?_eq_getElem hk]
  · rw [List.getElem?_eq_none (by rw [encode, length_pack]; omega),
      List.getElem?_eq_none (by omega)]

private theorem dot_map (n : ℕ) (a b : ℕ → ℚ) :
    (List.zipWith (· * ·) ((List.range n).map a) ((List.range n).map b)).sum =
      ∑ j : Fin n, a j * b j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.zipWith_append (by simp),
      List.sum_append, ih, Fin.sum_univ_castSucc]
    simp

private theorem dot_blocks (m n : ℕ) (a b : ℕ → ℕ → ℚ) :
    (List.zipWith (· * ·) (blocks m n a) (blocks m n b)).sum =
      ∑ i : Fin m, ∑ j : Fin n, a i j * b i j := by
  induction m with
  | zero => simp [blocks]
  | succ m ih =>
    rw [blocks_succ, blocks_succ, List.zipWith_append (by simp), List.sum_append, ih, dot_map,
      Fin.sum_univ_castSucc]; rfl

theorem eval (g : GameInput) (e : EquilibriumOutput) (a : ℕ → ℚ) (b : ℕ → ℕ → ℚ) (r : ℚ) :
    rowEval (pack g a b, r) (encode g e) = (∑ j : Fin g.numTargets, a j * x e j) +
      ∑ i : Fin g.numTypes, ∑ j : Fin g.numTargets, b i j * entry e.2 i j := by
  simp only [rowEval, encode, pack, targets]
  rw [List.zipWith_append (by simp), List.sum_append, dot_map, dot_blocks]

/-- A coefficient concentrated on a single coordinate. -/
def spike (t : ℕ) (c : ℚ) (j : ℕ) := if j = t then c else 0

theorem sum_spike {n : ℕ} (t : Fin n) (c : ℚ) (f : Fin n → ℚ) :
    (∑ j : Fin n, spike t c j * f j) = c * f t := by
  simp [spike, Fin.val_inj, ite_mul]

def priorAt (g : GameInput) (i : ℕ) : ℚ := (g.2.2[i]?.getD (0, [])).1

def pay (g : GameInput) (i t : ℕ) : PayoffPair :=
  ((g.2.2[i]?.getD (0, [])).2[t]?).getD (0, 0)

def slope (g : GameInput) (i t : ℕ) := (pay g i t).1 - (pay g i t).2

def benefit (g : GameInput) (t : ℕ) :=
  (g.2.1[t]?.getD (0, 0)).2 - (g.2.1[t]?.getD (0, 0)).1

@[simp] theorem priorAt_fin (g : GameInput) (i : Fin g.numTypes) : priorAt g i = g.prior i := by
  rw [priorAt, List.getElem?_eq_getElem i.isLt]; rfl

@[simp] theorem pay_fin (g : GameInput) (i : Fin g.numTypes) (t : Fin g.numTargets) :
    pay g i t = g.attackerPayoff i t := by
  rw [pay, List.getElem?_eq_getElem i.isLt]; rfl

@[simp] theorem benefit_fin (g : GameInput) (t : Fin g.numTargets) : benefit g t = gain g t := by
  rw [benefit, List.getElem?_eq_getElem t.isLt]; rfl

def total (g : GameInput) (c : ℚ) : Row :=
  (pack g (fun _ => c) (fun _ _ => 0), c * g.1)

def bound (g : GameInput) (t : ℕ) (c d : ℚ) : Row :=
  (pack g (spike t c) (fun _ _ => 0), d)

def mass (g : GameInput) (i : ℕ) (c : ℚ) : Row :=
  (pack g (fun _ => 0) (fun k _ => spike i c k), c * priorAt g i)

def support (g : GameInput) (i t : ℕ) (c : ℚ) : Row :=
  (pack g (fun _ => 0) (fun k => spike t (spike i c k)), 0)

def compareCost (g : GameInput) (i t s : ℕ) : Row :=
  (pack g (fun j => spike t (slope g i t) j - spike s (slope g i s) j) (fun _ _ => 0),
    (pay g i t).1 - (pay g i s).1)

def compareGain (g : GameInput) (t s : ℕ) : Row :=
  (pack g (fun _ => 0) (fun _ j => spike s (benefit g s) j - spike t (benefit g t) j), 0)

def rows (g : GameInput) : List Row :=
  [total g 1, total g (-1)] ++
  (targets g).flatMap (fun t => [bound g t (-1) 0, bound g t 1 1, bound g t 1 0, bound g t (-1) (-1)] ++
    (targets g).map (compareGain g t)) ++
  (types g).flatMap (fun i => [mass g i 1, mass g i (-1)] ++
    (targets g).flatMap (fun t => [support g i t (-1), support g i t 1] ++
      (targets g).map (compareCost g i t)))

theorem rows_length (g : GameInput) : ∀ r ∈ rows g,
    r.1.length = g.numTargets + g.numTypes * g.numTargets := by
  simp only [rows, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons,
    List.forall_mem_map, total, bound, compareGain, mass, support, compareCost, length_pack]
  simp

/-- If the original profile satisfies an inequality up to the given precision,
the corrected profile satisfies it exactly. -/
def Tight (g : GameInput) (e f : EquilibriumOutput) (eps : ℚ) (r : Row) : Prop :=
  rowEval r (encode g e) ≤ r.2 + eps → rowEval r (encode g f) ≤ r.2

variable {g : GameInput} {e f : EquilibriumOutput} {eps : ℚ}

private theorem tight_total {c : ℚ} (h : Tight g e f eps (total g c)) :
    c * (∑ t : Fin g.numTargets, x e t) ≤ c * g.1 + eps →
    c * (∑ t : Fin g.numTargets, x f t) ≤ c * g.1 := by
  simpa only [Tight, total, eval, zero_mul, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum] using h

private theorem tight_bound (t : Fin g.numTargets) {c d : ℚ}
    (h : Tight g e f eps (bound g t c d)) :
    c * x e t ≤ d + eps → c * x f t ≤ d := by
  simpa only [Tight, bound, eval, zero_mul, Finset.sum_const_zero, add_zero, sum_spike] using h

private theorem tight_mass (i : Fin g.numTypes) {c : ℚ} (h : Tight g e f eps (mass g i c)) :
    c * (∑ t : Fin g.numTargets, entry e.2 i t) ≤ c * g.prior i + eps →
    c * (∑ t : Fin g.numTargets, entry f.2 i t) ≤ c * g.prior i := by
  simpa only [Tight, mass, eval, zero_mul, Finset.sum_const_zero, zero_add,
    ← Finset.mul_sum, sum_spike, priorAt_fin] using h

private theorem tight_support (i : Fin g.numTypes) (t : Fin g.numTargets) {c : ℚ}
    (h : Tight g e f eps (support g i t c)) :
    c * entry e.2 i t ≤ eps → c * entry f.2 i t ≤ 0 := by
  simpa only [Tight, support, eval, zero_mul, Finset.sum_const_zero, zero_add, sum_spike] using h

private theorem tight_cost (i : Fin g.numTypes) (t s : Fin g.numTargets)
    (h : Tight g e f eps (compareCost g i t s)) :
    cost g i t (x e t) ≤ cost g i s (x e s) + eps → cost g i t (x f t) ≤ cost g i s (x f s) := by
  simp only [Tight, compareCost, eval, zero_mul, Finset.sum_const_zero, add_zero, sub_mul,
    Finset.sum_sub_distrib, sum_spike, slope, pay_fin] at h
  unfold cost
  intro he
  have := h (by linarith only [he])
  linarith only [this]

private theorem tight_gain (t s : Fin g.numTargets) (h : Tight g e f eps (compareGain g t s)) :
    gain g s * load g.numTypes e.2 s ≤ gain g t * load g.numTypes e.2 t + eps →
    gain g s * load g.numTypes f.2 s ≤ gain g t * load g.numTypes f.2 t := by
  simp only [Tight, compareGain, eval, zero_mul, Finset.sum_const_zero, zero_add, sub_mul,
    Finset.sum_sub_distrib, sum_spike, benefit_fin, ← Finset.mul_sum, sub_le_iff_le_add,
    add_comm eps] at h
  simpa only [load, zero_add, add_zero] using h

/-- Endpoint and zero-mass inequalities preserve the implications in `Near`.
A boundary may become newly active, but it cannot become inactive. -/
theorem near_zero (h : Near g e eps) (heps : 0 ≤ eps)
    (ht : ∀ r ∈ rows g, Tight g e f eps r) : Near g f 0 := by
  simp only [rows, List.forall_mem_append, List.forall_mem_flatMap, List.forall_mem_cons,
    List.forall_mem_map, targets, types, List.mem_range] at ht
  obtain ⟨⟨⟨hu, hl, _⟩, hb⟩, hm⟩ := ht
  unfold Near at *
  change (∀ t : Fin g.numTargets, 0 ≤ x e t ∧ x e t ≤ 1) ∧ _ at h
  obtain ⟨hx, hx1, hx2, hq, hmass, hc, hg⟩ := h
  have keep (t : Fin g.numTargets) := (hb t t.isLt).1
  have kq (i : Fin g.numTypes) (t : Fin g.numTargets) := ((hm i i.isLt).2 t t.isLt).1
  have hx' (t : Fin g.numTargets) : 0 ≤ x f t ∧ x f t ≤ 1 := by
    have b := tight_bound t (keep t).1 (by linarith only [(hx t).1, heps])
    have a := tight_bound t (keep t).2.1 (by linarith only [(hx t).2, heps])
    constructor <;> linarith only [a, b]
  refine ⟨hx', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [one_mul, add_zero, x] using tight_total hu (by simpa only [one_mul, x] using hx1)
  · have b := tight_total hl (by unfold x; linarith only [hx2])
    unfold x at b; linarith only [b]
  · intro i t
    have b := tight_support i t (kq i t).1 (by linarith only [hq i t, heps])
    linarith only [b]
  · intro i
    have a := tight_mass i (hm i i.isLt).1.1 (by linarith only [hmass i, heps])
    have b := tight_mass i (hm i i.isLt).1.2.1 (by linarith only [hmass i, heps])
    linarith only [a, b]
  · intro i t s hft
    have hpos : 0 < entry e.2 i t := by
      by_contra! hp
      have b := tight_support i t (kq i t).2.1 (by linarith only [hp, heps])
      linarith only [b, hft]
    rw [add_zero]
    exact tight_cost i t s (((hm i i.isLt).2 t t.isLt).2 s s.isLt) (hc i t s hpos)
  · intro t s hft hfs
    change 0 < x f t at hft
    change x f s < 1 at hfs
    have hpos : 0 < x e t := by
      by_contra! hp
      have b := tight_bound t (keep t).2.2.1 (by linarith only [hp, heps])
      linarith only [b, hft]
    have hlt : x e s < 1 := by
      by_contra! hp
      have b := tight_bound s (keep s).2.2.2.1 (by linarith only [hp, heps])
      linarith only [b, hfs]
    rw [add_zero]
    exact tight_gain t s ((hb t t.isLt).2 s s.isLt) (hg t s hpos hlt)

end BSG.Profile
