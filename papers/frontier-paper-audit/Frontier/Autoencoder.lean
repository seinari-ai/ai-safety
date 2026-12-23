import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Cui et al. (ICLR 2026), Theorem 1. Rows are vectors of the physical input
space. `signal A x` is Wp x when the rows A are the columns of Wp. -/
noncomputable section
open scoped RealInnerProductSpace
open Finset
namespace Frontier.SAE

variable {V I H J : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fintype I] [Fintype H] [Fintype J]

def signal (A : I → V) (x : I → ℝ) : V := ∑ i, x i • A i

def code (A : I → V) (z : V) (i : I) : ℝ := max ⟪z, A i⟫ 0

def decode (A : I → V) (z : V) : V := signal A (code A z)

def error (A : I → V) (z : V) : ℝ := ‖z - decode A z‖ ^ 2

/-- The rows have unit length and nonpositive pairwise interference. -/
structure Frame (A : I → V) : Prop where
  unit : ∀ i, ⟪A i, A i⟫ = 1
  off : ∀ i j, i ≠ j → ⟪A i, A j⟫ ≤ 0

def Axes (A : I → V) : Prop := ∀ i j, i ≠ j → ⟪A i, A j⟫ = 0 ∨ A i = -A j

/-- Finite scalar law with both zero and a positive value in its support. -/
structure Law (J : Type*) [Fintype J] where
  value : J → ℝ
  prob : J → ℝ
  nonneg : ∀ j, 0 ≤ value j
  pos : ∀ j, 0 < prob j
  total : ∑ j, prob j = 1
  zero : ∃ j, value j = 0
  high : ∃ j, 0 < value j

variable [DecidableEq I]

def mass (L : Law J) (ω : I → J) : ℝ := ∏ i, L.prob (ω i)

theorem mass_total (L : Law J) : (∑ ω : I → J, mass L ω) = 1 := by
  simpa [mass, L.total] using (Fintype.prod_sum (κ := fun _ : I => J) (fun _ j => L.prob j)).symm

omit [DecidableEq I] in
theorem mass_pos (L : Law J) (ω : I → J) : 0 < mass L ω :=
  prod_pos fun i _ => L.pos (ω i)

def input (A : I → V) (L : Law J) (ω : I → J) : V := signal A (L.value ∘ ω)

/-- Equation (4), with independent coordinates of the same law. -/
def loss (A : I → V) (L : Law J) (B : H → V) : ℝ :=
  ∑ ω : I → J, mass L ω * error B (input A L ω)

def Optimal (A : I → V) (L : Law J) (B : H → V) : Prop :=
  ∀ C : H → V, loss A L B ≤ loss A L C

theorem loss_nonneg (A : I → V) (L : Law J) (B : H → V) : 0 ≤ loss A L B :=
  sum_nonneg fun ω _ => mul_nonneg (mass_pos L ω).le (sq_nonneg _)

omit [DecidableEq I] in
theorem decode_reindex (B : H → V) (e : I ≃ H) (z : V) :
    decode (B ∘ e) z = decode B z :=
  e.sum_comp (fun j => code B z j • B j)

omit [DecidableEq I] in
theorem decode_pad (A : I → V) (z : V) :
    decode (Sum.elim A (fun _ : H => (0 : V))) z = decode A z := by
  simp [decode, signal, code, Fintype.sum_sum_type]

private theorem scale_decode (B : H → V) (z : V) {r : ℝ} (hr : 0 ≤ r) :
    decode (fun j => r • B j) z = r ^ 2 • decode B z := by
  unfold decode signal
  rw [Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_smul, smul_smul]
  have h : code (fun j => r • B j) z i = r * code B z i := by
    simp [code, real_inner_smul_right, mul_max_of_nonneg _ _ hr]
  rw [h]
  congr 1
  ring

/-- Correlation of the residual with the reconstruction: half the negative
slope of the loss in squared scale. -/
def gain (A : I → V) (z : V) : ℝ := ⟪decode A z, z - decode A z⟫

private def interaction (A : I → V) (z : V) (i j : I) : ℝ :=
  if i = j then 0 else code A z i * code A z j * (-⟪A i, A j⟫)

theorem gain_formula {A : I → V} (h : Frame A) (z : V) :
    gain A z = ∑ i, ∑ j, interaction A z i j := by
  unfold gain decode signal
  rw [sum_inner]
  apply sum_congr rfl
  intro i _
  rw [real_inner_smul_left, inner_sub_right, inner_sum, mul_sub, mul_sum]
  have hsq : code A z i * ⟪A i, z⟫ = code A z i ^ 2 := by
    rw [real_inner_comm]
    unfold code
    rcases le_total 0 ⟪z, A i⟫ with hi | hi
    · rw [max_eq_left hi, pow_two]
    · rw [max_eq_right hi]; ring
  rw [hsq, show code A z i ^ 2 = ∑ j : I, if i = j then code A z i ^ 2 else 0 by simp,
    ← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [real_inner_smul_right]
  by_cases hij : i = j
  · subst j
    rw [h.unit]; simp [interaction, pow_two]
  · simp [interaction, hij]
    ring

omit [Fintype I] in
private theorem interaction_nonneg {A : I → V} (h : Frame A) (z : V) (i j : I) :
    0 ≤ interaction A z i j := by
  unfold interaction
  split
  · exact le_rfl
  · rename_i hij
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
      (neg_nonneg.mpr (h.off i j hij))

private theorem gain_pos {A : I → V} (h : Frame A) {z : V} {i j : I} (hij : i ≠ j)
    (hg : ⟪A i, A j⟫ < 0) (hi : 0 < ⟪z, A i⟫) (hj : 0 < ⟪z, A j⟫) : 0 < gain A z := by
  rw [gain_formula h]
  refine sum_pos' (fun k _ => sum_nonneg fun l _ => interaction_nonneg h z k l)
    ⟨i, mem_univ i, sum_pos' (fun l _ => interaction_nonneg h z i l) ⟨j, mem_univ j, ?_⟩⟩
  rw [interaction, if_neg hij]
  exact mul_pos (mul_pos (lt_max_of_lt_left hi) (lt_max_of_lt_left hj)) (neg_pos.mpr hg)

theorem gain_nonneg {A : I → V} (h : Frame A) (z : V) : 0 ≤ gain A z := by
  classical
  rw [gain_formula h]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ => interaction_nonneg h _ i j

/-- The support can be infinite; the witness uses two of its points. -/
theorem gain_witness {A : I → V} (h : Frame A) {K : Type*} (value : K → ℝ)
    (zero : ∃ j, value j = 0) (high : ∃ j, 0 < value j) (bad : ¬Axes A) :
    ∃ ω : I → K, 0 < gain A (signal A (value ∘ ω)) := by
  unfold Axes at bad
  push Not at bad
  obtain ⟨i, j, hij, hg, ha⟩ := bad
  obtain ⟨b, hb⟩ := zero
  obtain ⟨a, hpos⟩ := high
  let ω := fun k => if k = i ∨ k = j then a else b
  have hω : signal A (value ∘ ω) = value a • (A i + A j) := by
    rw [signal, smul_add]
    have he (k : I) : (value ∘ ω) k • A k =
        (if k = i then value a • A k else 0) + (if k = j then value a • A k else 0) := by
      by_cases hki : k = i
      · subst k; simp [ω, hij]
      · by_cases hkj : k = j <;> simp [ω, hki, hkj, hb, hij.symm]
    simp_rw [he, sum_add_distrib]
    simp
  have hn : A i + A j ≠ 0 := fun e => ha (eq_neg_of_add_eq_zero_left e)
  have hp := real_inner_self_pos.mpr hn
  rw [inner_add_left, inner_add_right, inner_add_right, h.unit, h.unit,
    real_inner_comm (A i) (A j)] at hp
  refine ⟨ω, gain_pos h hij (lt_of_le_of_ne (h.off i j hij) hg) ?_ ?_⟩
  · rw [hω, real_inner_smul_left, inner_add_left, h.unit, real_inner_comm (A i) (A j)]
    exact mul_pos hpos (by linarith)
  · rw [hω, real_inner_smul_left, inner_add_left, h.unit]
    exact mul_pos hpos (by linarith)

theorem scale_identity (B : H → V) (z : V) {t : ℝ} (ht : 0 < t) :
    error (fun j => Real.sqrt (1+t) • B j) z =
      error B z - 2*t * gain B z + t^2 * ‖decode B z‖^2 := by
  unfold error gain
  rw [scale_decode B z (Real.sqrt_nonneg _), Real.sq_sqrt (by linarith),
    add_smul, one_smul, ← sub_sub, norm_sub_sq_real (z - decode B z),
    real_inner_smul_right, real_inner_comm (decode B z) (z - decode B z),
    norm_smul, Real.norm_eq_abs, abs_of_pos ht]
  ring

theorem scale_drop {G P : ℝ} (hG : 0 < G) (hP : 0 ≤ P) (L : ℝ) :
    ∃ t : ℝ, 0 < t ∧ 1 < Real.sqrt (1+t) ∧ L - 2*t*G + t^2*P < L := by
  let t := G / (P+1)
  have ht : 0 < t := div_pos hG (by linarith)
  have he : t * (P+1) = G := div_mul_cancel₀ _ (by linarith)
  refine ⟨t, ht, ?_, ?_⟩
  · nlinarith [Real.sq_sqrt (show 0 ≤ 1+t by linarith), Real.sqrt_nonneg (1+t)]
  · nlinarith [mul_pos ht hG, congrArg (fun y : ℝ => t*y) he]

/-- In fact a single positive rescaling of the proposed weights strictly improves
population MSE. This applies also after arbitrary permutation or zero padding. -/
theorem strict_improvement {A : I → V} (h : Frame A) (L : Law J) (bad : ¬Axes A)
    {B : H → V} (same : ∀ z, decode B z = decode A z) :
    ∃ r : ℝ, 1 < r ∧ loss A L (fun j => r • B j) < loss A L B := by
  let G := ∑ ω, mass L ω * gain B (input A L ω)
  let P := ∑ ω, mass L ω * ‖decode B (input A L ω)‖^2
  have hP : 0 ≤ P := sum_nonneg fun ω _ => mul_nonneg (mass_pos L ω).le (sq_nonneg _)
  have hG : 0 < G := by
    obtain ⟨ω, hω⟩ := gain_witness h L.value L.zero L.high bad
    simp only [G, gain, same]
    apply sum_pos' _ ⟨ω, mem_univ ω, mul_pos (mass_pos L ω) hω⟩
    intro v _
    apply mul_nonneg (mass_pos L v).le
    exact gain_nonneg h _
  obtain ⟨t, ht, hr, drop⟩ := scale_drop hG hP (loss A L B)
  refine ⟨Real.sqrt (1+t), hr, ?_⟩
  calc
    _ = loss A L B - 2*t*G + t^2*P := by
      simp only [loss, G, P, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
      apply sum_congr rfl
      intro ω _
      rw [scale_identity _ _ ht]
      ring
    _ < _ := drop

private theorem axis_dot {A : I → V} (h : Frame A) (axes : Axes A) (i : I) :
    (∀ x, ⟪signal A x, A i⟫ = x i) ∨
    ∃ j, A j = -A i ∧ ∀ x, ⟪signal A x, A i⟫ = x i - x j := by
  by_cases pair : ∃ j, A j = -A i
  · obtain ⟨j, hj⟩ := pair
    have hji : j ≠ i := by
      intro he
      have e : ⟪A j, A i⟫ = -1 := by rw [hj, inner_neg_left, h.unit]
      rw [he, h.unit] at e
      norm_num at e
    right
    refine ⟨j, hj, fun x => ?_⟩
    rw [signal, sum_inner]
    have term (k : I) : ⟪x k • A k, A i⟫ =
        (if k = i then x k else 0) - (if k = j then x k else 0) := by
      by_cases ki : k = i
      · subst k; rw [real_inner_smul_left, h.unit]; simp [hji.symm]
      by_cases kj : k = j
      · subst k; rw [real_inner_smul_left, hj, inner_neg_left, h.unit]; simp [hji]
      have hkj := h.off k j kj
      rw [hj, inner_neg_right] at hkj
      simp [ki, kj, real_inner_smul_left, le_antisymm (h.off k i ki) (neg_nonpos.mp hkj)]
    simp_rw [term, sum_sub_distrib]
    simp
  · left
    intro x
    rw [signal, sum_inner, sum_eq_single_of_mem i (mem_univ i) _]
    · rw [real_inner_smul_left, h.unit, mul_one]
    · intro j _ hj
      rw [real_inner_smul_left, (axes j i hj).resolve_right (fun e => pair ⟨j, e⟩), mul_zero]

/-- Signed orthogonal axes reconstruct every nonnegative input, including dense ones. -/
theorem exact_on_axes {A : I → V} (h : Frame A) (axes : Axes A) {x : I → ℝ}
    (hx : ∀ i, 0 ≤ x i) : decode A (signal A x) = signal A x := by
  let z := signal A x
  let d := decode A z - z
  have orth (i : I) : ⟪d, A i⟫ = 0 := by
    rw [show d = signal A (code A z) - z from rfl, inner_sub_left]
    rcases axis_dot h axes i with hi | ⟨j, hj, hi⟩
    · simp [hi, code, z, max_eq_left (hx i)]
    · rw [hi, code, code, hj, inner_neg_right]
      rcases le_total 0 ⟪z, A i⟫ with hzi | hzi
      · rw [max_eq_left hzi, max_eq_right (neg_nonpos.mpr hzi)]; ring
      · rw [max_eq_right hzi, max_eq_left (neg_nonneg.mpr hzi)]; ring
  have annihilate (y : I → ℝ) : ⟪d, signal A y⟫ = 0 := by
    simp [signal, inner_sum, real_inner_smul_right, orth]
  by_contra ne
  have pos := real_inner_self_pos.mpr (show d ≠ 0 from sub_ne_zero.mpr ne)
  have e : ⟪d,d⟫ = 0 := by
    change ⟪d, signal A (code A z) - signal A x⟫ = 0
    rw [inner_sub_right, annihilate, annihilate, sub_zero]
  exact pos.ne' e

/-- Sharp replacement for Theorem 1 on all finite nondegenerate iid scalar laws
with a zero atom and all unit nonpositively interfering dictionaries. -/
theorem optimal_iff_axes {A : I → V} (h : Frame A) (L : Law J)
    {B : H → V} (same : ∀ z, decode B z = decode A z) : Optimal A L B ↔ Axes A := by
  constructor
  · intro opt
    by_contra bad
    obtain ⟨r, _, hr⟩ := strict_improvement h L bad same
    exact (opt _).not_gt hr
  · intro axes C
    have hz : loss A L B = 0 := by
      apply sum_eq_zero
      intro ω _
      rw [error, same, input, exact_on_axes h axes (x := L.value ∘ ω) (fun i => L.nonneg (ω i))]
      simp
    rw [hz]
    exact loss_nonneg A L C

abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The regular unit triangle of Example 2. -/
def triangle : Fin 3 → Plane :=
  ![!₂[0, 1], !₂[Real.sqrt 3 / 2, -1/2], !₂[-Real.sqrt 3 / 2, -1/2]]

theorem triangle_gram (i j : Fin 3) :
    ⟪triangle i, triangle j⟫ = if i = j then 1 else -(1/2 : ℝ) := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)
  fin_cases i <;> fin_cases j <;>
    rw [PiLp.inner_apply] <;>
    norm_num [triangle, Fin.sum_univ_two, Real.inner_apply] <;> nlinarith

theorem triangle_frame : Frame triangle := by
  constructor
  · intro i; rw [triangle_gram, if_pos rfl]
  · intro i j hij; norm_num [triangle_gram, hij]

theorem triangle_not_axes : ¬Axes triangle := by
  intro h
  rcases h 0 1 (by decide) with he | he
  · norm_num [triangle_gram] at he
  · have e := triangle_gram 0 1
    rw [he, inner_neg_left, triangle_gram] at e
    norm_num at e

def sparseBit (s : ℝ) (hs : 0 < s) (hs' : s < 1) : Law Bool where
  value b := if b then 1 else 0
  prob b := if b then 1-s else s
  nonneg b := by cases b <;> norm_num
  pos b := by cases b <;> simp [hs, hs']
  total := by simp
  zero := ⟨false, rfl⟩
  high := ⟨true, by norm_num⟩

def fairBit := sparseBit (1/2) (by norm_num) (by norm_num)

/-- n = nm = 3, np = 2, S = 1/2. Even after *any* reordering, the proposed
encoder admits a strictly better rival of the same width. -/
theorem cui_theorem1_counterexample (e : Equiv.Perm (Fin 3)) :
    (∀ i j, ⟪triangle i, triangle j⟫ = if i = j then 1 else -(1/2 : ℝ)) ∧
    (∑ ω : Fin 3 → Bool, mass fairBit ω) = 1 ∧
    (∃ r : ℝ, 1 < r ∧ loss triangle fairBit (fun j => r • triangle (e j)) <
      loss triangle fairBit (triangle ∘ e)) ∧ ¬Optimal triangle fairBit (triangle ∘ e) := by
  exact ⟨triangle_gram, mass_total _, strict_improvement triangle_frame fairBit triangle_not_axes
    (decode_reindex triangle e), mt (optimal_iff_axes triangle_frame fairBit
      (decode_reindex triangle e)).mp triangle_not_axes⟩

private def bits : Bool × Bool × Bool ≃ (Fin 3 → Bool) where
  toFun b := ![b.1,b.2.1,b.2.2]
  invFun x := (x 0,x 1,x 2)
  left_inv b := rfl
  right_inv x := by funext i; fin_cases i <;> rfl

private theorem scaled_error (t : ℝ) (ht : 0 ≤ t) (x : Fin 3 → ℝ) :
    error (fun j => Real.sqrt t • triangle j) (signal triangle x) =
      let c i := x i - t * max (∑ j, x j * (if j = i then (1 : ℝ) else -1/2)) 0
      ∑ i, ∑ j, c i * (c j * (if j = i then (1 : ℝ) else -1/2)) := by
  rw [error, scale_decode triangle _ (Real.sqrt_nonneg t), Real.sq_sqrt ht]
  let c := fun i => x i - t * code triangle (signal triangle x) i
  have e : signal triangle x - t • decode triangle (signal triangle x) = signal triangle c := by
    unfold decode signal c
    rw [smul_sum, ← sum_sub_distrib]
    simp only [signal, smul_smul, sub_smul]
  rw [e, ← real_inner_self_eq_norm_sq]
  simp only [c, signal, code, sum_inner, inner_sum, real_inner_smul_left,
    real_inner_smul_right, triangle_gram, neg_div]

private def Q (a b c : ℝ) := a^2 + b^2 + c^2 - a*b - a*c - b*c

private theorem quad (c : Fin 3 → ℝ) :
    (∑ i, ∑ j, c i * (c j * (if j = i then (1 : ℝ) else -1/2))) = Q (c 0) (c 1) (c 2) := by
  norm_num [Fin.sum_univ_three, Q,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide]
  ring

/-- Evaluate the population loss by summing over the eight possible inputs. -/
theorem triangle_scale_loss {t : ℝ} (ht : 0 ≤ t) :
    loss triangle fairBit (fun j => Real.sqrt t • triangle j) =
      3/8 * ((1-t)^2 + (1-t/2)^2) := by
  unfold loss
  rw [← bits.sum_comp]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, input, scaled_error t ht, quad]
  have val (b : Bool × Bool × Bool) : bits b = ![b.1,b.2.1,b.2.2] := rfl
  have third (a b c : Bool) : ![a,b,c] (2 : Fin 3) = c := rfl
  norm_num [val, third, fairBit, sparseBit, mass, Fin.prod_univ_three, Fin.sum_univ_three,
    show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (0 : Fin 3) ≠ 2 by decide]
  unfold Q
  ring

/-- A 20% reduction at the unique optimum on the positive scaling ray. -/
theorem triangle_optimal_scale :
    loss triangle fairBit triangle = 3/32 ∧
    loss triangle fairBit (fun j => Real.sqrt (6/5) • triangle j) = 3/40 ∧
    ∀ t : ℝ, 0 ≤ t → t ≠ 6/5 →
      3/40 < loss triangle fairBit (fun j => Real.sqrt t • triangle j) := by
  refine ⟨?_, ?_, ?_⟩
  · simpa using (show loss triangle fairBit (fun j => Real.sqrt 1 • triangle j) = 3/32 by
      rw [triangle_scale_loss (by norm_num)]; norm_num)
  · rw [triangle_scale_loss (by norm_num)]; norm_num
  · intro t ht hne
    rw [triangle_scale_loss ht]
    nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hne)]

end Frontier.SAE
