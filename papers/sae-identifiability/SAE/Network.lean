import SAE.Population

/-! A directed permutation graph, 64 distinct joint strengths on every edge,
a shared affine JumpReLU and an unrestricted learned decoder intercept. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.Graph
abbrev R := Fin 64
abbrev Row (I : Type*) := I × Option R
abbrev Edge (I : Type*) := I × R
abbrev low : ℝ := 1 / 10^14
abbrev high : ℝ := 4 / 25

variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure Law (I E : Type*) [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  D : I → E
  L : I → E
  next : Equiv.Perm I
  diff : ∀ i, next i ≠ i
  size : 128 ≤ Fintype.card I
  diag : ∀ i, ⟪L i, D i⟫_ℝ = 1
  off : ∀ i j, i ≠ j → ⟪L i, D j⟫_ℝ = 0
  atom : ∀ i, ‖D i‖ ≤ 101/100
  dual : ∀ i, ‖L i‖ ≤ 101/100
  b : I → Option R → ℝ
  zero : ∀ i, b i none = 0
  range : ∀ i r, 99/1000 ≤ b i (some r) ∧ b i (some r) ≤ 101/1000
  sep : ∀ i r s, r ≠ s → 1/100000 ≤ |b i r - b i s|

structure Net (J E : Type*) where
  U : J → E
  c : E
  W : J → E
  bias : J → ℝ
  threshold : J → ℝ
  nn : ∀ j, 0 ≤ threshold j

variable (P : Law I E) (F : Net J E)
def Law.x (a : Row I) := P.D a.1 + P.b a.1 a.2 • P.D (P.next a.1)
def Law.y (e : Edge I) := P.x (e.1, some e.2)
@[simp] theorem Law.anchor (i : I) : P.x (i, none) = P.D i := by simp [x, P.zero]

def Net.z (x : E) (j : J) := jump (F.threshold j) (⟪F.W j, x⟫_ℝ + F.bias j)
def Net.n (x : E) := (support (F.z x)).card
def Net.out (x : E) := decode F.U (F.z x)
def Net.err (x : E) := energy (x - F.c - F.out x)
def Net.cost (l : ℝ) (x : E) := F.err x + l * F.n x

def total (f : E → ℝ) := (32 * (Fintype.card I : ℝ)) * f 0 +
  (∑ a : Row I, f (P.x a)) + ∑ i, f (P.D i)

def risk (l : ℝ) := total P (F.cost l)

theorem rows (f : E → ℝ) : (∑ a : Row I, f (P.x a)) =
    (∑ i, f (P.D i)) + ∑ e : Edge I, f (P.y e) := by
  simp only [Fintype.sum_prod_type, Fintype.sum_option, P.anchor, sum_add_distrib, Law.y]

theorem expand (f : E → ℝ) : total P f = 32 * (Fintype.card I : ℝ) * f 0 +
    2 * (∑ i, f (P.D i)) + ∑ e : Edge I, f (P.y e) := by rw [total, rows]; ring

include P in
theorem Law.m : (128 : ℝ) ≤ Fintype.card I := by exact_mod_cast P.size

theorem Law.bound (i : I) (r : Option R) : 0 ≤ P.b i r ∧ P.b i r ≤ 101/1000 := by
  cases r with
  | none => rw [P.zero]; norm_num
  | some r => exact ⟨by linarith [(P.range i r).1], (P.range i r).2⟩

@[simp] theorem Law.main (a : Row I) : ⟪P.L a.1, P.x a⟫_ℝ = 1 := by
  simp [x, inner_add_right, real_inner_smul_right, P.diag, P.off _ _ (P.diff _).symm]
@[simp] theorem Law.minor (a : Row I) : ⟪P.L (P.next a.1), P.x a⟫_ℝ = P.b a.1 a.2 := by
  simp [x, inner_add_right, real_inner_smul_right, P.diag, P.off _ _ (P.diff _)]
theorem Law.miss (a : Row I) (j : I) (h : j ≠ a.1) (k : j ≠ P.next a.1) :
    ⟪P.L j, P.x a⟫_ℝ = 0 := by simp [x, inner_add_right, real_inner_smul_right, P.off _ _ h, P.off _ _ k]
theorem Law.other (a : Row I) (j : I) (h : j ≠ a.1) : ⟪P.L j, P.x a⟫_ℝ ≤ 101/1000 := by
  by_cases k : j = P.next a.1
  · rw [k, P.minor]; exact (P.bound ..).2
  · rw [P.miss _ _ h k]; norm_num

theorem Law.read (v : E) (i : I) : |⟪P.L i, v⟫_ℝ| ^ 2 ≤ (101/100)^2 * energy v := by
  rw [energy, real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) ((abs_real_inner_le_norm ..).trans
    (mul_le_mul_of_nonneg_right (P.dual i) (norm_nonneg _))) 2

namespace Net
theorem nonneg (x : E) : 0 ≤ F.err x := energy_nn _
theorem price {l : ℝ} (h : 0 ≤ l) (x : E) : 0 ≤ F.cost l x :=
  add_nonneg (F.nonneg _) (by positivity)
theorem blank {x : E} (h : F.n x = 0) : F.out x = 0 := decode_empty _ h

theorem hot {x : E} (h : F.n x = 1) : ∃ j, support (F.z x) = {j} ∧ 0 < F.z x j ∧
    F.out x = F.z x j • F.U j := by
  obtain ⟨j,hj⟩ := card_eq_one.mp h
  refine ⟨j,hj,?_,decode_single _ hj⟩
  have hz := mem_support.mp (show j ∈ support (F.z x) by simp [hj])
  unfold z jump at hz ⊢; split <;> rename_i hs
  · exact (F.nn j).trans_lt hs
  · simp [hs] at hz

theorem readErr (x : E) (i : I) :
    (⟪P.L i,x⟫_ℝ - ⟪P.L i,F.c⟫_ℝ - ⟪P.L i,F.out x⟫_ℝ)^2 ≤ (101/100)^2 * F.err x := by
  simpa only [inner_sub_right, sq_abs, err] using P.read (x - F.c - F.out x) i
end Net

/-- A single family realizes both benchmarks. At the higher gate the
secondary coordinate comes from the column even on the primary alone. -/
def bench (a t : ℝ) (ht : 0 ≤ t) : Net I E where
  U i := P.D i + a • P.D (P.next i)
  c := 0
  W := P.L
  bias _ := 0
  threshold _ := t
  nn _ := ht

theorem bench_code [DecidableEq I] (a t : ℝ) (ht : 0 ≤ t) (hu : t < 1) (r : Row I) (j : I) :
    let b := P.b r.1 r.2
    (bench P a t ht).z (P.x r) j = if j = r.1 then 1 else
      if j = P.next r.1 then (if t < b then b else 0) else 0 := by
  simp only [Net.z, bench, add_zero, jump]
  by_cases e : j = r.1
  · rw [if_pos e, e, P.main, if_pos hu]
  rw [if_neg e]; by_cases k : j = P.next r.1
  · rw [if_pos k, k, P.minor]
  · rw [if_neg k, P.miss r _ e k, if_neg (not_lt.mpr ht)]

theorem bench_row (a t : ℝ) (ht : 0 ≤ t) (hu : t < 1) (r : Row I) :
    let F := bench P a t ht
    let b := P.b r.1 r.2
    F.out (P.x r) = F.U r.1 + (if t < b then b else 0) • F.U (P.next r.1) ∧
    F.n (P.x r) = if t < b then 2 else 1 := by
  classical
  let G := bench P a t ht
  have hz := bench_code P a t ht hu r
  have hs : support (G.z (P.x r)) = if t < P.b r.1 r.2 then {r.1,P.next r.1} else {r.1} := by
    ext j; rw [mem_support, hz]; by_cases he : t < P.b r.1 r.2
    · have hne := (ht.trans_lt he).ne'
      by_cases h : j = r.1 <;> simp [he, h, hne]
    · simp [he]
  change G.out _ = _ ∧ G.n _ = _
  rw [Net.out, Net.n, decode, ← sum_support (G.z (P.x r)) _ (by intro i hi; simp [hi]), hs]
  by_cases he : t < P.b r.1 r.2
  · simp [he, sum_pair (P.diff _).symm, G, hz, P.diff, Ne.symm (P.diff _)]
  · simp [he, G, hz]

theorem bench_costs (a t l : ℝ) (ht : 0 ≤ t) (hu : t < 1) :
    (bench P a t ht).cost l 0 = 0 ∧ ∀ i, (bench P a t ht).cost l (P.D i) =
      a^2 * energy (P.D (P.next i)) + l := by
  constructor
  · have hz : (bench P a t ht).z 0 = fun _ => 0 := by
      ext; simp [Net.z, bench, jump, not_lt.mpr ht]
    simp only [Net.cost, Net.err, Net.n, Net.out, hz]; simp [support, decode, bench]
  · intro i
    have h := bench_row P a t ht hu (i,none)
    simp only [Law.anchor, P.zero, if_neg (not_lt.mpr ht), zero_smul, add_zero] at h
    rw [Net.cost, Net.err, h.1, h.2]
    simp [bench, sub_add_cancel_left, energy, norm_smul, mul_pow]

theorem planted (l : ℝ) : risk P (bench P 0 0 le_rfl) l = 130 * Fintype.card I * l := by
  have h := bench_costs P 0 0 l le_rfl (by norm_num)
  have hy (e : Edge I) : (bench P 0 0 le_rfl).cost l (P.y e) = 2*l := by
    have g := bench_row P 0 0 le_rfl (by norm_num) (e.1,some e.2)
    have hp : 0 < P.b e.1 (some e.2) := by linarith [(P.range e.1 e.2).1]
    simp only [if_pos hp] at g
    rw [Law.y, Net.cost, Net.err, g.1, g.2]; simp [Law.x, bench]; ring
  rw [risk, expand]; simp [h.1, h.2, hy, Edge]; ring

/-- Matched control: adding the secondary changes neither the full code nor
its decoded secondary reading. This holds for every decoder mixture `a`. -/
theorem matchedNegative (a : ℝ) (e : Edge I) :
    let G := bench P a (1/2) (by norm_num)
    let probe := fun x => ⟪P.L (P.next e.1), G.c + G.out x⟫_ℝ
    G.z (P.y e) = G.z (P.D e.1) ∧ probe (P.y e) = a ∧ probe (P.D e.1) = a := by
  classical
  let G := bench P a (1/2) (by norm_num)
  have h : ¬ 1/2 < P.b e.1 (some e.2) := by linarith [(P.range e.1 e.2).2]
  have eq : G.z (P.y e) = G.z (P.D e.1) := by
    funext j
    rw [← P.anchor e.1, Law.y, bench_code P _ _ _ (by norm_num), bench_code P _ _ _ (by norm_num)]
    simp only [P.zero, if_neg h, if_neg (show ¬ (1:ℝ)/2 < 0 by norm_num), ite_self]
  have g := bench_row P a (1/2) (by norm_num) (by norm_num) (e.1,none)
  simp only [P.anchor,P.zero,if_neg (show ¬ (1:ℝ)/2 < 0 by norm_num),zero_smul,add_zero] at g
  have out : G.out (P.y e) = G.out (P.D e.1) := by rw [Net.out, eq]; rfl
  refine ⟨eq,?_⟩
  unfold G at out
  simp only [out, g.1, and_self]
  simp [bench, inner_add_right, real_inner_smul_right, P.off _ _ (P.diff _), P.diag]

theorem rotated : risk P (bench P (1/10) (1/2) (by norm_num)) high ≤
    (66 * high + 21/1000) * Fintype.card I := by
  have h := bench_costs P (1/10) (1/2) high (by norm_num) (by norm_num)
  let G := bench P (1/10) (1/2) (by norm_num)
  have ha (i : I) : G.cost high (P.D i) ≤ high + (1/10)^2*(101/100)^2 := by
    unfold G; rw [h.2, energy, real_inner_self_eq_norm_sq, add_comm]; gcongr; exact P.atom _
  have hy (e : Edge I) : G.cost high (P.y e) ≤ high + (1/1000)^2*(101/100)^2 := by
    have g := bench_row P (1/10) (1/2) (by norm_num) (by norm_num) (e.1,some e.2)
    have hp : ¬ 1/2 < P.b e.1 (some e.2) := by linarith [(P.range e.1 e.2).2]
    simp only [if_neg hp, zero_smul, add_zero] at g
    unfold G; rw [Law.y, Net.cost, Net.err, g.1, g.2]
    simp only [Law.x, bench, sub_zero, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, mul_pow,
      energy, real_inner_self_eq_norm_sq, Nat.cast_one, mul_one]
    rw [add_comm]
    gcongr
    · exact abs_le.mpr (by constructor <;> linarith [(P.range e.1 e.2).1,(P.range e.1 e.2).2])
    · exact P.atom _
  have u := sum_le_sum (s := univ) (fun i _ => ha i)
  have v := sum_le_sum (s := univ) (fun i _ => hy i)
  simp [Edge,G] at u v
  rw [risk, expand, h.1]
  linarith only [u,v,P.m]

end SAE.Graph
