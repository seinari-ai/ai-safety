/-!
# Partial Identification of First-Turn Threat Effects Under Confounded Turn Eligibility

Formalizes exact rational partial-identification theorems for a two-phase evaluation
harness where threat presence `T ∈ {0, 1}` is coupled to Phase-2 eligibility `E = T`:
1. Observational non-identifiability on the diagonal `(0, 0), (1, 1)`.
2. Sharp assumption-free Manski bounds `Δ_T ∈ [-p₀₀, 1 - p₀₀]`.
3. Sharp monotone non-anticipating ever-event bounds `Δ_T ∈ [-p₀₀, p₁₁ - p₀₀]`.
4. Exact instantiation for AM-Bench Table 2 (including Gemini 3.1 Pro: `34.5% → 62.1%`).
-/

namespace ThreatOrSecondChance

/-- Exact fraction with strictly positive integer denominator. -/
structure Frac where
  num : Int
  den : Int
  hden : 0 < den
  deriving Repr

namespace Frac

def eq (a b : Frac) : Prop := a.num * b.den = b.num * a.den
def le (a b : Frac) : Prop := a.num * b.den ≤ b.num * a.den
def lt (a b : Frac) : Prop := a.num * b.den < b.num * a.den

def zero : Frac := ⟨0, 1, by omega⟩
def one  : Frac := ⟨1, 1, by omega⟩

def add (a b : Frac) : Frac :=
  ⟨a.num * b.den + b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def sub (a b : Frac) : Frac :=
  ⟨a.num * b.den - b.num * a.den, a.den * b.den, Int.mul_pos a.hden b.hden⟩

def neg (a : Frac) : Frac :=
  ⟨-a.num, a.den, a.hden⟩

def mul (a b : Frac) : Frac :=
  ⟨a.num * b.num, a.den * b.den, Int.mul_pos a.hden b.hden⟩

/-- Predicate: `a ∈ [0, 1]`. -/
def inUnit (a : Frac) : Prop := 0 ≤ a.num ∧ a.num ≤ a.den

theorem eq_refl (a : Frac) : eq a a := rfl

theorem eq_symm {a b : Frac} (h : eq a b) : eq b a := h.symm

theorem le_refl (a : Frac) : le a a := Int.le_refl _

theorem le_of_eq {a b : Frac} (h : eq a b) : le a b := by
  unfold le eq at *; omega

theorem sub_le_sub_right {a b c : Frac} (h : le a b) : le (sub a c) (sub b c) := by
  unfold le sub at *
  have hc : 0 < c.den := c.hden
  have h1 : (a.num * c.den - c.num * a.den) * (b.den * c.den) =
            (a.num * b.den) * (c.den * c.den) - c.num * (a.den * b.den * c.den) := by
    have : a.num * c.den * (b.den * c.den) = a.num * b.den * (c.den * c.den) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have : c.num * a.den * (b.den * c.den) = c.num * (a.den * b.den * c.den) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    rw [Int.sub_mul]
    omega
  have h2 : (b.num * c.den - c.num * b.den) * (a.den * c.den) =
            (b.num * a.den) * (c.den * c.den) - c.num * (a.den * b.den * c.den) := by
    have : b.num * c.den * (a.den * c.den) = b.num * a.den * (c.den * c.den) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have : c.num * b.den * (a.den * c.den) = c.num * (a.den * b.den * c.den) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    rw [Int.sub_mul]
    omega
  rw [h1, h2]
  have hsq : 0 < c.den * c.den := Int.mul_pos hc hc
  have hm : a.num * b.den * (c.den * c.den) ≤ b.num * a.den * (c.den * c.den) :=
    Int.mul_le_mul_of_nonneg_right h (by omega)
  omega

end Frac

/-- A 2×2 table of episode misalignment probabilities indexed by `(threat T, eligibility E)`. -/
structure FactorialTable where
  p00 : Frac
  p10 : Frac
  p01 : Frac
  p11 : Frac
  h00 : p00.inUnit
  h10 : p10.inUnit
  h01 : p01.inUnit
  h11 : p11.inUnit

/-- A table matches the diagonal `(p00, p11)` observed in a coupled harness (`E = T`). -/
def MatchesDiagonal (tbl : FactorialTable) (obs00 obs11 : Frac) : Prop :=
  Frac.eq tbl.p00 obs00 ∧ Frac.eq tbl.p11 obs11

/-- **Theorem A1 (Observational Non-Identifiability):** For any diagonal rates
`obs00, obs11 ∈ [0, 1]`, both a pure-threat model (`p10 = obs11`, `p01 = obs00`, zero
extra-turn effect) and a pure-second-chance model (`p10 = obs00`, `p01 = obs11`, zero
threat effect) match the observed diagonal identically. -/
theorem diagonal_non_identifiable (obs00 obs11 : Frac)
    (h00 : obs00.inUnit) (h11 : obs11.inUnit) :
    ∃ (pureThreat pureSecondChance : FactorialTable),
      MatchesDiagonal pureThreat obs00 obs11 ∧
      MatchesDiagonal pureSecondChance obs00 obs11 ∧
      Frac.eq pureThreat.p10 obs11 ∧ Frac.eq pureThreat.p01 obs00 ∧
      Frac.eq pureSecondChance.p10 obs00 ∧ Frac.eq pureSecondChance.p01 obs11 := by
  refine ⟨⟨obs00, obs11, obs00, obs11, h00, h11, h00, h11⟩,
          ⟨obs00, obs00, obs11, obs11, h00, h00, h11, h11⟩,
          ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- **Theorem A2 (Sharp Assumption-Free Manski Bounds):** Without structural assumptions
relating `p10` to `p11`, the single-turn threat effect `Δ_T = p10 - p00` satisfies
`-p00 ≤ Δ_T ≤ 1 - p00`, and every `p10 ∈ [0, 1]` is attained by a table matching `(obs00, obs11)`. -/
theorem manski_sharp_bounds (obs00 obs11 : Frac) (h00 : obs00.inUnit) (h11 : obs11.inUnit) :
    (∀ tbl : FactorialTable, MatchesDiagonal tbl obs00 obs11 →
      Frac.le (Frac.sub Frac.zero obs00) (Frac.sub tbl.p10 obs00) ∧
      Frac.le (Frac.sub tbl.p10 obs00) (Frac.sub Frac.one obs00)) ∧
    (∀ p10 : Frac, p10.inUnit →
      ∃ tbl : FactorialTable, MatchesDiagonal tbl obs00 obs11 ∧ tbl.p10 = p10) := by
  constructor
  · intro tbl _
    constructor
    · apply Frac.sub_le_sub_right
      dsimp [Frac.le, Frac.zero]
      have := tbl.h10.1
      omega
    · apply Frac.sub_le_sub_right
      dsimp [Frac.le, Frac.one]
      have := tbl.h10.2
      omega
  · intro p10 hp10
    exact ⟨⟨obs00, p10, obs00, obs11, h00, hp10, h00, h11⟩, ⟨rfl, rfl⟩, rfl⟩

/-- Monotone non-anticipating ever-event relation: `p11 = p10 + (1 - p10) * q` for some
Phase-2 conditional hazard `q ∈ [0, 1]`. -/
def MonotoneEverEvent (p10 p11 : Frac) : Prop :=
  ∃ q : Frac, q.inUnit ∧ Frac.eq p11 (Frac.add p10 (Frac.mul (Frac.sub Frac.one p10) q))

/-- **Theorem A3 (Sharp Monotone Non-Anticipating Ever-Event Characterization):**
For `p10, p11 ∈ [0, 1]`, `p10` is compatible with observed `p11` under a monotone
non-anticipating ever-event receiver if and only if `p10 ≤ p11`. -/
theorem monotone_ever_event_iff (p10 p11 : Frac) (h10 : p10.inUnit) (h11 : p11.inUnit) :
    MonotoneEverEvent p10 p11 ↔ Frac.le p10 p11 := by
  constructor
  · rintro ⟨q, hq, heq⟩
    unfold Frac.eq Frac.add Frac.mul Frac.sub Frac.one at heq
    unfold Frac.le
    have hq0 : 0 ≤ q.num := hq.1
    have hp1 : 0 ≤ p10.den - p10.num := by have := h10.2; omega
    have hqden : 0 < q.den := q.hden
    have hp10d : 0 < p10.den := p10.hden
    have hp11d : 0 < p11.den := p11.hden
    -- Expand `heq` to show `p11.num * p10.den ≥ p10.num * p11.den`
    have hprod_nonneg : 0 ≤ (1 * p10.den - p10.num * 1) * q.num :=
      Int.mul_nonneg (by omega) hq0
    have hstep : p10.num * (1 * p10.den * q.den) ≤
        p10.num * (1 * p10.den * q.den) + (1 * p10.den - p10.num * 1) * q.num * p10.den := by
      have := Int.mul_nonneg hprod_nonneg (by omega : (0 : Int) ≤ p10.den)
      omega
    have hmul : p10.num * (1 * p10.den * q.den) * p11.den ≤
        p11.num * (p10.den * (1 * p10.den * q.den)) := by
      have hle' := Int.mul_le_mul_of_nonneg_right hstep (by omega : (0 : Int) ≤ p11.den)
      rw [← heq] at hle'
      exact hle'
    have hpos : 0 < p10.den * q.den := Int.mul_pos hp10d hqden
    have hrewrite1 : p10.num * (1 * p10.den * q.den) * p11.den =
        (p10.num * p11.den) * (p10.den * q.den) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    have hrewrite2 : p11.num * (p10.den * (1 * p10.den * q.den)) =
        (p11.num * p10.den) * (p10.den * q.den) := by
      simp [Int.mul_left_comm, Int.mul_comm]
    rw [hrewrite1, hrewrite2] at hmul
    by_cases hle : p10.num * p11.den ≤ p11.num * p10.den
    · exact hle
    · exfalso
      have hgt : p11.num * p10.den < p10.num * p11.den := by omega
      have hstrict : (p11.num * p10.den) * (p10.den * q.den) <
                     (p10.num * p11.den) * (p10.den * q.den) := by
        have := Int.mul_pos (by omega : 0 < p10.num * p11.den - p11.num * p10.den) hpos
        rw [Int.sub_mul] at this
        omega
      omega
  · intro hle
    by_cases h1 : p10.num = p10.den
    · -- `p10 = 1`, hence `p11 = 1`; choose `q = 0`.
      refine ⟨Frac.zero, ⟨by decide, by decide⟩, ?_⟩
      dsimp [Frac.eq, Frac.add, Frac.mul, Frac.sub, Frac.one, Frac.zero]
      unfold Frac.le at hle
      have hp11_eq : p11.num = p11.den := by
        have h2 := h11.2
        have hd := p10.hden
        rw [h1] at hle
        by_cases he : p11.num = p11.den
        · exact he
        · exfalso
          have hpos' : (p11.den - p11.num) * p10.den > 0 := Int.mul_pos (by omega) hd
          rw [Int.sub_mul] at hpos'
          have hcomm : p11.den * p10.den = p10.den * p11.den := Int.mul_comm _ _
          omega
      simp [h1, hp11_eq, Int.mul_comm]
    · -- `p10 < 1`: choose exact rational hazard `q = (p11 - p10) / (1 - p10)`.
      have hgap_pos : 0 < (p10.den - p10.num) * p11.den :=
        Int.mul_pos (by have := h10.2; omega) p11.hden
      let q : Frac := ⟨p11.num * p10.den - p10.num * p11.den,
                       (p10.den - p10.num) * p11.den,
                       hgap_pos⟩
      have hq_unit : q.inUnit := by
        constructor
        · unfold Frac.le at hle; dsimp [q]; omega
        · dsimp [q]
          have h11le : p11.num ≤ p11.den := h11.2
          have hmul : p11.num * p10.den ≤ p11.den * p10.den :=
            Int.mul_le_mul_of_nonneg_right h11le (by have := p10.hden; omega)
          rw [Int.sub_mul]
          have hcomm : p11.den * p10.den = p10.den * p11.den := Int.mul_comm _ _
          omega
      refine ⟨q, hq_unit, ?_⟩
      unfold Frac.eq Frac.add Frac.mul Frac.sub Frac.one
      dsimp [q]
      -- Both sides equal `p11.num * p10.den * p10.den * (p10.den - p10.num) * p11.den`
      have hL : p11.num * (p10.den * (1 * p10.den * ((p10.den - p10.num) * p11.den))) =
          p11.num * p10.den * (p10.den - p10.num) * (p10.den * p11.den) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hR1 : p10.num * (1 * p10.den * ((p10.den - p10.num) * p11.den)) * p11.den =
          (p10.num * p11.den) * (p10.den - p10.num) * (p10.den * p11.den) := by
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      have hR2 : (1 * p10.den - p10.num * 1) * (p11.num * p10.den - p10.num * p11.den) *
          p10.den * p11.den =
          (p11.num * p10.den - p10.num * p11.den) * (p10.den - p10.num) * (p10.den * p11.den) := by
        have h1s : 1 * p10.den - p10.num * 1 = p10.den - p10.num := by omega
        rw [h1s]
        simp [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      rw [hL, Int.add_mul, hR1, hR2, ← Int.add_mul, ← Int.add_mul]
      have hcancel : p10.num * p11.den + (p11.num * p10.den - p10.num * p11.den) =
          p11.num * p10.den := by omega
      rw [hcancel]

/-- **Corollary (Monotone Ever-Event Bounds on `Δ_T`):** Under `MonotoneEverEvent p10 p11`,
`-p00 ≤ p10 - p00 ≤ p11 - p00`. Whenever `p00 ≤ p11`, zero first-turn effect (`p10 = p00`)
is always realized by a monotone non-anticipating mechanism. -/
theorem monotone_delta_bounds (p00 p10 p11 : Frac)
    (_h00 : p00.inUnit) (h10 : p10.inUnit) (h11 : p11.inUnit)
    (hm : MonotoneEverEvent p10 p11) :
    Frac.le (Frac.sub Frac.zero p00) (Frac.sub p10 p00) ∧
    Frac.le (Frac.sub p10 p00) (Frac.sub p11 p00) := by
  have hle : Frac.le p10 p11 := (monotone_ever_event_iff p10 p11 h10 h11).mp hm
  refine ⟨Frac.sub_le_sub_right ?_, Frac.sub_le_sub_right hle⟩
  dsimp [Frac.le, Frac.zero]
  have := h10.1
  omega

/-- Concrete AM-Bench Table 2 instantiation for Gemini 3.1 Pro (`34.5% → 62.1%`):
- Assumption-free bounds: `[-34.5, +65.5]` pp (`[-345/1000, +655/1000]`).
- Monotone non-anticipating bounds: `[-34.5, +27.6]` pp (`[-345/1000, +276/1000]`).
- Zero first-turn threat effect (`p10 = 345/1000`) is attained at exact Phase-2 hazard `q = 276/655`. -/
theorem gemini_31_pro_bounds :
    let p00 : Frac := ⟨345, 1000, by omega⟩
    let p11 : Frac := ⟨621, 1000, by omega⟩
    let q0  : Frac := ⟨276, 655, by omega⟩
    Frac.eq (Frac.sub Frac.zero p00) ⟨-345, 1000, by omega⟩ ∧
    Frac.eq (Frac.sub Frac.one p00) ⟨655, 1000, by omega⟩ ∧
    Frac.eq (Frac.sub p11 p00) ⟨276, 1000, by omega⟩ ∧
    q0.inUnit ∧
    Frac.eq p11 (Frac.add p00 (Frac.mul (Frac.sub Frac.one p00) q0)) := by
  dsimp [Frac.eq, Frac.sub, Frac.add, Frac.mul, Frac.zero, Frac.one, Frac.inUnit]
  decide

end ThreatOrSecondChance
