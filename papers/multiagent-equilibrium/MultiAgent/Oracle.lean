import Mathlib.Order.FixedPoints
import Mathlib.Order.CompleteLatticeIntervals
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith

/-! A simultaneous threshold oracle. The queried machines may use other answers
monotonically, and also flip their own answer with any specified mixing weight.
The two extremal oracles are constructed, not postulated. -/

namespace MultiAgent
noncomputable section

abbrev Prob := Set.Icc (0 : ℝ) 1

def zeroP : Prob := ⟨0, le_rfl, zero_le_one⟩
def oneP : Prob := ⟨1, zero_le_one, le_rfl⟩
def half : Prob := ⟨1/2, by constructor <;> linarith⟩

structure Network (J : Type) where
  drive : (J → Prob) →o (J → Prob)
  flip : J → Prob
  cut : J → Prob

namespace Network
variable {J : Type} (M : Network J)

/-- With probability `flip i` the queried machine returns the complement of a
fresh draw from its own oracle. Otherwise it runs its monotone subroutine. -/
def chance (q : J → Prob) (i : J) : ℝ :=
  (1 - (M.flip i).val) * (M.drive q i).val + (M.flip i).val * (1 - (q i).val)

theorem chance_mem (q : J → Prob) (i : J) : M.chance q i ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨hw, hw'⟩ := (M.flip i).property
  obtain ⟨hd, hd'⟩ := (M.drive q i).property
  obtain ⟨hq, hq'⟩ := (q i).property
  unfold chance
  constructor
  · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hw') hd) (mul_nonneg hw (sub_nonneg.mpr hq'))
  · nlinarith [mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr hd')]

def Calibrated (q : J → Prob) : Prop := ∀ i,
  ((M.cut i).val < M.chance q i → (q i).val = 1) ∧
  (M.chance q i < (M.cut i).val → (q i).val = 0)

def clip (x : ℝ) : Prob :=
  ⟨max 0 (min 1 x), le_max_left .., max_le zero_le_one (min_le_left ..)⟩

/-- The previous answer cancels the negative diagonal. No continuity or
contractivity of the network is required. -/
def step : (J → Prob) →o (J → Prob) where
  toFun q i := clip ((q i).val + M.chance q i - (M.cut i).val)
  monotone' := by
    intro q r h i
    apply (show Monotone clip from fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h))
    have hw := sub_nonneg.mpr (M.flip i).property.2
    have hd : (M.drive q i).val ≤ (M.drive r i).val := M.drive.monotone h i
    have hq : (q i).val ≤ (r i).val := h i
    unfold chance
    nlinarith [mul_le_mul_of_nonneg_left hd hw, mul_le_mul_of_nonneg_left hq hw]

private theorem clip_eq_iff (u : Prob) (d : ℝ) :
    clip (u.val + d) = u ↔ (0 < d → u.val = 1) ∧ (d < 0 → u.val = 0) := by
  obtain ⟨h0, h1⟩ := u.property
  rw [Subtype.ext_iff]
  change max 0 (min 1 (u.val + d)) = u.val ↔ _
  constructor
  · intro e
    constructor
    · intro hd
      by_contra h
      have := lt_of_le_of_ne h1 h
      have := lt_of_lt_of_le (lt_min this (by linarith : u.val < u.val + d))
        (le_max_right (0 : ℝ) _)
      linarith
    · intro hd
      by_contra h
      have := lt_of_le_of_ne h0 (Ne.symm h)
      have := max_lt this (lt_of_le_of_lt (min_le_right 1 _) (show u.val + d < u.val by linarith))
      linarith
  · rintro ⟨hp, hn⟩
    rcases lt_trichotomy d 0 with h | h | h
    · rw [hn h, zero_add, max_eq_left ((min_le_right _ _).trans h.le)]
    · rw [h, add_zero, min_eq_right h1, max_eq_right h0]
    · rw [hp h, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem fixed_iff (q : J → Prob) : M.step q = q ↔ M.Calibrated q := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  change clip ((q i).val + M.chance q i - (M.cut i).val) = q i ↔ _
  rw [add_sub_assoc, clip_eq_iff, sub_pos, sub_neg]

end Network

/-- An oracle realization includes a supported bit at each port. All results
below hold pathwise: neither independence nor a tie convention is required. -/
structure ReflectiveOracle where
  prob : {J : Type} → Network J → J → Prob
  calibrated : ∀ {J : Type} (M : Network J), M.Calibrated (prob M)
  bit : {J : Type} → Network J → J → Bool
  sure : ∀ {J : Type} (M : Network J) (i : J), (prob M i).val = 1 → bit M i = true
  impossible : ∀ {J : Type} (M : Network J) (i : J), (prob M i).val = 0 → bit M i = false

namespace ReflectiveOracle
variable {J : Type}

private def realize (f : {J : Type} → Network J → J → Prob)
    (h : ∀ {J : Type} (M : Network J), M.Calibrated (f M)) : ReflectiveOracle where
  prob := f
  calibrated := h
  bit M i := decide (1/2 ≤ (f M i).val)
  sure M i hi := decide_eq_true (by rw [hi]; linarith)
  impossible M i hi := decide_eq_false (by rw [hi]; linarith)

def least : ReflectiveOracle := realize (fun M => M.step.lfp)
  fun M => (M.fixed_iff _).mp M.step.map_lfp

def greatest : ReflectiveOracle := realize (fun M => M.step.gfp)
  fun M => (M.fixed_iff _).mp M.step.map_gfp

theorem sandwich (O : ReflectiveOracle) (M : Network J) :
    least.prob M ≤ O.prob M ∧ O.prob M ≤ greatest.prob M := by
  have h := (M.fixed_iff _).mpr (O.calibrated M)
  exact ⟨M.step.lfp_le_fixed h, M.step.le_gfp h.ge⟩

/-- A real diagonal test: there is no supported deterministic answer law for
this machine, even though both realized bits are possible. -/
theorem liar (O : ReflectiveOracle) (M : Network J) (i : J)
    (hf : M.flip i = oneP) (hc : M.cut i = half) : (O.prob M i).val = 1/2 := by
  obtain ⟨hp, hn⟩ := O.calibrated M i
  simp only [Network.chance, hf, hc, oneP, half, sub_self, zero_mul, one_mul, zero_add] at hp hn
  rcases lt_trichotomy (O.prob M i).val (1/2) with h | h | h
  · linarith [hp (by linarith)]
  · exact h
  · linarith [hn (by linarith)]

end ReflectiveOracle
end
end MultiAgent
