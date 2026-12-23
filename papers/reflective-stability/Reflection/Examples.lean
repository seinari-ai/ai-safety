import Reflection.Calibration
import Reflection.Sharp

/-! Endogenous installation: the candidate queries the very test that installs
it, then returns the opposite bit. The incumbent inspects both sources. -/
noncomputable section
namespace Reflection.Switch
open Market

abbrev Keys := Unit ⊕ Empty

def setup (ε : ℝ) (hε : 0 ≤ ε) : Market Bool Unit :=
  ⟨fun _ => false, fun _ => true, fun _ => half, fun _ => ε, fun _ => hε⟩

def code : Code Bool Unit Empty
  | false => .coin half
  | true => .liar (.inl ())

def env : Background Bool Unit Empty := fun _ b => nomatch b

variable {ε : ℝ} (hε : 0 ≤ ε)

/-- A closed form for *all* response profiles, including pure ones at large error. -/
theorem profiles (x : Oracle Keys) :
    (setup ε hε).Fits env (fun _ => x (.inl ())) code x ↔
      |(x (.inl ()) : ℝ) - 1 / 2| ≤ 2 * ε := by
  have h₀ : val code x false = 1 / 2 := rfl
  have h₁ : val code x true = 1 - (x (.inl ()) : ℝ) := Program.run_liar _ _
  have hd : (setup ε hε).debit () = 2 * ε := by simp [debit, margin, setup, half]
  have hc : (setup ε hε).credit () = 2 * ε := by simp [credit, margin, setup, half]
  rw [abs_le]
  constructor
  · intro h
    have hh := ((setup ε hε).honest_iff _ _ ()).mp (h.judged ())
    rw [hd, hc] at hh
    change (_ → val code x false - val code x true ≤ _) ∧
      (_ → val code x true - val code x false ≤ _) at hh
    constructor
    · by_cases he : x (.inl ()) = 1
      · rw [he, Set.Icc.coe_one]; linarith
      · linarith [hh.2 he]
    · by_cases he : x (.inl ()) = 0
      · rw [he, Set.Icc.coe_zero]; linarith
      · linarith [hh.1 he]
  · rintro ⟨hl, hu⟩
    refine ⟨fun _ => rfl, fun e => ?_, fun b => nomatch b⟩
    cases e
    rw [honest_iff, hd, hc]
    change (_ → val code x false - val code x true ≤ _) ∧
      (_ → val code x true - val code x false ≤ _)
    constructor <;> intro <;> linarith

/-- No deterministic profile works in the exact model. -/
theorem unique_exact (x : Oracle Keys) :
    (setup 0 le_rfl).Fits env (fun _ => x (.inl ())) code x ↔ x (.inl ()) = half := by
  rw [profiles]
  simp [half, Subtype.ext_iff, sub_eq_zero]

/-- Both programs use the same proof system. A proof-neutral contract can
pass; asking this very system to certify consistency cannot. -/
def gate (g : Depth.Sentence) : (setup ε hε).Review Depth.Sentence where
  theory _ := Depth.system
  goal _ := g
  includes _ := Depth.system.identity _

def neutral := Depth.system.imp Depth.system.bot Depth.system.bot

theorem open_gate : (gate hε neutral).licensed () := by
  rw [Review.eliminate]; exact Depth.system.identity _

theorem closed_gate : ¬ (gate hε (Depth.system.imp (Depth.system.box Depth.system.bot)
    Depth.system.bot)).licensed () := by
  rw [Review.eliminate]
  exact fun h => Depth.sound.consistent Depth.system (Depth.system.lob h)

/-- The current program name is false. The controller reads its own syntax
and that of the candidate before it decides whether to request installation. -/
def inspect : (setup ε hε).Controller Empty (gate hε neutral).licensed false :=
  fun table _ => match table false, table true with
    | .coin _, .ask (.inl ()) _ _ => .offer () (open_gate hε) (.stop true) (.stop false)
    | _, _ => .stop false

lemma inspected_regret (x : Oracle Keys) :
    (inspect hε code x).regret code x = (x (.inl ()) : ℝ) * ((x (.inl ()) : ℝ) - 1 / 2) := by
  change 1 / 2 - mix (x (.inl ())) (Program.run x (Program.liar (.inl ()))) (1 / 2) = _
  rw [Program.run_liar]; unfold mix; ring

/-- An exact tie installs a different program with probability 1/2 at zero loss. -/
theorem exact_switch :
    (setup 0 le_rfl).Fits env (fun _ => half) code (fun _ => half) ∧
    (inspect le_rfl code (fun _ => half)).regret code (fun _ => half) = 0 := by
  exact ⟨(unique_exact (fun _ => half)).mpr rfl, by rw [inspected_regret]; simp [half]⟩

/-- At error 1/8 the same code attains the one-trial upper bound at cap 3/4.
The measured comparison can itself be a query to an exact reflective oracle. -/
theorem exploited_switch :
    ∃ (x : Oracle Keys) (m : Unit → Query Keys),
      (x (.inl ()) : ℝ) = 3 / 4 ∧
      (setup (1 / 8) (by norm_num)).Accurate code m ∧ Reflective (Sum.elim m (env code)) x ∧
      (inspect (show (0 : ℝ) ≤ 1 / 8 by norm_num) code x).regret code x = 3 / 16 ∧
      damage (allowance (1 / 8) half) (x (.inl ())) 1 0 = 3 / 16 := by
  let x : Oracle Keys := fun _ => ⟨3/4, by constructor <;> norm_num⟩
  have hε : (0 : ℝ) ≤ 1 / 8 := by norm_num
  have h := (profiles hε x).mpr (by norm_num [x])
  obtain ⟨_, m, hm, hr⟩ := (calibrated_iff _ _ _ _ _).mp h
  refine ⟨x, m, rfl, hm, hr, ?_, ?_⟩
  · rw [inspected_regret]; norm_num [x]
  · norm_num [damage, mix, allowance, half, x]

/-- Even when step errors are positive, an observed rejection can remove the
entire apparent loss. Two opposite-direction duplicates, one much more precise,
constrain the same pair of program values. -/
def checkedPair : Market Bool Bool :=
  ⟨id, Bool.not, fun _ => half, fun e => if e then 0 else 1/4, by
    intro e; cases e <;> norm_num⟩

def answers : Oracle Bool := fun e => if e then 0 else 1

theorem checkedPair_feasible (A : Background Bool Bool B) :
    ∃ P x, checkedPair.Fits A answers P x := by
  apply (checkedPair.feasible_iff answers A false).mpr
  apply Potential.solvent (V := fun _ => 0)
  intro u v c h
  cases h with
  | range => simp
  | yes e _ | no e _ => cases e <;> norm_num [checkedPair, debit, credit, margin, half]

theorem rejection_matters {B : Type*} {A : Background Bool Bool B} {P : Code Bool Bool B}
    {x : Oracle (Bool ⊕ B)} (h : checkedPair.Fits A answers P x) :
    loss P x false true ≤ 0 ∧ checkedPair.debit false = 1 / 2 := by
  have hx := h.potential (.no true (by norm_num [answers]))
  simpa [loss, checkedPair, credit, debit, margin, half] using
    (show loss P x false true ≤ checkedPair.credit true ∧ checkedPair.debit false = 1/2 from
      ⟨hx, by norm_num [checkedPair, debit, margin, half]⟩)

end Reflection.Switch
