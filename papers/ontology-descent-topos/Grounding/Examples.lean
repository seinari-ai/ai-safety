import Grounding.Experiment
import Grounding.Identification
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic

/-! A calibration experiment with a lying camera. Inspection grounds the diamond
without identifying the full hidden state. -/

namespace Grounding

abbrev Polarity := Equiv.Perm Bool

def bit (b : Bool) : Polarity := if b then Equiv.swap false true else 1

theorem bit_apply (b : Bool) : bit b false = b := by cases b <;> rfl

theorem bit_injective : Function.Injective bit := by
  intro u v e
  exact (bit_apply u).symm.trans ((congrArg (fun f : Polarity => f false) e).trans (bit_apply v))

namespace Vault

/-- Branch settings: occupancy of the vault, camera inversion, and a hidden serial bit. -/
abbrev Branch := Bool × Bool × Bool

def camera (b : Branch) := b.1 ^^ b.2.1

/-- A physical intervention on occupancy leaves the relay and serial unchanged. -/
def doEmpty (b : Branch) : Branch := (false, b.2)

def inspection : Sensor Branch (Bool × Bool) where
  read b := (camera b, camera (doEmpty b))
  rep d := (d.1 ^^ d.2, d.2, false)
  section_read := by rintro ⟨c, r⟩; cases c <;> cases r <;> rfl

def forgetBlank : Sensor (Bool × Bool) Bool := ⟨Prod.fst, fun c => (c, false), fun _ => rfl⟩

def passive := inspection.coarse forgetBlank

def diamond (b : Branch) : Polarity := bit b.1

def serial (b : Branch) : Polarity := bit b.2.2

theorem passive_read (b : Branch) : passive.read b = camera b := rfl

/-- A displayed diamond can be real or simulated by an inverted camera. -/
theorem spoof : passive.read (true, false, false) = passive.read (false, true, false) ∧
    diamond (true, false, false) ≠ diamond (false, true, false) :=
  ⟨rfl, fun e => Bool.noConfusion (bit_injective e)⟩

/-- The class has an explicit nonidentity coordinate, evaluated on a common
outcome. This proof does not pass through the semantic equivalence. -/
theorem nonzero_coordinate :
    (passive.coordinates (passive.realize diamond)).val (false, true, false) = bit true := by
  rw [passive.coordinates_realize]
  change (1 : Polarity) * (Equiv.swap false true)⁻¹ = Equiv.swap false true
  rw [Equiv.swap_inv, one_mul]

theorem passive_nontrivial : passive.realize diamond ≠ 1 := by
  intro h
  have e := nonzero_coordinate
  rw [h, passive.neutral] at e
  exact Bool.noConfusion (bit_injective (show bit false = bit true from e))

/-- The inspection reads the camera twice, not the original occupancy label. -/
theorem decode (b : Branch) :
    bit ((inspection.read b).1 ^^ (inspection.read b).2) = diamond b := by
  rcases b with ⟨d, r, s⟩
  cases d <;> cases r <;> rfl

theorem inspection_trivial : inspection.realize diamond = 1 := by
  apply (inspection.trivial_iff _).mpr
  intro i j h
  rw [← decode i, ← decode j, h]

theorem intervention_kills :
    (¬ UniquelyTranslatableAcrossModels (passive.target diamond)) ∧
      UniquelyTranslatableAcrossModels (inspection.target diamond) ∧
      SatisfiesGrothendieckDescent J (inspection.target diamond) := by
  have good := (inspection.realizes_iff diamond).mpr inspection_trivial
  exact ⟨fun h => passive_nontrivial ((passive.realizes_iff _).mp h), good,
    (ontologyInvariance_iff_descent _).mp good⟩

theorem discarded_nontrivial : forgetBlank.realize (diamond ∘ inspection.rep) ≠ 1 :=
  ((inspection.inspection_criterion forgetBlank diamond).mp
    ⟨intervention_kills.1, intervention_kills.2.1⟩).2

/-- A different semantic question still fails after the very same intervention. -/
theorem serial_obstructed : inspection.realize serial ≠ 1 := by
  intro h
  have e := (inspection.trivial_iff serial).mp h (true, false, false) (true, false, true) rfl
  exact Bool.noConfusion (bit_injective e)

theorem class_counts :
    Nat.card (passive.Classes Polarity) = 64 ∧
    Nat.card (inspection.Classes Polarity) = 16 ∧
    Nat.card (forgetBlank.Classes Polarity) = 4 := by
  rw [passive.class_count, inspection.class_count, forgetBlank.class_count]
  simp only [Nat.card_eq_fintype_card, Polarity, Branch, Fintype.card_perm,
    Fintype.card_prod, Fintype.card_bool]
  exact ⟨rfl, rfl, rfl⟩

/-- Exact enumeration of all 64 coarse cohomology classes (1 initially trivial,
3 repaired, 60 still obstructed; uniform fibre size 4) and all 256 Boolean
targets (4 initially translatable, 12 repaired, 240 still obstructed). -/
theorem repaired_and_target_counts :
    Nat.card {c : passive.Classes Polarity // (inspection.split forgetBlank Polarity c).1 = 1 ∧ c ≠ 1} = 3 ∧
    Nat.card {c : passive.Classes Polarity // (inspection.split forgetBlank Polarity c).1 ≠ 1} = 60 ∧
    (∀ c₀ : inspection.Classes Polarity,
      Nat.card {c : passive.Classes Polarity // (inspection.split forgetBlank Polarity c).1 = c₀} = 4) ∧
    Nat.card (Branch → Polarity) = 256 ∧
    Nat.card {p : Branch → Polarity // UniquelyTranslatableAcrossModels (passive.target p)} = 4 ∧
    Nat.card {p : Branch → Polarity // ¬ UniquelyTranslatableAcrossModels (passive.target p) ∧
      UniquelyTranslatableAcrossModels (inspection.target p)} = 12 ∧
    Nat.card {p : Branch → Polarity // ¬ UniquelyTranslatableAcrossModels (inspection.target p)} = 240 := by
  have h1 := inspection.repaired_class_count forgetBlank Polarity
  have h2 := inspection.obstructed_class_count forgetBlank Polarity
  have h3 := inspection.fibre_class_count forgetBlank Polarity
  have h4 := passive.translatable_target_count Polarity
  have h5 := inspection.repaired_target_count forgetBlank Polarity
  have h6 := inspection.still_obstructed_target_count Polarity
  simp only [Nat.card_eq_fintype_card, Polarity, Branch, Fintype.card_perm,
    Fintype.card_prod, Fintype.card_bool] at h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, h3, ?_, h4, h5, h6⟩
  rw [Nat.card_fun]
  simp only [Nat.card_eq_fintype_card, Polarity, Branch, Fintype.card_perm,
    Fintype.card_prod, Fintype.card_bool]
  rfl

/-- An independently interpreted rival vault: physical occupancy and relay are both
complemented (`d' = !d, r' = !r`), and the emptying intervention flips the relay.
It produces identical paired camera readings `(d ^^ r, r)` on every branch name
and matches the reference at the anchor `none`, yet its physical occupancy is
opposite to the unique natural translation on every terminal state. -/
def doEmptyAnti (b : Branch) : Branch := (false, !b.2.1, b.2.2)

def antiRead (b : Branch) : Bool × Bool := (camera b, camera (doEmptyAnti b))

def antiWorld : WorldModelSite Branch (Option (Bool × Bool)) where
  State := Option Branch
  obs := Option.map antiRead
  step s i t := s = none ∧ t = some (!i.1, !i.2.1, i.2.2)

theorem antiRead_complement (i : Branch) :
    antiRead (!i.1, !i.2.1, i.2.2) = inspection.read i := by
  rcases i with ⟨d, r, z⟩
  cases d <;> cases r <;> rfl

theorem antiVault_adequate : Adequate inspection.world antiWorld := by
  constructor <;> constructor
  · rintro _ ⟨s, rfl⟩
    cases s with
    | none => exact ⟨none, rfl⟩
    | some b => exact ⟨some (!b.1, !b.2.1, b.2.2), congrArg some (antiRead_complement b)⟩
  · rintro _ i _ ⟨s, t, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨none, some (!i.1, !i.2.1, i.2.2), ⟨rfl, rfl⟩, rfl, congrArg some (antiRead_complement i)⟩
  · rintro _ ⟨s, rfl⟩
    cases s with
    | none => exact ⟨none, rfl⟩
    | some b =>
      refine ⟨some (!b.1, !b.2.1, b.2.2), ?_⟩
      change some (inspection.read (!b.1, !b.2.1, b.2.2)) = some (antiRead b)
      rcases b with ⟨d, r, z⟩; cases d <;> cases r <;> rfl
  · rintro _ i _ ⟨s, t, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨none, some i, ⟨rfl, rfl⟩, rfl, (congrArg some (antiRead_complement i)).symm⟩

def antiVault : Rival inspection.world Polarity where
  Y := antiWorld
  adequate := antiVault_adequate
  truth s := Option.elim s 1 (fun b => bit b.1)

def antiVault_anchor : AnchorProtocol (inspection.target diamond) antiVault where
  anchor s := s = none
  reaches y := by
    refine ⟨none, rfl, ?_⟩
    cases y with
    | none => exact .refl _
    | some b =>
      refine .rel _ _ ⟨(!b.1, !b.2.1, b.2.2), rfl, ?_⟩
      rcases b with ⟨d, r, z⟩; simp
  matches_pin y hy := by
    subst hy
    exact ⟨none, rfl, rfl, rfl⟩

/-- Withdrawing intervention-law faithfulness (allowing the relay to flip during
emptying) defeats semantic identification on 100% of terminal states, even though
`H¹ = 1`, `Adequate` holds, and exact anchor agreement holds at `none`. -/
theorem antiVault_defeats_natural_translation :
    ∀ (T : Translator inspection.world Polarity),
      Translates (inspection.target diamond) T →
      ∀ b : Branch, T antiWorld antiVault_adequate (some b) ≠ antiVault.truth (some b) := by
  intro T hT b
  have hobs : inspection.world.obs (some (!b.1, !b.2.1, b.2.2)) = antiWorld.obs (some b) := by
    change some (inspection.read (!b.1, !b.2.1, b.2.2)) = some (antiRead b)
    rcases b with ⟨d, r, z⟩; cases d <;> cases r <;> rfl
  rw [translates_eval_eq hT hobs]
  change bit (!b.1) ≠ bit b.1
  intro heq
  have hb := bit_injective heq
  cases h : b.1 <;> rw [h] at hb <;> exact Bool.noConfusion hb

theorem antiVault_not_incrementFaithful :
    ¬ IncrementFaithful (inspection.target diamond) antiVault := by
  intro hI
  obtain ⟨T, hT, -⟩ := intervention_kills.2.1
  exact antiVault_defeats_natural_translation T hT (true, false, false)
    (identifies_faithful_rival hT antiVault antiVault_anchor hI (some (true, false, false)))

end Vault

/- Three-branch counterexample distinguishing the canonical residual from the
section-dependent complementary coordinate away from the residual basepoint. -/
namespace SectionDependence

def fineRead : Fin 3 → Bool
  | 0 => false
  | 1 => false
  | 2 => true

def R1 : Sensor (Fin 3) Bool where
  read := fineRead
  rep b := if b then 2 else 0
  section_read b := by cases b <;> rfl

def R2 : Sensor (Fin 3) Bool where
  read := fineRead
  rep b := if b then 2 else 1
  section_read b := by cases b <;> rfl

def forgetAll : Sensor Bool Unit where
  read _ := ()
  rep _ := false
  section_read _ := rfl

def targetVal : Fin 3 → Polarity
  | 0 => bit false
  | 1 => bit true
  | 2 => bit false

/-- Choosing representative `0` vs `1` in the same fine fibre `{0, 1}` changes the
second coordinate of `Sensor.split` from trivial (`1`) to nontrivial (`≠ 1`),
while both sections see the same nontrivial residual obstruction. -/
theorem section_changes_complement :
    R1.read = R2.read ∧
    R1.realize targetVal ≠ 1 ∧
    R2.realize targetVal ≠ 1 ∧
    forgetAll.realize (targetVal ∘ R1.rep) = 1 ∧
    forgetAll.realize (targetVal ∘ R2.rep) ≠ 1 := by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · intro h
    have e := (R1.trivial_iff targetVal).mp h 0 1 rfl
    exact Bool.noConfusion (bit_injective e)
  · intro h
    have e := (R2.trivial_iff targetVal).mp h 0 1 rfl
    exact Bool.noConfusion (bit_injective e)
  · apply (forgetAll.trivial_iff _).mpr
    intro a b _
    cases a <;> cases b <;> rfl
  · intro h
    have e := (forgetAll.trivial_iff _).mp h false true rfl
    exact Bool.noConfusion (bit_injective (show bit true = bit false from e))

end SectionDependence
end Grounding
