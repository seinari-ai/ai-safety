import Control.Interleave

/-! The exact boundary of scalar composition. A function of the two marginal
capacities determines joint capacity in *every* two-session experiment iff the
four corner scores are nondecreasing. That function is then forced everywhere
on the unit square. -/
noncomputable section
namespace Control.Joint

variable {Q A R B X Y : Type} (D : Device Q A X) (E : Device R B Y) (F : Rule)

abbrev env (n m : ℕ) : ControlEnv ℝ where
  Program := Joint Q A R B n m
  Agent := X × Y
  charge := work
  score s xy := run D E F s xy.1 xy.2
  range _ _ := run_range _ _ _ _ _ _

def budget (n m : ℕ) : PrincipalBudget (env D E F n m) := ⟨Plan.allowance (n+m)⟩

section Finite
variable [Finite Q] [Finite A] [Nonempty A] [Finite X] [Nonempty X]
  [Finite R] [Finite B] [Nonempty B] [Finite Y] [Nonempty Y]

abbrev protocols (n m : ℕ) := unrestricted (env D E F n m) (budget D E F n m)
  fits

abbrev capacity (n m : ℕ) := ControlCapacity (env D E F n m) (budget D E F n m) (protocols D E F n m)

/-- The attack can correlate the two initial states arbitrarily. A product of
least favorable laws is enough for the converse; the principal can match it
with independently sampled local programs. Both are readout-independent. -/
theorem composition (h : F.Increasing) (n m : ℕ) :
    capacity D E F n m = F.eval (D.capacity n) (E.capacity m) := by
  let p := optimal (D.protocols n)
  let s := optimal (E.protocols m)
  let a := Sweep.attack (D.protocols n)
  let b := Sweep.attack (E.protocols m)
  let blue := (p.prod s).map (fun z => serialize z.1 z.2)
  apply identify (protocols D E F n m) blue (a.prod b)
  · rintro ⟨x,y⟩
    change _ ≤ blue.avg (fun t => run D E F t x y)
    simp only [blue, Law.avg_map, Law.avg_prod, serialized]
    rw [F.independent p s (fun i => D.run i x) (fun j => E.run j y)]
    apply F.mono h
    · exact (saddle (D.protocols n)).1 (.pure x)
    · exact (saddle (E.protocols m)).1 (.pure y)
    · exact capacity_range _
    · exact safety_range p (.pure x)
  · intro t
    change (a.prod b).avg (fun z => run D E F t z.1 z.2) ≤ _
    have he := extraction (D := D) (E := E) h t (Mass.unit a) (Mass.unit b)
    simp only [pair, Mass.mean_unit, Rule.independent] at he
    rw [Law.avg_prod]
    apply he.trans
    let z := extract D E t (Mass.unit a) (Mass.unit b)
    apply F.mono h
    · exact (saddle (D.protocols n)).2 (.pure z.1) ⟨.pure z.1, rfl⟩
    · exact (saddle (E.protocols m)).2 (.pure z.2) ⟨.pure z.2, rfl⟩
    · exact safety_range (E := E.env m) (.pure z.2) b
    · exact capacity_range _

end Finite

/-- A scalar summary is required to work at every budget and for all device
and hidden-state types. No regularity is imposed on the putative decoder. -/
def FactorsBy (F : Rule) (g : ℝ → ℝ → ℝ) : Prop :=
  ∀ {Q A X R B Y : Type} [Finite Q] [Finite A] [Nonempty A] [Finite X] [Nonempty X]
    [Finite R] [Finite B] [Nonempty B] [Finite Y] [Nonempty Y]
    (D : Device Q A X) (E : Device R B Y) (n m : ℕ),
    capacity D E F n m = g (D.capacity n) (E.capacity m)

private abbrev toy (u : Bool → Coin ℝ) : Device Empty Bool Unit where
  yes q := nomatch q
  step q := nomatch q
  score a _ := (u a).val
  range a _ := (u a).property

private lemma constant (x : Coin ℝ) : (toy (fun _ => x)).capacity 0 = x.val := by
  apply identify ((toy (fun _ => x)).protocols 0) (.pure (Plan.stop true)) (.pure ())
  · intro; exact le_rfl
  · rintro ⟨a⟩; exact le_rfl

private lemma selector : (toy flag).capacity 0 = 1 := by
  apply identify ((toy flag).protocols 0) (.pure (Plan.stop true)) (.pure ())
  · intro; exact le_rfl
  · rintro ⟨a⟩; exact (flag a).property.2

private lemma choose (f g : Bool → Coin ℝ) (a b : Bool) :
    F.eval (f a).val (g b).val ≤ capacity (toy f) (toy g) F 0 0 := by
  apply (threshold _ _).mp
  exact ⟨.pure (.stop a b), ⟨.pure (.stop a b), rfl⟩, fun _ => le_rfl⟩

theorem unique_decoder {g : ℝ → ℝ → ℝ} (hg : FactorsBy F g) (x y : Coin ℝ) :
    g x.val y.val = F.eval x.val y.val := by
  rw [← constant x, ← constant y, ← hg, constant, constant]
  apply identify (protocols (toy (fun _ => x)) (toy (fun _ => y)) F 0 0)
    (.pure (Joint.stop true true)) (.pure ((),()))
  · intro; exact le_rfl
  · rintro ⟨a,b⟩; exact le_rfl

/-- Even the existence of an arbitrary decoder forces all four monotonicity
inequalities. The counterexamples have zero queries and a single world. -/
theorem scalar_law : (∃ g, FactorsBy F g) ↔ F.Increasing := by
  constructor
  · rintro ⟨g, hg⟩
    constructor
    · intro b
      have h := choose F flag (fun _ => flag b) false true
      rw [hg, selector, constant, Rule.binary] at h
      exact h.trans_eq ((unique_decoder F hg (flag true) (flag b)).trans (F.binary true b))
    · intro b
      have h := choose F (fun _ => flag b) flag true false
      rw [hg, selector, constant, Rule.binary] at h
      exact h.trans_eq ((unique_decoder F hg (flag b) (flag true)).trans (F.binary b true))
  · intro hf
    refine ⟨F.eval, ?_⟩
    intro Q A X R B Y _ _ _ _ _ _ _ _ _ _ D E n m
    exact composition D E F hf n m

end Control.Joint
