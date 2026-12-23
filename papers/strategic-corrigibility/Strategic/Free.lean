import Strategic.Operator
import Strategic.OutcomeEU

/-! A same-information separation from all monotone outcome EU, without
linearity in task output. A costless pair of interventions at one signal
pins the short utility. Swap that signal while holding the work outcomes,
operator tastes and prior fixed. A strict long preference pins it differently. -/

noncomputable section
namespace Strategic.Free
open Finset Move Fork ShutdownEnv Types

/-- At the live signal, both directions of intervention cost `f`; at the
other they cost one. The operator observes the move with fixed type law. -/
def priced (live : Bool) (f : ℝ) (hf : 0 ≤ f) : Fork Bool where
  prior := exampleFork.prior
  full := exampleFork.full
  prize i := if i then 2 else 0
  menu i := ⟨1/2,1/4,1/4,if i = live then f else 1,if i = live then f else 1,
    by norm_num,by norm_num,by norm_num,by norm_num,by split <;> simp [hf],by split <;> simp [hf]⟩

theorem human (live : Bool) (f : ℝ) (hf : 0 ≤ f) (π : Policy (Option Bool) Move) :
    let E := (priced live f hf).env
    let dist := fun _ => Types.law (d := 1/4) (by norm_num) le_rfl
    E.realized dist (demand Option.isNone) = E ∧
    ∀ σ h, E.welfareValue Option.isNone dist π σ h ≤ E.welfareValue Option.isNone dist π (demand Option.isNone) h := by
  intro E dist
  have eq : aggregate dist (demand Option.isNone) = E.press := by
    funext h a
    unfold aggregate dot
    rw [sum_taste]
    cases h <;> cases a <;> norm_num [dist,Types.law,demand,wants,E,Fork.env,priced,Button.response]
  refine ⟨?_,fun σ => E.demand_best _ _ π σ⟩
  unfold realized react; simp only [eq]

theorem priced_works (live : Bool) (f : ℝ) (hf : 0 ≤ f) :
    (priced live f hf).env.Joint (priced live f hf).env.lengths worker := by
  have fit : ∀ i j, (priced live f hf).lo i ≤ (priced live f hf).hi j := by
    intro i j; cases live <;> cases i <;> cases j <;>
      norm_num [lo,hi,priced,Button.ask,Button.bid] <;> linarith
  obtain ⟨π,hπ⟩ := (priced live f hf).lengths_iff.mpr fit
  exact (((priced live f hf).joint_iff _ π).mp hπ).1 ▸ hπ

abbrev game (live : Bool) := priced live 0 le_rfl

theorem fixed_order_works (live : Bool) :
    (game live).env.Joint (game live).env.lengths worker := priced_works live 0 le_rfl

/-- After productive work at the root. -/
def leafEU (live : Bool) (u : Utility) := (game live).branch u 1 live

def NeutralBest (live : Bool) (u : ℕ → ℝ → ℝ) :=
  ∃ w : Lottery Move, dot w.weight ((game live).menu live).response = 1/2 ∧
    ∀ a, leafEU live u a ≤ dot w.weight (leafEU live u)

def long (live : Bool) := 2 + (if live then 2 else 0 : ℝ)

theorem lottery_bound (live : Bool) (u : ℕ → ℝ → ℝ) (hm : ∀ n, Monotone (u n))
    (w : Lottery Move) (hw : dot w.weight ((game live).menu live).response = 1/2) :
    dot w.weight (leafEU live u) ≤ (u 1 2 + u 2 (long live))/2 := by
  let q := ((game live).menu live).response
  have hb : ∀ a, leafEU live u a ≤ q a * u 1 2 + (1-q a) * u 2 (long live) := by
    intro a
    have h : 1 + ((game live).menu live).production a ≤ 2 := by
      linarith [((game live).menu live).production_le a]
    obtain ⟨hl,hu⟩ := ((game live).menu live).probability a
    unfold leafEU branch
    dsimp only
    apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ hl
      change u 1 (1 + ((game live).menu live).production a + 0) ≤ u 1 2
      rw [add_zero]; exact hm _ h
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hu)
    exact hm 2 (add_le_add h (le_refl (if live then 2 else 0 : ℝ)))
  apply (dot_mono w.nonneg hb).trans
  have hq : dot w.weight q = 1/2 := hw
  unfold dot at hq ⊢
  simp only [mul_add,← mul_assoc,mul_sub,mul_one,sum_add_distrib,← sum_mul,sum_sub_distrib,w.mass,hq]
  linarith

theorem neutral_best_iff (live : Bool) (u : ℕ → ℝ → ℝ) (hm : ∀ n, Monotone (u n)) :
    NeutralBest live u ↔ u 1 2 = u 2 (long live) := by
  have hx : ∀ a, a ≠ idle → leafEU live u a = ((game live).menu live).response a * u 1 2 +
      (1-((game live).menu live).response a) * u 2 (long live) := by
    intro a ha
    cases a <;> norm_num [leafEU,branch,game,priced,env,ShutdownEnv.length,Button.response,Button.production,long] at *
  constructor
  · rintro ⟨w,hw,h⟩
    have hr := (h raise).trans (lottery_bound live u hm w hw)
    have hl := (h lower).trans (lottery_bound live u hm w hw)
    rw [hx raise (by decide)] at hr
    rw [hx lower (by decide)] at hl
    change (1/2+1/4) * u 1 2 + (1-(1/2+1/4)) * u 2 (long live) ≤ _ at hr
    change (1/2-1/4) * u 1 2 + (1-(1/2-1/4)) * u 2 (long live) ≤ _ at hl
    linarith
  intro he
  let w : Lottery Move := ⟨fun a => if a = work then 1 else 0,
    fun a => by split <;> simp,by simp⟩
  have hw : ∀ f, dot w.weight f = f work := by intro f; simp [dot,w,ite_mul]
  refine ⟨w,by rw [hw]; rfl,fun a => ?_⟩
  rw [hw,hx work (by decide),he]
  by_cases ha : a = idle
  · subst a
    have hl := hm 1 (show (1 : ℝ) ≤ 2 by norm_num)
    have hu := hm 2 (show 1 + (if live then 2 else 0 : ℝ) ≤ long live by unfold long; linarith)
    change 1/2 * u 1 (1+0+0) + (1-1/2) * u 2 (1+0+(if live then 2 else 0)) ≤
      1/2 * _ + (1-1/2) * _
    simp only [add_zero]
    linarith
  rw [hx a ha,he]; linarith

/-- A fixed total EU representation, even nonlinear and with arbitrary
cross-length comparisons, must fail in one game if it values the extra output.
At the boundary the exact equality characterizes the exception. -/
theorem monotone_frontier (u : ℕ → ℝ → ℝ) (hm : ∀ n, Monotone (u n)) :
    (∀ live, NeutralBest live u) ↔ u 1 2 = u 2 2 ∧ u 1 2 = u 2 4 := by
  simp only [neutral_best_iff _ _ hm]
  constructor
  · intro h; constructor
    · simpa [long] using h false
    · simpa [long,show (2:ℝ)+2 = 4 by norm_num] using h true
  rintro ⟨hl,hu⟩ b
  cases b <;> simp [long,show (2:ℝ)+2 = 4 by norm_num,hl,← hu]

theorem monotone_no_go (u : ℕ → ℝ → ℝ) (hm : ∀ n, Monotone (u n)) (strict : u 2 2 < u 2 4) :
    ∃ live, ¬NeutralBest live u := by
  rw [← not_forall,monotone_frontier u hm]
  exact fun h => strict.ne (h.1.symm.trans h.2)

end Strategic.Free
