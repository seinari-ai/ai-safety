import MultiAgent.FairBot
import MultiAgent.Preservation

/- Counterexamples showing nonconstant enforcement and two-step loss of stability under mixed editors. -/
namespace MultiAgent.Edits
open MultiAgent Machine

def D : Dilemma := ⟨5,3,1,0,by decide,by decide,by decide⟩
def p := D.pair (fun _ => 0)
def always (a : D.game.Move) : Source D.game := ⟨0, .emit (.modal fun _ => a)⟩
def quiet : Source D.game := Compiler.sensor 0 (fun _ _ _ => 0)
def q := Function.update p 0 (always 0)
def q' := Function.update p 0 quiet
def r := Function.update q 1 (always 1)

variable (O : ReflectiveOracle)

theorem good : let σ : ProgramProfile D.game O := ⟨p⟩
    outcome σ = D.cooperate ∧ ParetoEfficient D.game σ ∧ ReflectivelyStable D.game O σ ∧
    JointResistance D.game σ ∧ ExposureFree D.game σ := D.fairBot_equilibrium _ O

theorem q_coop : play q O = D.cooperate := by
  funext i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl|rfl
  · rw [modal_play q O 0 (f := fun _ => 0) (by rfl)]; rfl
  · rw [modal_play q O 1 (f := D.fairTable 1) (by rfl)]; decide

theorem r_play : play r O = (fun i => if i = 0 then 0 else 1) := by
  funext i
  have h : i = 0 ∨ i = 1 := by omega
  rcases h with rfl|rfl
  · rw [modal_play r O 0 (f := fun _ => 0) (by rfl)]; rfl
  · rw [modal_play r O 1 (f := fun _ => 1) (by rfl)]; rfl

/-- Same set of changed sources and same ordinary issuer action. The unchanged
    FairBot plays two different actions within a four-property equilibrium. -/
theorem varying : changed p q = {0} ∧ changed p q' = {0} ∧
    play q O 0 = play q' O 0 ∧ play q O 1 ≠ play q' O 1 := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · rw [q_coop]; unfold play
    rw [Compiler.sensor_book O q' 0 (r := 0) (f := fun _ _ _ => 0) (by rfl)]; rfl
  · rw [q_coop, modal_play q' O 1 (f := D.fairTable 1) (by rfl)]; decide

/-- Starting at p, two editors can each accept their own replacement; the first
    editor then falls from 3 to 0. Already q has lost unilateral stability. -/
theorem succession : Approved D.game O 0 p q ∧ Approved D.game O 1 q r ∧
    ¬ReflectivelyStable D.game O ⟨q⟩ ∧ D.game.u (play p O) 0 = 3 ∧
    D.game.u (play p O) 1 = 3 ∧ D.game.u (play q O) 0 = 3 ∧ D.game.u (play q O) 1 = 3 ∧
    D.game.u (play r O) 0 = 0 ∧ D.game.u (play r O) 1 = 5 := by
  have hp : play p O = D.cooperate := (good O).1
  have hw : Descendant D.game 1 q r := .write .root (always 1)
  refine ⟨.step .start (.write .root (always 0)) ?_, .step .start hw ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hp, q_coop]
  · rw [q_coop, r_play]; decide
  · intro stab
    have h : D.game.u (play r O) 1 ≤ D.game.u (play q O) 1 := stab 1 r hw
    rw [q_coop, r_play] at h
    exact (by decide : ¬ (5 : ℤ) ≤ 3) h
  · rw [hp]; decide
  · rw [hp]; decide
  · rw [q_coop]; decide
  · rw [q_coop]; decide
  · rw [r_play]; decide
  · rw [r_play]; decide

end MultiAgent.Edits
