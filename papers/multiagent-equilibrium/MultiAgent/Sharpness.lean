import MultiAgent.Solver

/-! Independence at the **game** level. Each witness has a program satisfying
three requirements and no program satisfying all four. The finite checks use
kernel reduction on moves, never reduction of infinite strategy spaces. -/
namespace MultiAgent
open Machine Compiler Solver

variable {N : ℕ} {G : EmbeddedGame N}

/-- The quantifier order of impossibility. For each efficient target there is
a single attacking policy uniform in both the realization and implementation. -/
theorem obstruction_iff : ¬CooperativeStabilityCond G ↔
    ∀ x : G.Play, Efficient G x → ∃ S : Group N, S ≠ ∅ ∧ ∃ f : Policy G,
      ∀ (O : ReflectiveOracle) (p : Codes G), changed p (attack f S p) = S ∧
        ¬localTest G allGroups allGroups x S (traceBook S (book (attack f S p) O)) := by
  constructor
  · intro h x he
    apply universal_obstruction
    exact fun hs => h ⟨x, he, (static_iff ..).mp hs⟩
  · rintro h ⟨x,he,hs⟩
    obtain ⟨S,hn,f,hf⟩ := h x he
    obtain ⟨p,hp⟩ := uniform_implementation ((static_iff ..).mpr hs)
    obtain ⟨e,hb⟩ := hf ReflectiveOracle.least p
    obtain ⟨hv,hc⟩ := hp ReflectiveOracle.least
    have hk := hc (attack f S p) (by rw [e]; exact hn)
    rw [hv,e] at hk
    exact hb hk

namespace Examples

private def matrix (u : Fin 3 → Fin 3 → ℤ × ℤ) : EmbeddedGame 2 := ⟨2,fun y i =>
  let v := u (y 0) (y 1)
  if i = 0 then v.1 else v.2⟩

/-- The unique efficient payoff is (3,3). Raising the column player's payoff
from 2 to 3 exposes an additional sanction exposure. -/
def fragile := matrix fun a b => match a.val,b.val with
  | 0,0 => (0,0) | 0,1 => (3,3) | 0,_ => (0,1)
  | 1,0 => (2,2) | 1,1 => (3,1) | 1,_ => (3,1)
  | _,0 => (3,2) | _,1 => (1,3) | _,_ => (2,3)

def lower : fragile.Play := fun i => if i = 0 then 2 else 0

theorem fragile_fails : ¬CooperativeStabilityCond fragile := by decide

theorem drop_efficiency (O : ReflectiveOracle) :
    ∃ σ : ProgramProfile fragile O, outcome σ = lower ∧ ¬ParetoEfficient fragile σ ∧
    ReflectivelyStable fragile O σ ∧ JointResistance fragile σ ∧ ExposureFree fragile σ := by
  have hs : Secure fragile allGroups allGroups lower := by decide
  obtain ⟨σ,hx,hr,hi⟩ := (attainable_iff O _ _ _).mpr hs
  obtain ⟨h1,h2⟩ := (resists_iff σ).mp hr
  exact ⟨σ,hx,fun he => fragile_fails ((master_iff _ O).mp ⟨σ,he,h1,h2,hi⟩),h1,h2,hi⟩

/-- Each singleton can win by responding to the opponent's choice. -/
def pennies : EmbeddedGame 2 := ⟨1,fun y i =>
  if y 0 = y 1 then (if i = 0 then 1 else 0) else (if i = 0 then 0 else 1)⟩

theorem pennies_fail : ¬CooperativeStabilityCond pennies := by decide

theorem drop_reflection (O : ReflectiveOracle) :
    ∃ σ : ProgramProfile pennies O, ParetoEfficient pennies σ ∧ ¬ReflectivelyStable pennies O σ ∧
      JointResistance pennies σ ∧ ExposureFree pennies σ := by
  let x : pennies.Play := fun _ => 0
  have hs : Secure pennies (fun S => 2 ≤ S.card) allGroups x := by unfold x; decide
  obtain ⟨σ,hx,hc,hi⟩ := (attainable_iff O _ _ _).mpr hs
  have he : ParetoEfficient pennies σ := by rw [efficient_iff, hx]; unfold x; decide
  exact ⟨σ,he,fun hr => pennies_fail ((master_iff _ O).mp ⟨σ,he,hr,hc,hi⟩),hc,hi⟩

/-- Both pairs form the AND of their two bits. Team {0,1} wins if the two
signals agree, team {2,3} if they differ. A pair can force either bit. -/
def teams : EmbeddedGame 4 := ⟨1, fun x i =>
  let a := x 0 = 1 ∧ x 1 = 1
  let b := x 2 = 1 ∧ x 3 = 1
  if i.val < 2 then (if a ↔ b then 1 else 0) else (if a ↔ b then 0 else 1)⟩

def rest : teams.Play := fun _ => 0

private theorem losing_pair (x : teams.Play) :
    (∀ i ∈ ({0,1} : Group 4), teams.u x i = 0) ∨ (∀ i ∈ ({2,3} : Group 4), teams.u x i = 0) := by
  revert x; decide

private theorem pair_forces (S : Group 4) (hs : S = {0,1} ∨ S = {2,3}) (b : teams.Play) :
    ∃ t : teams.Move, ∀ i ∈ S, teams.u (fill teams S (fun _ => t) b) i = 1 := by
  rcases hs with rfl | rfl <;> revert b <;> decide

theorem teams_fail : ¬CooperativeStabilityCond teams := by
  rintro ⟨x,_,hs⟩
  have lose : ∃ S : Group 4, (S = {0,1} ∨ S = {2,3}) ∧ ∀ i ∈ S, teams.u x i = 0 := by
    rcases losing_pair x with h | h
    · exact ⟨{0,1}, .inl rfl, h⟩
    · exact ⟨{2,3}, .inr rfl, h⟩
  obtain ⟨S,hS,h0⟩ := lose
  obtain ⟨b,hb⟩ := hs S (by rcases hS with rfl | rfl <;> decide)
  obtain ⟨t,ht⟩ := pair_forces S hS b
  apply (hb (fun _ => t)).1 trivial
  intro i hi
  rw [h0 i hi, ht i hi]
  decide

private theorem team_safe (S : Group 4) (y : teams.Play) : Safe teams rest S y := by
  have hu : ∀ z : teams.Play, ∀ i, 0 ≤ teams.u z i ∧ teams.u z i ≤ 1 := by decide
  intro i _ a c hp
  obtain ⟨_,hf,hh,_⟩ := hp
  have hl := (hu (fill teams S c (Function.update y i a)) i).1
  have hr := (hu (Function.update y i a) i).2
  omega

theorem drop_coalitions (O : ReflectiveOracle) :
    ∃ σ : ProgramProfile teams O, ParetoEfficient teams σ ∧ ReflectivelyStable teams O σ ∧
      ¬JointResistance teams σ ∧ ExposureFree teams σ := by
  have quiet : ∀ i : Fin 4, ∀ a : teams.Play, Blocked teams rest {i} (fill teams {i} a rest) := by
    decide
  have hs : Secure teams (fun S => S.card = 1) allGroups rest := by
    intro S _
    refine ⟨rest, fun a => ⟨?_, fun _ => team_safe S _⟩⟩
    intro hc
    obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp hc
    exact quiet i a
  obtain ⟨σ,hx,hr,hi⟩ := (attainable_iff O _ _ _).mpr hs
  have he : ParetoEfficient teams σ := by rw [efficient_iff, hx]; decide
  have hh := (singleton_iff σ).mp hr
  exact ⟨σ,he,hh,fun hc => teams_fail ((master_iff _ O).mp ⟨σ,he,hh,hc,hi⟩),hi⟩

/-- At (1,1), row 1 is the unique deterrent to a column rewrite. The
column can expose row 1 by playing 2 and posting 0 on refusal 0.
Row 0 is safe but allows the column to improve. -/
def fork := matrix fun a b => match a.val,b.val with
  | 0,0 => (0,0) | 0,1 => (0,3) | 0,_ => (3,1)
  | 1,0 => (3,0) | 1,1 => (2,2) | 1,_ => (1,2)
  | _,0 => (2,1) | _,1 => (0,0) | _,_ => (1,3)

def middle : fork.Play := fun _ => 1

theorem fork_fails : ¬CooperativeStabilityCond fork := by decide

/-- Even checking both properties at the *same* efficient target fails
when the two checks may select different outsider actions. -/
theorem incompatible_responses : Efficient fork middle ∧
    Secure fork allGroups (fun _ => False) middle ∧
    Secure fork (fun _ => False) allGroups middle ∧ ¬Secure fork allGroups allGroups middle := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  exact fun h => fork_fails ⟨middle, by decide, h⟩

theorem drop_protection (O : ReflectiveOracle) :
    ∃ σ : ProgramProfile fork O, outcome σ = middle ∧ ParetoEfficient fork σ ∧
      ReflectivelyStable fork O σ ∧ JointResistance fork σ ∧ ¬ExposureFree fork σ := by
  obtain ⟨σ,hx,hr,_⟩ := (attainable_iff O _ _ _).mpr incompatible_responses.2.1
  obtain ⟨h1,h2⟩ := (resists_iff σ).mp hr
  have he := (efficient_iff fork σ).mpr (hx.symm ▸ incompatible_responses.1)
  exact ⟨σ,hx,he,h1,h2,fun hi => fork_fails ((master_iff _ O).mp ⟨σ,he,h1,h2,hi⟩)⟩

end Examples
end MultiAgent
