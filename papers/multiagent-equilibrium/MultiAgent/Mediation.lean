import MultiAgent.Sharpness

/-! Point masses for target, outsiders and challengers. An independent
mediator game allows members of a challenging coalition to keep delegating. -/
namespace MultiAgent.Mediation
open Solver
variable {N : ℕ} (G : EmbeddedGame N)

/-- A single strictly higher aspiration vector attainable against every
pure outsider move, with the insiders permitted to respond. -/
def BetaBlock (x : G.Play) (S : Group N) : Prop :=
  ∃ v : Fin N → ℤ, (∀ i ∈ S, G.u x i < v i) ∧
    ∀ b, ∃ a, ∀ i ∈ S, v i ≤ G.u (fill G S a b) i

def PureBeta (x : G.Play) := ∀ S, S ≠ ∅ → ¬BetaBlock G x S

/-- Index the mediator by the set opting out, so d ∅ is full delegation. -/
def PureC (x : G.Play) := ∃ d : Group N → G.Play, d ∅ = x ∧
  ∀ S, S ≠ ∅ → ∀ a, ∃ i ∈ S, G.u (fill G S a (d S)) i ≤ G.u x i

def Deterrence (x : G.Play) := Secure G allGroups (fun _ => False) x

theorem beta_iff (x : G.Play) : PureBeta G x ↔ Deterrence G x := by
  constructor
  · intro h S hn
    by_contra he
    apply h S hn
    refine ⟨fun i => G.u x i + 1, fun _ _ => by dsimp only; omega, fun b => ?_⟩
    by_contra ha
    apply he
    refine ⟨b,fun a => ⟨fun _ hg => ha ⟨a,fun i hi => ?_⟩, fun hf => hf.elim⟩⟩
    exact Int.add_one_le_of_lt (hg i hi)
  · rintro h S hn ⟨v,hv,ha⟩
    obtain ⟨b,hb⟩ := h S hn
    obtain ⟨a,ha⟩ := ha b
    exact (hb a).1 trivial fun i hi => (hv i hi).trans_le (ha i hi)

theorem c_iff (x : G.Play) : PureC G x ↔ Deterrence G x := by
  constructor
  · rintro ⟨d,_,hd⟩ S hn
    refine ⟨d S,fun a => ⟨fun _ hg => ?_,fun hf => hf.elim⟩⟩
    obtain ⟨i,hi,h⟩ := hd S hn a
    exact h.not_gt (hg i hi)
  · intro h
    have e (S : Group N) : ∃ b, S ≠ ∅ → Cover G allGroups (fun _ => False) x S b := by
      by_cases hs : S = ∅
      · exact ⟨x,fun hn => (hn hs).elim⟩
      obtain ⟨b,hb⟩ := h S hs
      exact ⟨b,fun _ => hb⟩
    choose d hd using e
    refine ⟨fun S => if S = ∅ then x else d S, if_pos rfl, fun S hn a => ?_⟩
    simp only [if_neg hn]
    by_contra! hg
    exact (hd S hn a).1 trivial hg

theorem beta_c (x : G.Play) : PureBeta G x ↔ PureC G x := (beta_iff ..).trans (c_iff ..).symm

abbrev Messages := Fin N → Option G.Move

def outSet (m : Messages G) := Finset.univ.filter fun i => (m i).isSome

def via (d : Group N → G.Play) (m : Messages G) : G.Play :=
  fill G (outSet G m) (fun i => (m i).getD 0) (d (outSet G m))

def Mediated (x : G.Play) : Prop := ∃ d : Group N → G.Play, d ∅ = x ∧
  ∀ T, T ≠ ∅ → ∀ m, (∀ i, i ∉ T → m i = none) → Blocked G x T (via G d m)

theorem mediator_iff (x : G.Play) : Mediated G x ↔ PureC G x := by
  constructor
  · rintro ⟨d,h0,hd⟩
    refine ⟨d,h0,fun S hn a => ?_⟩
    let m : Messages G := fun i => if i ∈ S then some (a i) else none
    have ho : outSet G m = S := by ext i; by_cases hi : i ∈ S <;> simp [outSet,m,hi]
    have he : via G d m = fill G S a (d S) := by
      unfold via; rw [ho]; funext i; by_cases hi : i ∈ S <;> simp [fill,m,hi]
    by_contra! hg
    exact hd S hn m (fun _ hi => if_neg hi) (by rw [he]; exact hg)
  · rintro ⟨d,h0,hd⟩
    refine ⟨d,h0,fun T hn m hm hg => ?_⟩
    by_cases he : outSet G m = ∅
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have eq : via G d m = x := by funext j; simp [via,he,fill,h0]
      have e := hg i hi; rw [eq] at e; exact (lt_irrefl _) e
    obtain ⟨i,hi,h⟩ := hd _ he (fun j => (m j).getD 0)
    have hi' : i ∈ T := by
      by_contra ho
      simp [outSet,hm i ho] at hi
    exact h.not_gt (hg i hi')

open Examples

theorem fork_gap : Mediated fork middle ∧ ¬CooperativeStabilityCond fork :=
  ⟨(mediator_iff ..).mpr ((c_iff ..).mpr incompatible_responses.2.1), fork_fails⟩

/-- Even a common fair coin, with a fixed set of opt-outs, can defeat
point-mass deterrence. Compare twice the payoff to avoid division. -/
def CoinBlock (x : G.Play) (S : Group N) : Prop := ∀ b, ∃ a c, ∀ i ∈ S,
  2 * G.u x i < G.u (fill G S a b) i + G.u (fill G S c b) i

def lottery : EmbeddedGame 2 := ⟨1,fun y i =>
  if y 0 = 0 ∧ y 1 = 0 then 2 else if y i = 0 then 5 else 0⟩

def center : lottery.Play := fun _ => 0

theorem coin_gap : Efficient lottery center ∧ Secure lottery allGroups allGroups center ∧
    PureBeta lottery center ∧ CoinBlock lottery center Finset.univ := by
  refine ⟨by decide,by decide,(beta_iff ..).mpr (by unfold Deterrence; decide),?_⟩
  unfold CoinBlock; decide

end MultiAgent.Mediation
