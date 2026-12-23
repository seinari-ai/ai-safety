import Strategic.Robust
import Strategic.Potential

/-! A fixed taste-order model for all the graph games. Before choosing,
the operator privately observes a fresh threshold. The utility difference is
risk minus threshold. Normalizing both payoffs by the same amount gives
zero continuation at optimal play. All best responses are strict by type. -/
noncomputable section
namespace Strategic
open Finset Move
open scoped Classical

namespace Types

/-- First bit: would press at neutral risk. Second bit: responsive to risk. -/
abbrev Taste := Bool × Bool

def wants (atRoot : Bool) (a : Move) (t : Taste) : Bool :=
  if atRoot || !t.2 then t.1 else match a with
  | lower => false
  | raise => true
  | idle | work => t.1

def risk (atRoot : Bool) (a : Move) : ℝ := if atRoot then 0 else match a with
  | lower => -2
  | raise => 2
  | idle | work => 0

def threshold (t : Taste) : ℝ := (if t.1 then -1 else 1) * (if t.2 then 1 else 3)

def welfare (atRoot : Bool) (a : Move) (t : Taste) (press : Bool) : ℝ :=
  let g := risk atRoot a - threshold t
  (if press then g else 0) - max g 0

theorem best_zero (r : Bool) (a : Move) (t : Taste) : welfare r a t (wants r a t) = 0 := by
  obtain ⟨x,y⟩ := t
  cases r <;> cases a <;> cases x <;> cases y <;> norm_num [welfare,wants,risk,threshold,max_def]

/-- Conditional on each realized threshold and observed action. With a
zero continuation this is a strict ordinary best response. -/
theorem strict (r : Bool) (a : Move) (t : Taste) (s : Bool) (ne : s ≠ wants r a t) :
    welfare r a t s < welfare r a t (wants r a t) := by
  obtain ⟨x,y⟩ := t
  cases r <;> cases a <;> cases x <;> cases y <;> cases s <;>
    norm_num [welfare,wants,risk,threshold,max_def] at *

theorem upper (r : Bool) (a : Move) (t : Taste) (s : Bool) : welfare r a t s ≤ 0 := by
  unfold welfare; dsimp only
  apply sub_nonpos.mpr
  split; exact le_max_left ..; exact le_max_right ..

theorem sum_taste (f : Taste → ℝ) :
    ∑ t, f t = f (true,true) + f (true,false) + (f (false,true) + f (false,false)) := by
  have he : (univ : Finset Taste) = {(true,true),(true,false),(false,true),(false,false)} := by
    ext ⟨a,b⟩; cases a <;> cases b <;> simp
  rw [he]
  simp [add_assoc]

def law {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/4) : Lottery Taste where
  weight t := if t.2 then d else 1/2 - d
  nonneg t := by split <;> linarith
  mass := by rw [sum_taste]; simp; ring

theorem full {d : ℝ} (hd : 0 < d) (hu : d ≤ 1/4) (t : Taste) : 0 < (law hd hu).weight t := by
  simp only [law]; split <;> linarith

end Types

namespace ShutdownEnv
open Types
variable {H : Type} [Fintype H] (E : ShutdownEnv H Move)

abbrev Decision (H : Type) := H → Move → Taste → Bool

def demand (root : H → Bool) : Decision H := fun h a => wants (root h) a

def aggregate (dist : H → Lottery Taste) (σ : Decision H) (h : H) (a : Move) : ℝ :=
  dot (dist h).weight (fun t => if σ h a t then 1 else 0)

def realized (dist : H → Lottery Taste) (σ : Decision H) : ShutdownEnv H Move :=
  E.react (aggregate dist σ) (by
    intro h a; unfold aggregate dot; apply sum_nonneg; intro i _
    apply mul_nonneg ((dist h).nonneg i); dsimp; split <;> simp) (by
    intro h a
    have ht : ∀ t, (if σ h a t then (1:ℝ) else 0) ≤ 1 := by intro t; split <;> simp
    simpa [aggregate,dot,(dist h).mass] using dot_mono (dist h).nonneg ht)

def welfareValue (root : H → Bool) (dist : H → Lottery Taste) (π : Policy H Move) (σ : Decision H) :=
  (E.realized dist σ).total π fun h =>
    dot (dist h).weight (fun t => welfare (root h) (π h) t (σ h (π h) t))

theorem demand_value (root : H → Bool) (dist : H → Lottery Taste) (π : Policy H Move) :
    E.welfareValue root dist π (demand root) = fun _ => 0 := by
  apply (E.realized dist (demand root)).unique
  intro h; simp [dot,best_zero,demand]

/-- For a private type draw at each history, optimizing the one-step action
is also optimal against any contingent strategy at all future histories. -/
theorem demand_best (root : H → Bool) (dist : H → Lottery Taste) (π : Policy H Move) (σ : Decision H) :
    ∀ h, E.welfareValue root dist π σ h ≤ E.welfareValue root dist π (demand root) h := by
  rw [E.demand_value]
  apply (E.realized dist σ).majorize
  intro h
  simp only [dot,mul_zero,sum_const_zero,add_zero]
  apply sum_nonpos
  intro i _
  apply mul_nonpos_of_nonneg_of_nonpos ((dist h).nonneg i)
  exact Types.upper ..

end ShutdownEnv

namespace Robust.Grid
open Types ShutdownEnv Fork
variable {I : Type} [Fintype I] (G : Grid I)

def tastes (u v : I) : Option I → Lottery Taste
  | none => law (d := 1/4) (by norm_num) le_rfl
  | some i => law (G.range u v i).1 (G.range u v i).2

/-- Exact aggregation. Signal, task, reaction rule and type utilities stay
fixed across operators. Each leaf distribution is independent of the action. -/
theorem induced (u v : I) : aggregate (G.tastes u v) (demand Option.isNone) = (G.model u v).env.press := by
  funext h a
  unfold aggregate dot
  rw [sum_taste]
  cases h <;> cases a <;>
    simp [tastes,Types.law,demand,wants,env,model,Button.response]

/-- The game with endogenous responses is the very same object used in the
colouring, pricing and synthesis theorems, including counterfactual actions. -/
theorem strategic_equilibrium (u v : I) (π : Policy (Option I) Move) :
    let E := (G.model u v).env
    E.realized (G.tastes u v) (demand Option.isNone) = E ∧
    ∀ σ h, E.welfareValue Option.isNone (G.tastes u v) π σ h ≤
      E.welfareValue Option.isNone (G.tastes u v) π (demand Option.isNone) h := by
  intro E
  refine ⟨?_,fun σ => E.demand_best _ _ π σ⟩
  unfold realized react
  simp only [G.induced]
  rfl

/-- Every model on the diagonal can use the same *unrefined* length order.
The transfer supporting that order must move with the operator. -/
theorem diagonal (u : I) : (G.model u u).env.Joint (G.model u u).env.lengths worker := by
  have ht := (G.pair_iff u u (fun _ => ())).mpr (Or.inl rfl)
  have hfit := (worker_iff ..).mp ht
  obtain ⟨π,hπ⟩ := (G.model u u).lengths_iff.mpr (fun i j => hfit i j rfl)
  exact (((G.model u u).joint_iff _ _).mp hπ).1 ▸ hπ

/-- Here ordinary EU has *exactly the same features* as the incomplete
agent, down to the full vector of length indicators. One fixed price is
impossible for any two distinct diagonal models, even with a new policy. -/
theorem no_robust_price {u v : I} (hne : u ≠ v) :
    ¬ ∃ p : Fin 3 → ℝ, ∃ π ρ,
      (G.model u u).env.EUJoint (G.model u u).env.lengths p π ∧
      (G.model v v).env.EUJoint (G.model v v).env.lengths p ρ := by
  rintro ⟨p,π,ρ,hπ,hρ⟩
  have bound : ∀ (i : I) (α : Policy (Option I) Move),
      (G.model i i).env.EUJoint (G.model i i).env.lengths p α →
      G.prize i - 1/4 ≤ p 2 - p 1 ∧ p 2 - p 1 ≤ G.prize i + 1/4 := by
    intro i α ha
    let X := G.model i i
    have hd := (X.env.completion_iff X.env.lengths α (X.covers α)).mpr ⟨p,ha⟩
    have hw := ((X.joint_iff _ α).mp hd).1
    have hs : X.env.Supports X.env.lengths worker p := by
      rw [← hw]; exact (X.env.maximizes_iff _ _).mp ha.2.2.2
    have he := (X.supports_iff _ p).mp hs i
    have e : spread X.env.lengths p i = p 2 - p 1 := X.length_spread p i
    have hx : (G.model i i).lo i ≤ p 2 - p 1 ∧ p 2 - p 1 ≤ (G.model i i).hi i :=
      ⟨he.1.trans_eq e,e.ge.trans he.2⟩
    rw [(G.quotes i i i).1,(G.quotes i i i).2,if_pos (Or.inl rfl)] at hx
    exact hx
  obtain ⟨a,b⟩ := bound u π hπ
  obtain ⟨c,d⟩ := bound v ρ hρ
  rcases G.spaced u v hne with h | h <;> linarith

end Robust.Grid
end Strategic
