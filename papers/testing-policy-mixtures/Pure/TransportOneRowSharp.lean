import Pure.TransportConfidencePair
import Pure.TransportCapital

/-! Sharp one-row confidence price. The lower bound permits adaptive
stopping. The upper bound compiles a bounded categorical experiment. -/
namespace TransportGame.Pool.OneRow
open Real Controlled Categorical Physical
open scoped Classical
noncomputable section

theorem paired (G D : Type) [Fintype G] [Nonempty G] [Fintype D] [inst : DecidableEq D] : compensated G D := by
  cases Subsingleton.elim (fun i j : D => Classical.propDecidable (i=j)) inst
  intro M T P y z hm hz ht hP hy feed hfeed ref
  have hh : 0 < M*T := Nat.mul_pos (by exact_mod_cast zero_lt_one.trans_le hm)
    (by exact_mod_cast zero_lt_one.trans_le (hz.trans ht))
  have r := Reserve.telescope ref hm hh hP hy feed hfeed (eta T) (gamma G T z) (tilt T z) z (tilt_abs hz ht)
  refine le_trans (le_of_eq ?_) r
  apply congrArg (avg _); funext x; apply congrArg (avg _); funext u
  apply congrArg (fun f => Clock.physical M P (learn (eta T) (gamma G T z) (Reserve.aux ref (feed u) x)) f (M*T) [])
  funext h; unfold Slots.mark jumpRisk; dsimp only; split_ifs <;> rfl

theorem minimax : sharp := sharp_of_compensated fun G D _ _ _ _ _ => paired G D

theorem capped {X G D : Type} [Subsingleton X] [Fintype G] [Nonempty G] [Fintype D] [Nonempty D]
    (x : X) {ε L : ℝ} (he : 0 < ε) (le : ε ≤ 1/4) (hl : 1 ≤ L) :
    let T := ⌈priceL ((load (Fintype.card G) (L+6))^2) (Fintype.card D) ε⌉₊
    ∃ e : Experiment (X × Option G) D (12*T), Categorical.Solves (Categorical.bounded e) ε (exp (-L)) (12*(T:ℝ)) :=
  upper x he le hl (sound_of_compensated he (paired G D))

#print axioms paired
#print axioms minimax
#print axioms capped
end
end TransportGame.Pool.OneRow
