import Pure.TransportAllConfidence
import Pure.TransportSound

/-! One common price for the expectation of every correct stopped audit
and the deterministic depth of a specific bounded audit. -/
namespace TransportGame.Pool.OneRow
open Real Controlled Categorical
open scoped Classical
noncomputable section

def sharp : Prop := ∃ c : ℝ, 0 < c ∧ ∀ {X G D : Type} [Subsingleton X] [Fintype G] [Nonempty G]
    [Fintype D] [Nontrivial D] (_ : X) {ε δ : ℝ}, 0 < ε → ε ≤ 1/4 → 0 < δ → δ ≤ 1/4 →
    let J := priceL (Fintype.card G * log (1/δ)) (Fintype.card D) ε
    (∀ {e : Audit (X × Option G) D} {B : ℝ}, Categorical.Solves e ε δ B → c*J ≤ B) ∧
    ∃ k : ℕ, (k:ℝ) ≤ 10^17*J ∧ ∃ e : Experiment (X × Option G) D k,
      Categorical.Solves (Categorical.bounded e) ε δ (10^17*J)

theorem sharp_of_compensated (joint_tail : ∀ (G D : Type) [Fintype G] [Nonempty G] [Fintype D]
    [DecidableEq D] [Nonempty D], compensated G D) : sharp := by
  obtain ⟨c,hc,lower⟩ := all_confidence_lower
  refine ⟨c,hc,?_⟩
  intro X G D _ _ _ _ _ x ε δ he le hp ld
  let L := log (1/δ)
  have lg : log 4 ≤ L := log_le_log (by norm_num) ((le_div_iff₀ hp).mpr (by linarith))
  have l : 1 ≤ L := le_trans (by rw [le_log_iff_exp_le (by norm_num : (0:ℝ)<4)]; linarith [exp_one_lt_three]) lg
  have e : exp (-L) = δ := by unfold L; rw [exp_neg,exp_log (by positivity),one_div,inv_inv]
  constructor
  · intro f B sol
    let : Unique X := ⟨⟨x⟩,fun _ => Subsingleton.elim ..⟩
    have a := lower (e:=f) (B:=B) (by rw [e]; exact sol) he le lg
    refine le_trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ?_) hc.le) a
    have lp : 0 ≤ L := zero_le_one.trans l
    unfold priceL goalScale; positivity
  · have u := fixed_price x he le l (sound_of_compensated he (joint_tail G D))
    rw [e] at u; exact u

#print axioms sharp_of_compensated
end
end TransportGame.Pool.OneRow
