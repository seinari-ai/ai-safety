import Pure.UniversalPrior.MaskedRates

namespace UniversalPrior.Masked
open Primrec Weak Atomless
variable (w : System)

theorem lower_scale : Lower (fun z : Request => scale w z.1 z.2.1.2) := w.rates.eff

theorem re_charge {M : Word → ℝ} (hm : Lower M) :
    REPred (fun z : ℕ × Round × Word => charge w M z.1 z.2.1 z.2.2) := by
  have rate : Lower (fun z : Request => (scale w z.1 z.2.1.2)⁻¹) := w.rates.inv
  have inv := (w.ρ_up.inv w.ρ_pos).pull (fst (β := Round × Word))
  refine (re_scaled (w.src.upper.pull (snd.comp snd)) (inv.mul (rate.mul
    (hm.pull (list_concat.comp (snd.comp snd) (const w.x))))) (const 16) (const 1)).of_eq fun z => ?_
  simp only [Nat.cast_ofNat,Nat.cast_one,one_mul,charge,price]
  rw [lt_inv_mul_iff₀ (w.ρ_pos _),lt_inv_mul_iff₀ (scale_pos w _ _)]
  ring_nf

#print axioms re_charge
end UniversalPrior.Masked
