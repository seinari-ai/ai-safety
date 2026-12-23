import Pure.UniversalPrior.HiddenFrom
import Pure.UniversalPrior.JointPrefix
import Pure.UniversalPrior.UniversalShift

/-! Component histories inside an observed cylinder. The posterior is for
its state at the fixed cut, summed over all subsequent latent trajectories. -/
namespace UniversalPrior
open Weak Primrec Finset
open scoped Classical

/-- Randomness under the component bounds the entire mixture in component
units. The constant can depend on the history. -/
theorem MuRandom.posterior {ν μ : Word → ℝ} {α : Path} (hr : MuRandom ν α)
    (hμ : Source μ) (y : Word) {w : ℝ} (hw : 0 < w) :
    ∃ d : ℝ, 0 < d ∧ ∀ n, d * μ (y++pref α n) ≤ w * ν (pref α n) := by
  have sem : Semimeasure (fun z => μ (y++z)) := by
    refine ⟨fun _ => hμ.nonneg _,?_,fun z => ?_⟩
    · simpa using (hμ.semi.kraft (F := {y}) (by simp : IsAntichain List.IsPrefix (↑({y} : Finset Word) : Set Word)))
    · simp only [← List.append_assoc]; exact (hμ.step _).le
  obtain ⟨C,hC,h⟩ := hr _ sem (hμ.lower.pull (list_append.comp (const y) .id))
  refine ⟨w/C,div_pos hw hC,fun n => ?_⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ hC]
  exact (mul_le_mul_of_nonneg_left (h n) hw.le).trans_eq (by ring)

namespace Hidden
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

theorem lowerOpens : Relative.LowerOpens (coin c) := fun {_} _ {_} h =>
  CylinderLaw.lower_opens (ν := coin c) (cyl_mass c) (source c).lower h

variable {s : S} {y : Word} {α : Path}

theorem joint_mixture (hp : 0 < flow c y s) (hj : Masked.Joint (coin (fromState c s)) α) :
    Masked.Joint (coin c) (prepend y α) ∧
      ∃ d : ℝ, 0 < d ∧ ∀ n, d * law c (y ++ pref α n) ≤ flow c y s * future c s (pref α n) := by
  have hr := CylinderLaw.random (ν := coin (fromState c s)) (cyl_mass _) (source _) hj.1
  refine ⟨hj.prepend y hp ?_ (lowerOpens _) (lowerOpens _),?_⟩
  · intro z; rw [cyl_mass,cyl_mass,law_from,mul_comm]; exact dominate c y s z
  · simpa only [law_from] using hr.posterior (source c) y hp

theorem raw_mixture (hp : 0 < flow c y s) (hj : Masked.Joint (coin (fromState c s)) α) :
    ∃ d : ℝ, 0 < d ∧ ∀ n, d * raw (future c s) α n ≤ raw (law c) (prepend y α) (y.length+n) := by
  obtain ⟨d,hd,le⟩ := (joint_mixture c hp hj).2
  have hr := CylinderLaw.random (ν := coin (fromState c s)) (cyl_mass _) (source _) hj.1
  have pos (n) : 0 < future c s (pref α n) := by rw [← law_from]; exact hr.support _
  refine ⟨d,hd,fun n => ?_⟩
  have p := (mul_pos hp (pos n)).trans_le (dominate c y s _)
  rw [raw_shift,raw,raw,← mul_div_assoc,div_le_div_iff₀ (pos n) p]
  calc
    _ = (d * law c (y++pref α n)) * future c s (pref α (n+1)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right (le n) (pos _).le).trans
      ((mul_right_comm _ _ _).le.trans (mul_le_mul_of_nonneg_right (dominate c y s _) (pos n).le))

#print axioms law_from
#print axioms joint_mixture
#print axioms raw_mixture
end Hidden
end UniversalPrior
