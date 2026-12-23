import Pure.UniversalPrior.HiddenLaw

namespace UniversalPrior.Hidden
open Primrec Finset
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

noncomputable def fromState (s : S) : Chain S := { c with
  initial := fun t => if s = t then 1 else 0
  init_sum := by simp
  init_comp := by
    let a := fun t : S => if s = t then ((1,0) : ℕ × ℕ) else (0,0)
    have e (t) : val (a t) = if s = t then 1 else 0 := by unfold a; split <;> simp [val]
    exact ⟨_,(dom_finite a).comp fst,fun t _ => (e t).le,fun t _ h => ⟨0,h.trans_eq (e t).symm⟩⟩ }

theorem kernel_from (s t : S) (x : Word) (u : S) : kernel (fromState c s) t x u = kernel c t x u := by
  induction x generalizing t with
  | nil => rfl
  | cons b x ih => simp only [kernel,ih]; rfl

theorem flow_from (s : S) (x : Word) (t : S) : flow (fromState c s) x t = kernel c s x t := by
  simp only [flow,kernel_from]; simp [fromState]

theorem law_from (s : S) (x : Word) : law (fromState c s) x = future c s x := by
  simp only [law,flow_from,future]

theorem dominate (y : Word) (s : S) (z : Word) : flow c y s * future c s z ≤ law c (y++z) := by
  rw [law_append]; exact single_le_sum (f := fun t => flow c y t * future c t z)
    (fun t _ => mul_nonneg (flow_nonneg _ _ _) (future_nonneg _ _ _)) (mem_univ s)

end UniversalPrior.Hidden
