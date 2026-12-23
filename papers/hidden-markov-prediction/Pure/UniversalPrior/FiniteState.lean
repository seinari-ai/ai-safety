import Pure.UniversalPrior.SourceNext
import Pure.UniversalPrior.PathMeasure

/-! An observable finite-state binary source. The state is a function of
the prefix even on null cylinders. Support is decidable for each fixed
chain by tabulating which of its finitely many transitions are positive. -/
namespace UniversalPrior.FiniteState
open Primrec Weak MeasureTheory
open scoped Classical

structure Chain (S : Type) [Fintype S] [Primcodable S] where
  initial : S
  update : S → Bool → S
  step : S → Bool → ℝ
  comp : Lower (fun z : S × Bool => step z.1 z.2)
  sum : ∀ s, step s false + step s true = 1

variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

def fromState (s : S) := { c with initial := s }
def state (x : Word) := x.foldl c.update c.initial
noncomputable def law (c : Chain S) : Word → ℝ
  | [] => 1
  | b::y => law (fromState c (c.update c.initial b)) y * c.step c.initial b

structure Recurrent : Prop where
  split : ∀ b, 0 < c.step c.initial b
  back : ∀ y, 0 < law c y → ∃ z, 0 < law c (y++z) ∧ state c (y++z) = c.initial

theorem step_nonneg (s : S) (b : Bool) : 0 ≤ c.step s b := by
  obtain ⟨_,_,h,_⟩ := c.comp
  exact (val_nonneg _).trans (h (s,b) 0)

theorem step_le (s : S) (b : Bool) : c.step s b ≤ 1 := by
  cases b <;> linarith [c.sum s,step_nonneg c s true,step_nonneg c s false]

@[simp] theorem from_initial : fromState c c.initial = c := rfl
@[simp] theorem from_from (s t : S) : fromState (fromState c s) t = fromState c t := rfl
@[simp] theorem state_nil : state c [] = c.initial := rfl
@[simp] theorem law_nil : law c [] = 1 := by rw [law]

theorem state_append (x y : Word) : state c (x++y) = state (fromState c (state c x)) y := by
  simp [state,fromState,List.foldl_append]

theorem law_append (x y : Word) : law c (x++y) = law (fromState c (state c x)) y * law c x := by
  induction x generalizing c with
  | nil => simp
  | cons b x ih =>
    simp only [List.cons_append,law,ih,mul_assoc]; rfl

theorem state_step (x : Word) (b : Bool) : state c (x++[b]) = c.update (state c x) b := by
  rw [state_append]; rfl

theorem law_step (x : Word) (b : Bool) : law c (x++[b]) = c.step (state c x) b * law c x := by
  rw [law_append,law,law_nil,one_mul]; rfl

theorem prim_state : Primrec (state c) :=
  list_foldl (h := fun (_ : Word) p => c.update p.1 p.2) .id (const c.initial)
    ((dom_finite (Function.uncurry c.update)).comp snd).to₂

theorem source : Source (law c) :=
  PrefixKernel.source (law_nil c) (law_step c) (fun x => c.sum (state c x))
    (c.comp.pull (((prim_state c).comp fst).pair snd))

theorem support : PrimrecPred (fun y => 0 < law c y) := by
  let f (s : S × Bool) (b : Bool) := (c.update s.1 b,s.2 && decide (0 < c.step s.1 b))
  let run (x : Word) := x.foldl f (c.initial,true)
  have hr : Primrec run := list_foldl (h := fun (_ : Word) p => f p.1 p.2)
    .id (const (c.initial,true)) ((dom_finite (Function.uncurry f)).comp snd).to₂
  have eq (y : Word) : (run y).1 = state c y ∧ ((run y).2 = true ↔ 0 < law c y) := by
    induction y using List.reverseRecOn with
    | nil => simp [run]
    | append_singleton y b ih =>
      have e : run (y++[b]) = f (run y) b := by simp [run,List.foldl_append]
      simp only [e,f,ih.1,Bool.and_eq_true,ih.2,decide_eq_true_eq,law_step,state_step,true_and]
      exact ⟨fun h => mul_pos h.2 h.1,fun h => ⟨pos_of_mul_pos_right h (step_nonneg _ _ _),
        pos_of_mul_pos_left h ((source c).nonneg _)⟩⟩
  exact (Primrec.eq.comp (snd.comp hr) (const true)).of_eq fun y => (eq y).2

noncomputable def coin : Measure Path := (source c).paths
instance : IsProbabilityMeasure (coin c) := by unfold coin; infer_instance

theorem cyl_mass (x : Word) : (coin c).real (Weak.cyl x) = law c x := (source c).cyl_mass x

#print axioms source
#print axioms support
end UniversalPrior.FiniteState
