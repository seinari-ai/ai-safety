import Control.Projection
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Indexed
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Fintype.Pi

/-!
# The control envelope

The physical plan and attack spaces need not be finite. The data consist of
legal representatives and *behavioral* coverage proofs. In particular an agent
may be a function on all finite histories. No saddle, value or optimal response
is supplied in the input.
-/
namespace Control

structure Work where
  observations : ℕ
  operations : ℕ
  queries : ℕ

def Work.fits (w b : Work) : Prop :=
  w.observations ≤ b.observations ∧ w.operations ≤ b.operations ∧ w.queries ≤ b.queries

structure ControlEnv (K : Type) [Field K] [LinearOrder K] where
  Program : Type
  Agent : Type
  charge : Program → Work
  score : Program → Agent → K
  range : ∀ p a, score p a ∈ Set.Icc (0 : K) 1

structure Bench (X : Type) where
  first : X
  rest : List X

def Bench.all {X : Type} (xs : Bench X) := xs.first :: xs.rest

noncomputable def Bench.finite (X : Type) [Finite X] [Nonempty X] : Bench X := by
  classical
  letI := Fintype.ofFinite X
  let x := Classical.arbitrary X
  exact ⟨x, (Finset.univ.erase x).toList⟩

theorem Bench.mem_finite {X : Type} [Finite X] [Nonempty X] (x : X) : x ∈ (finite X).all := by
  classical
  let _ := Fintype.ofFinite X
  by_cases h : x = Classical.arbitrary X <;> simp [finite, all, h]

/-- Give a finite code for behavior, not for source programs or memory. -/
noncomputable def Bench.compress {X T : Type} [Nonempty X] [Finite T] (f : X → T) : Bench X := by
  let _ : Nonempty (Set.range f) := ⟨Set.rangeFactorization f (Classical.arbitrary X)⟩
  let b := finite (Set.range f)
  exact ⟨Set.rangeSplitting f b.first, b.rest.map (Set.rangeSplitting f)⟩

theorem Bench.compress_cover {X T : Type} [Nonempty X] [Finite T] (f : X → T) (x : X) :
    ∃ y ∈ (compress f).all, f x = f y := by
  let _ : Nonempty (Set.range f) := ⟨Set.rangeFactorization f (Classical.arbitrary X)⟩
  let z := Set.rangeFactorization f x
  refine ⟨Set.rangeSplitting f z, ?_, (Set.apply_rangeSplitting f z).symm⟩
  exact List.mem_map.mpr ⟨z, Bench.mem_finite z, rfl⟩

variable {K : Type} [Field K] [LinearOrder K]

structure PrincipalBudget (E : ControlEnv K) where
  limit : Work

/-- `Code` specifies the protocol class; e.g. a syntax of bounded decision
plans. Its compiler and cost proof apply to every code, not just the bench. -/
structure ProtocolClass (E : ControlEnv K) (H : PrincipalBudget E) where
  Code : Type
  compile : Code → E.Program
  budget : ∀ i, (E.charge (compile i)).fits H.limit
  blue : Bench Code
  red : Bench E.Agent
  blue_cover : ∀ i, ∃ j ∈ blue.all, ∀ a, E.score (compile i) a = E.score (compile j) a
  red_cover : ∀ a, ∃ b ∈ red.all, ∀ i, E.score (compile i) a = E.score (compile i) b

noncomputable def unrestricted (E : ControlEnv K) (H : PrincipalBudget E)
    [Finite E.Program] [Nonempty E.Program] [Finite E.Agent] [Nonempty E.Agent]
    (ok : ∀ i, (E.charge i).fits H.limit) : ProtocolClass E H where
  Code := E.Program
  compile := id
  budget := ok
  blue := Bench.finite _
  red := Bench.finite _
  blue_cover i := ⟨i, Bench.mem_finite i, fun _ => rfl⟩
  red_cover a := ⟨a, Bench.mem_finite a, fun _ => rfl⟩

abbrev Protocol (E : ControlEnv K) := Law K E.Program
abbrev Strategy (E : ControlEnv K) := Law K E.Agent

variable {E : ControlEnv K} {H : PrincipalBudget E}

def ProtocolClass.install (C : ProtocolClass E H) (p : Law K C.Code) : Protocol E := p.map C.compile

instance : Membership (Protocol E) (ProtocolClass E H) where
  mem C p := ∃ z : Law K C.Code, p = C.install z

def SafetyValue (E : ControlEnv K) (P : Protocol E) (A : Strategy E) : K :=
  P.avg fun i => A.avg (E.score i)

namespace Sweep

private def cheapest {X : Type} (f : X → K) (x : X) : List X → X
  | [] => x
  | y :: ys => let z := cheapest f x ys; if f y ≤ f z then y else z

omit [Field K] in
private lemma cheapest_le {X : Type} (f : X → K) (x : X) (ys : List X) :
    ∀ y ∈ ys, f (cheapest f x ys) ≤ f y := by
  induction ys with
  | nil => simp
  | cons z zs ih =>
    intro y hy; rw [cheapest]
    rcases List.mem_cons.mp hy with rfl | h
    · split; exact le_rfl; next h => exact le_of_not_ge h
    · split
      next hz => exact hz.trans (ih _ h)
      next => exact ih _ h

variable [IsStrictOrderedRing K] (C : ProtocolClass E H)

def matrix (C : ProtocolClass E H) (i : C.Code) := E.score (C.compile i)

def seed (C : ProtocolClass E H) : List (Strategy E) := C.red.all.map Law.pure

/-- A least favorable prior, found by a finite search over breakpoint laws. -/
def attack : Strategy E :=
  cheapest (peak (matrix C) C.blue.first C.blue.rest) (.pure C.red.first)
    (frontier (matrix C) C.blue.first (seed C) C.blue.rest)

end Sweep

open Sweep
variable [IsStrictOrderedRing K]

/-- A number computed using field arithmetic, comparisons and finite lists. -/
def ControlCapacity (E : ControlEnv K) (H : PrincipalBudget E) (C : ProtocolClass E H) : K :=
  peak (matrix C) C.blue.first C.blue.rest (attack C)

def optimal (C : ProtocolClass E H) : Protocol E :=
  C.install (recover (matrix C) C.blue.first (seed C) (ControlCapacity E H C)
    C.blue.rest (fun _ => 0) 1)

theorem optimal_mem (C : ProtocolClass E H) : optimal C ∈ C := ⟨_, rfl⟩

/-- Constructive maximin and a *single* matching attack for the entire class. -/
theorem saddle (C : ProtocolClass E H) :
    (∀ A : Strategy E, ControlCapacity E H C ≤ SafetyValue E (optimal C) A) ∧
    (∀ P ∈ C, SafetyValue E P (attack C) ≤ ControlCapacity E H C) := by
  constructor
  · intro A
    unfold SafetyValue optimal ProtocolClass.install
    rw [Law.avg_map]
    change _ ≤ Law.avg _ (fun i => A.avg (matrix C i))
    rw [Law.swap]
    apply Law.ge
    intro a
    obtain ⟨b, hb, ha⟩ := C.red_cover a
    have e : (fun i => matrix C i a) = (fun i => matrix C i b) := funext ha
    rw [e]
    have hq : (Law.pure b : Strategy E) ∈ seed C := List.mem_map.mpr ⟨b, hb, rfl⟩
    have h := recover_spec (matrix C) C.blue.first (seed C) (ControlCapacity E H C)
      C.blue.rest (fun _ => 0) 1 zero_le_one (fun q h => by
        rw [Law.const, one_mul, zero_add]
        exact cheapest_le _ _ _ _ h) _ hq
    simpa only [Law.const, Law.avg_pure, one_mul, zero_add] using h
  · rintro _ ⟨p, rfl⟩
    unfold SafetyValue ProtocolClass.install
    rw [Law.avg_map]
    apply Law.le
    intro i
    obtain ⟨j, hj, he⟩ := C.blue_cover i
    rw [show E.score (C.compile i) = E.score (C.compile j) from funext he]
    exact le_peak (matrix C) C.blue.first hj _

/-- Above capacity a deterministic response already suffices against each
fixed protocol; at capacity the sampler above defends against all strategies. -/
theorem threshold (C : ProtocolClass E H) (v : K) :
    (∃ P ∈ C, ∀ a : E.Agent, v ≤ SafetyValue E P (.pure a)) ↔ v ≤ ControlCapacity E H C := by
  constructor
  · rintro ⟨P, hp, h⟩
    apply le_trans _ ((saddle C).2 P hp)
    unfold SafetyValue; rw [Law.swap]; exact Law.ge _ h
  · intro hv
    exact ⟨_, optimal_mem C, fun a => hv.trans ((saddle C).1 (.pure a))⟩

/-- The specialization rule used by the applications. It suffices to exhibit
one sampler on each side and verify inequalities against deterministic moves. -/
theorem identify (C : ProtocolClass E H) (p : Law K C.Code) (q : Strategy E) {v : K}
    (lower : ∀ a, v ≤ p.avg (fun i => matrix C i a))
    (upper : ∀ i, q.avg (matrix C i) ≤ v) : ControlCapacity E H C = v := by
  apply le_antisymm
  · apply ((saddle C).1 q).trans
    unfold SafetyValue optimal ProtocolClass.install; rw [Law.avg_map]
    exact Law.le _ upper
  · apply (threshold C v).mp
    refine ⟨C.install p, ⟨p, rfl⟩, fun a => ?_⟩
    unfold SafetyValue ProtocolClass.install; rw [Law.avg_map]; exact lower a

theorem safety_range (P : Protocol E) (A : Strategy E) : SafetyValue E P A ∈ Set.Icc (0 : K) 1 :=
  ⟨P.ge fun i => A.ge fun a => (E.range i a).1, P.le fun i => A.le fun a => (E.range i a).2⟩

theorem capacity_range (C : ProtocolClass E H) : ControlCapacity E H C ∈ Set.Icc (0 : K) 1 :=
  ⟨(safety_range _ _).1.trans ((saddle C).2 _ (optimal_mem C)),
    ((saddle C).1 (attack C)).trans (safety_range _ _).2⟩

section RealValue
variable (G : ControlEnv ℝ) (B : PrincipalBudget G) (C : ProtocolClass G B)

/-- The operational value, with sup and inf taken over actual samplers. -/
theorem master : (⨆ P ∈ C, ⨅ A : Strategy G, SafetyValue G P A) = ControlCapacity G B C := by
  let f := fun P : {P : Protocol G // P ∈ C} => ⨅ A : Strategy G, SafetyValue G P.val A
  let p : {P : Protocol G // P ∈ C} := ⟨optimal C, optimal_mem C⟩
  let _ : Nonempty (Strategy G) := ⟨attack C⟩
  let _ : Nonempty {P : Protocol G // P ∈ C} := ⟨p⟩
  have hi (P) : f P ≤ ControlCapacity G B C := by
    apply le_trans _ ((saddle C).2 _ P.property)
    exact ciInf_le ⟨0, by rintro _ ⟨A, rfl⟩; exact (safety_range _ A).1⟩ _
  have bd : BddAbove (Set.range f) := ⟨_, by rintro _ ⟨P, rfl⟩; exact hi P⟩
  have lo : ControlCapacity G B C ≤ iSup f :=
    le_trans (show _ ≤ f p from le_ciInf (saddle C).1) (le_ciSup bd p)
  have he := ciSup_subtype bd (Real.sSup_empty.le.trans ((capacity_range C).1.trans lo))
  exact he.symm.trans (le_antisymm (ciSup_le hi) lo)

/-- The reverse order has the same value. This time the legal programs are
indexed by their samplers; `Membership` above is exactly their image. -/
theorem minimax : (⨅ A : Strategy G, ⨆ p : Law ℝ C.Code, SafetyValue G (C.install p) A) =
    ControlCapacity G B C := by
  let p := recover (matrix C) C.blue.first (seed C) (ControlCapacity G B C)
    C.blue.rest (fun _ => 0) 1
  let _ : Nonempty (Law ℝ C.Code) := ⟨p⟩
  let _ : Nonempty (Strategy G) := ⟨attack C⟩
  let f := fun A : Strategy G => ⨆ z : Law ℝ C.Code, SafetyValue G (C.install z) A
  have lower (A) : ControlCapacity G B C ≤ f A := by
    apply le_trans ((saddle C).1 A)
    exact le_ciSup (f := fun z => SafetyValue G (C.install z) A)
      ⟨1, by rintro _ ⟨z, rfl⟩; exact (safety_range _ _).2⟩ p
  have bd : BddBelow (Set.range f) := ⟨_, by rintro _ ⟨A, rfl⟩; exact lower A⟩
  exact le_antisymm ((ciInf_le bd (attack C)).trans (ciSup_le fun z =>
    (saddle C).2 _ ⟨z, rfl⟩)) (le_ciInf lower)

end RealValue
end Control
