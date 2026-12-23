import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Convex.Hull
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Frongillo, Kash & Becker, COLT 2016, Question 1

*Open Problem: Property Elicitation and Elicitation Complexity*, PMLR 49:1655–1658.
https://proceedings.mlr.press/v49/frongillo16.pdf (§2, p. 2; §4, p. 3).
Transcription with typography normalized; `R` is the report set, `ℝ` the real line.

> Outcomes/data Y, an arbitrary set, usually Y ⊆ ℝ
> Distributions P, a (typically convex) set of probability measures over Y
> Reports R, the “regression parameters” with which ERM works, usually R ⊆ ℝᵏ
> Property Γ(p), a function Γ : P → R specifying the correct report r = Γ(p) for each dist. p.
> Loss L(r, y), a function L : R × Y → ℝ scoring the inaccuracy of report r given data point y.
> Elicit: a loss L elicits property Γ if:
> ∀ p ∈ P, Γ(p) = argmin_{r∈R} E_{y∼p}[L(r, y)].   (1)
> That is, for all p, the report r = Γ(p) minimizes the expected loss assuming y is drawn from p.
> Elicitable: property Γ is elicitable if some loss elicts it (formerly “ERM-computable”).
> Surrogate: losses L and L′ are (calibrated) surrogates if they elicit the same statistic.
>
> Question 1 Which properties Γ : P → ℝᵏ are elicitable? We ideally would have a geometric
> characterization in terms of the level sets Lᵣ = {p ∈ P : Γ(p) = r} of Γ, as in (Lambert et al.,
> 2008, Theorem 1).

`Elicits` uses equality of the entire argmin set with a singleton. The integrability and
measurability conventions follow Frongillo & Kash, https://arxiv.org/pdf/1506.07212,
§2.1, Definition 2. A report is an arbitrary type; take `Fin k → ℝ` for the question.
-/

noncomputable section
open MeasureTheory Set Module
open scoped Classical lp

namespace Elicitation

variable {Y R ι : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

/-- Outcome functions with well-defined real expectations across the family. -/
def Tests (P : Set (ProbabilityMeasure Y)) : Submodule ℝ (Y → ℝ) where
  carrier := {f | Measurable f ∧ ∀ p : P, Integrable f p.val.toMeasure}
  zero_mem' := ⟨measurable_const, fun _ => integrable_zero _ _ _⟩
  add_mem' := fun hf hg => ⟨hf.1.add hg.1, fun p => (hf.2 p).add (hg.2 p)⟩
  smul_mem' := fun a _ hf => ⟨hf.1.const_smul a, fun p => (hf.2 p).smul a⟩

/-- The loss is curried; its second argument is the outcome. -/
def Elicits (Γ : P → R) (L : R → Y → ℝ) : Prop :=
  (∀ r, L r ∈ Tests P) ∧ ∀ p : P,
    {r | ∀ s, (∫ y, L r y ∂p.val.toMeasure) ≤ ∫ y, L s y ∂p.val.toMeasure} = {Γ p}

def Elicitable (Γ : P → R) : Prop := ∃ L, Elicits Γ L

def cells {D : Type*} (Γ : D → R) (r : R) : Set D := {p | Γ p = r}

/-- Every directed transfer starts in the given source cell. Empty target cells are allowed. -/
structure Move {D : Type*} (C : R → Set D) where
  law : D
  src : R
  dst : R
  origin : law ∈ C src
  different : src ≠ dst

/-- A fixed list of measurable moment coordinates. No reference to the property. -/
def moment (b : ι → Tests P) (p : P) (i : ι) : ℝ :=
  ∫ y, (b i).val y ∂p.val.toMeasure

/-- Each report sees a finite set of coordinates, with an integer change of units. -/
structure Panel (R ι : Type*) where
  seen : R → Finset ι
  scale : R → ℕ

def axis {I : Type*} (i : I) : ℓ¹(I, ℝ) := lp.single 1 i 1

def block {D : Type*} (m : D → ι → ℝ) (A : Panel R ι) (p : D) (r : R) : ℓ¹(R × ι, ℝ) :=
  ((A.scale r : ℝ) + 1) • ∑ i ∈ A.seen r, m p i • axis (r, i)

def transfer {D : Type*} {C : R → Set D} (m : D → ι → ℝ) (A : Panel R ι) (e : Move C) :
    ℓ¹(R × ι, ℝ) := block m A e.law e.dst - block m A e.law e.src

/-- Can positive integer dilations keep every convex mixture away from the origin? -/
def Unbalanced {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : I → E) : Prop :=
  ∃ n : I → ℕ, (0 : E) ∉ closure (convexHull ℝ (range fun i => ((n i : ℝ) + 1) • v i))

/-- The test uses the moment geometry of the laws and the cells, with discrete choices. -/
def NoCancellation {D : Type*} (m : D → ι → ℝ) (C : R → Set D) : Prop :=
  ∃ A : Panel R ι, Unbalanced (transfer (C := C) m A)

/-- Fix the coordinates before the property is specified. `Proof` also proves basis independence. -/
def Geometry (P : Set (ProbabilityMeasure Y)) (C : R → Set P) : Prop :=
  NoCancellation (moment (P := P) (Basis.ofVectorSpace ℝ (Tests P))) C

/-- COLT 2016, §4, Q1, with the right-hand side supplied by our answer. -/
def QuestionOne (P : Set (ProbabilityMeasure Y)) (k : ℕ) : Prop :=
  ∀ Γ : P → (Fin k → ℝ), Elicitable Γ ↔ Geometry P (cells Γ)

end Elicitation
