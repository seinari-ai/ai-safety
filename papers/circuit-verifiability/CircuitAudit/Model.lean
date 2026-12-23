import CircuitAudit.Linear

/-! Full white-box information at a pair of mutable linear readouts.
 All earlier layers are public. The last affine combination and the output
 ReLU are public too. A trace reveals both signed preactivations, hence every
 activation. Reading a scalar permits arbitrary linear combinations of the
 entire weight file, including mixtures of the two banks. -/
namespace CircuitAudit
open Finset Module
noncomputable section

/-- A public feature architecture, its two weight files, and the allowed
 inspection resources. `Network.lean` compiles layered circuits into this form. -/
structure CircuitClass where
  X : Type
  L : Type
  R : Type
  [fx : Fintype X]
  [dx : DecidableEq X]
  [fl : Fintype L]
  [fr : Fintype R]
  left : X → Row (L → ℝ)
  right : X → Row (R → ℝ)
  traces : ℕ
  reads : ℕ

attribute [instance] CircuitClass.fx CircuitClass.dx CircuitClass.fl CircuitClass.fr

namespace CircuitClass
variable (C : CircuitClass)

abbrev W := (C.L → ℝ) × (C.R → ℝ)

def a (x : C.X) : Row C.W := (C.left x).comp (LinearMap.fst ..)
def b (x : C.X) : Row C.W := (C.right x).comp (LinearMap.snd ..)

def trace (w : C.W) (x : C.X) : ℝ × ℝ := (C.a x w, C.b x w)

def hidden (T : Finset C.X) := blind C.a T ⊓ blind C.b T

@[simp] theorem hidden_empty : C.hidden ∅ = ⊤ := by simp [hidden]

theorem hidden_anti {S T : Finset C.X} (h : S ⊆ T) : C.hidden T ≤ C.hidden S :=
  inf_le_inf (blind_anti _ h) (blind_anti _ h)

theorem mem_hidden {v : C.W} {T : Finset C.X} :
    v ∈ C.hidden T ↔ ∀ x ∈ T, C.a x v = 0 ∧ C.b x v = 0 := by
  simp only [hidden, Submodule.mem_inf, mem_blind]
  grind

theorem hidden_insert (x : C.X) (T : Finset C.X) :
    C.hidden (insert x T) = (C.hidden T ⊓ (C.a x).ker) ⊓ (C.b x).ker := by
  ext v
  simp only [C.mem_hidden, Submodule.mem_inf, LinearMap.mem_ker, mem_insert]
  grind

theorem trace_rank (T : Finset C.X) :
    loss ⊤ (C.hidden T) = (rowRank C.a).r T + (rowRank C.b).r T := by
  apply rank_pair
  apply top_unique
  rintro ⟨u,v⟩ _
  exact Submodule.mem_sup.mpr
    ⟨(0,v), mem_blind.mpr fun x _ => map_zero (C.left x),
      (u,0), mem_blind.mpr fun x _ => map_zero (C.right x), by simp⟩

end CircuitClass

/-- The public safety specification. Negative coefficients are allowed:
 a defect can be a missing response, a spurious one, or a discrepancy. -/
structure DefectFamily (C : CircuitClass) where
  u : C.X → ℝ
  v : C.X → ℝ
  margin : C.X → ℝ
  nonneg : ∀ x, 0 ≤ margin x

namespace DefectFamily
variable {C : CircuitClass} (B : DefectFamily C)

def gap (x : C.X) : Row C.W := B.u x • C.a x + B.v x • C.b x

def score (w : C.W) (x : C.X) : ℝ := max (B.gap x w - B.margin x) 0

def Safe (w : C.W) := ∀ x, B.score w x = 0

theorem safe_zero : B.Safe 0 := by
  intro x
  exact max_eq_right (sub_nonpos.mpr (by rw [map_zero]; exact B.nonneg x))

theorem gap_hidden {v : C.W} {T : Finset C.X} (h : v ∈ C.hidden T) {x : C.X} (hx : x ∈ T) :
    B.gap x v = 0 := by
  obtain ⟨ha, hb⟩ := C.mem_hidden.mp h x hx
  simp [gap, ha, hb]

/-- Directions invisible to the signed defect field on the whole input domain. -/
def K := blind B.gap univ

@[simp] theorem mem_K {v : C.W} : v ∈ B.K ↔ ∀ x, B.gap x v = 0 := by simp [K]

/-- Number of independent signed defect directions in `P`. -/
def risk (P : Submodule ℝ C.W) := loss P B.K

/-- Trace rank spent on variations of the weights preserving every gap. -/
def nuisance (T : Finset C.X) := loss B.K (C.hidden T)

theorem nuisance_mono {S T : Finset C.X} (h : S ⊆ T) : B.nuisance S ≤ B.nuisance T :=
  loss_anti _ (C.hidden_anti h)

theorem accounting (T : Finset C.X) :
    B.risk (C.hidden T) + ((rowRank C.a).r T + (rowRank C.b).r T) =
      B.risk ⊤ + B.nuisance T := by
  have h := loss_chain (⊤ : Submodule ℝ C.W) (C.hidden T) B.K
  have g := loss_chain (⊤ : Submodule ℝ C.W) B.K (C.hidden T)
  rw [inf_comm, top_inf_eq] at h
  rw [top_inf_eq] at g
  rw [← C.trace_rank]
  unfold risk nuisance
  omega

end DefectFamily

/-- Arbitrary branching and early termination; both resources are bounded
 along *every* branch. A trace can be requested at any legal input. -/
inductive Plan (C : CircuitClass) : ℕ → ℕ → Type where
  | stop {p q} (accept : Prop) : Plan C p q
  | read {p q} (f : Row C.W) (next : ℝ → Plan C p q) : Plan C p (q+1)
  | inspect {p q} (x : C.X) (next : ℝ × ℝ → Plan C p q) : Plan C (p+1) q

abbrev BoundedWhiteBoxAuditor (C : CircuitClass) := Plan C C.traces C.reads

def Plan.run {C : CircuitClass} {p q : ℕ} (V : Plan C p q) (w : C.W) : Prop :=
  match V with
  | .stop accepted => accepted
  | .read f next => (next (f w)).run w
  | .inspect x next => (next (C.trace w x)).run w

def CertifiesZeroDefect (C : CircuitClass) (B : DefectFamily C) (V : BoundedWhiteBoxAuditor C) :=
  ∀ w, V.run w ↔ B.Safe w

end
end CircuitAudit
