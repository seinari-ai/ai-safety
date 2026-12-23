import Pure.TransportTV
import Pure.ControlledBandit

/-! Categorical versions of the binary reset audit and its risk contract. -/
namespace TransportGame.Categorical
open Controlled Filter
open scoped Topology
noncomputable section
variable {A D X G : Type} [Fintype D] {k : ℕ}

/-- The returned symbol, not an indicator event, is available to the next decision. -/
def win (p : A → D → ℝ) : {k : ℕ} → Test A D k → ℝ
  | _, .stop b => if b then 1 else 0
  | _, .ask a f => ∑ d, p a d * win p (f d)

def time (p : A → D → ℝ) : {k : ℕ} → Test A D k → ℝ
  | _, .stop _ => 0
  | _, .ask a f => 1 + ∑ d, p a d * time p (f d)

def report (e : Experiment A D k) (p : A → D → ℝ) := e.avg (win p)
def calls (e : Experiment A D k) (p : A → D → ℝ) := e.avg (time p)

structure Audit (A D : Type) where
  depth : ℕ → ℕ
  tree : ∀ j, Experiment A D (depth j)
  accept : (A → D → ℝ) → ℝ
  expected : (A → D → ℝ) → ℝ

def Audit.Converges (e : Audit A D) (p : A → D → ℝ) :=
  Tendsto (fun j => report (e.tree j) p) atTop (𝓝 (e.accept p)) ∧
  Tendsto (fun j => calls (e.tree j) p) atTop (𝓝 (e.expected p))

def bounded (e : Experiment A D k) : Audit A D where
  depth _ := k
  tree _ := e
  accept := report e
  expected := calls e

theorem bounded_converges (e : Experiment A D k) (p : A → D → ℝ) : (bounded e).Converges p :=
  ⟨tendsto_const_nhds,tendsto_const_nhds⟩

structure Solves [Fintype G] (e : Audit (X × Option G) D) (ε δ B : ℝ) : Prop where
  yes : ∀ K y, Valid K y → Fits K y → e.Converges (law K y) ∧
    e.expected (law K y) ≤ B ∧ 1-δ ≤ e.accept (law K y)
  no : ∀ K y, Valid K y → Far K y ε → e.Converges (law K y) ∧
    e.expected (law K y) ≤ B ∧ e.accept (law K y) ≤ δ

end
end TransportGame.Categorical
