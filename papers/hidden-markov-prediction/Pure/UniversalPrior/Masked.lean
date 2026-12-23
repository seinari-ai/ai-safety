import Pure.UniversalPrior.MaskedVariable

/-! A row-selected trial. The law can have zero cylinders. The geometry
controls all positive cylinders and the reserve guaranteed at a late stamp. -/
namespace UniversalPrior.Masked
open Weak MeasureTheory Filter

structure System where
  μ : Word → ℝ
  src : Source μ
  ν : Measure Path
  prob : IsProbabilityMeasure ν
  cylinder : ∀ y, ν.real (Weak.cyl y) = μ y
  support : PrimrecPred (fun y => 0 < μ y)
  x : Bool
  row : Word → Prop
  row_eff : PrimrecPred row
  cell : ℕ → Word → Word
  cell_eff : Primrec₂ cell
  inside : ∀ i y, y ++ [x] <+: cell i y
  len : ∀ i y, (cell i y).length = y.length + span i
  ρ : ℕ → ℝ
  ρ_pos : ∀ i, 0 < ρ i
  ρ_lt : ∀ i, ρ i ≤ 1
  ρ_low : Lower ρ
  ρ_up : Lower (fun i => 1-ρ i)
  ρ_bound : ∃ g : ℕ → ℕ, Primrec g ∧ ∀ k, ρ (g k) ≤ 1/(2:ℝ)^(2*k+5)
  cell_mass : ∀ i y, row y → μ (cell i y) ≤ ρ i * μ y
  good : Word → Prop
  sibling : ℝ
  sib_pos : ∀ y, row y → 0 < μ y → 0 < μ (y++[!x])
  sibling_pos : 0 < sibling
  sib_mass : ∀ y, good y → sibling * μ y ≤ μ (y++[!x])
  slack : ℕ → ℝ
  slack_pos : ∀ i, 0 < slack i
  slack_le : ∀ i, slack i ≤ ρ i
  slack_low : Lower slack
  slack_up : Lower (fun i => 1-slack i)
  gap : ℕ
  base : ℕ
  base_pos : 0 < base
  small : ∀ y, 0 < μ y → 1/(2:ℝ)^(base*y.length) ≤ μ y
  large : ∀ y d, y.length = base*d → μ y ≤ 1/(2:ℝ)^d
  margin : ∀ i, 1/(2:ℝ)^(base*(span i+gap)) ≤ slack i
  period : ℕ
  period_pos : 0 < period
  reserve : ∀ i n (z : Word), z.length + gap ≤ n → period ∣ n →
    slack i * μ z ≤ ν.real (Weak.cyl z ∩ {α | ((row (pref α n) ∧ 0 < μ (pref α n)) ∧ good (pref α n)) ∧
      α ∈ Weak.cyl (cell i (pref α n))})

noncomputable def System.rates (w : System) : Rates w.μ w.x w.cell w.row :=
  variableRates w.μ w.src w.support w.x w.cell w.cell_eff w.inside w.row w.sib_pos

instance (w : System) : IsProbabilityMeasure w.ν := w.prob
noncomputable def mass (w : System) (s : Set Path) := w.ν.real s
noncomputable def scale (w : System) (i k : ℕ) := w.rates.scale i k
noncomputable def price (w : System) (i : ℕ) := 16*w.ρ i

noncomputable def restart (w : System) (v : Round) (y : Word) : Round := (y++[!w.x],w.rates.next v.2 y)
def reach (w : System) (K : Event) (i : ℕ) := Relation.ReflTransGen
  (fun v u => ∃ y, K i v y ∧ u = restart w v y) initial

def charge (w : System) (M : Word → ℝ) (i : ℕ) (v : Round) (y : Word) :=
  price w i * scale w i v.2 * w.μ y < M (y++[w.x])

def live (w : System) (y : Word) := w.row y ∧ 0 < w.μ y
structure Legal (w : System) (T K : Event) : Prop where
  root : ∀ i v y, T i v y → v.1 <+: y
  issued : ∀ i v y, K i v y → T i v y
  nested : ∀ i v y z, K i v y → T i v z → y <+: z → y ≠ z → w.cell i y <+: z
  valid : ∀ i v y, T i v y → live w y

def level (w : System) (i : ℕ) (v : Round) : ℕ → ℕ
  | 0 => v.1.length
  | j+1 => w.base * (w.base * (level w i v j + (span i+w.gap)) + 5)

def depth (w : System) (i : ℕ) (v : Round) (j : ℕ) := level w i v (j+1)
def prec (w : System) (i : ℕ) (v : Round) (j : ℕ) := 2^(w.base*(depth w i v j + (span i+w.gap))+5)
def answer (w : System) (a : Program) (i : ℕ) (v : Round) (j : ℕ) (l : List Word) :=
  ∀ᶠ t in atTop, a ((j,prec w i v j),t) = some l

def block (w : System) (i n : ℕ) : Set Path := {α | live w (pref α n) ∧ α ∈ Weak.cyl (w.cell i (pref α n))}
def sban (w : System) (i : ℕ) (h : Mask) := (Weak.cyl h.1 \ block w i h.2.1) \ masked h
def sclear (w : System) (i : ℕ) (l : List Mask) : Set Path := {α | ∀ h ∈ l, α ∉ sban w i h}
def sremnant (w : System) (K : Event) (B : SBatches) (i : ℕ) (v : Round) :=
  zone K i v ∩ {α | ∀ j, α ∈ sclear w i (B i v j)}
end UniversalPrior.Masked
