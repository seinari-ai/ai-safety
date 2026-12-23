import Pure.UniversalPrior.WeakEnum

/-! Paid cuts in a round launch independent trials rooted at the other child.
The second coordinate records the number of previous restarts. -/
namespace UniversalPrior.Weak
abbrev Round := Word × ℕ
abbrev Event := ℕ → Round → Word → Prop
abbrev Batches := ℕ → Round → ℕ → List Hole

def initial : Round := ([],0)
def restart (v : Round) (y : Word) : Round := (y++[true],v.2+1)
def span (i : ℕ) := 2*i+6
def early (i : ℕ) (y : Word) := y ++ bits (span i) 0
noncomputable def ρ (i : ℕ) : ℝ := 1/(2:ℝ)^(span i)
noncomputable def price (i : ℕ) : ℝ := 16*ρ i
noncomputable def scale (i k : ℕ) : ℝ := (2*(1-ρ i))^k

def reach (K : Event) (i : ℕ) := Relation.ReflTransGen (fun v w => ∃ y, K i v y ∧ w = restart v y) initial

structure Legal (T K : Event) : Prop where
  root : ∀ i v y, T i v y → v.1 <+: y
  issued : ∀ i v y, K i v y → T i v y
  nested : ∀ i v y z, K i v y → T i v z → y <+: z → y ≠ z → early i y <+: z

def charge (M : Word → ℝ) (i : ℕ) (v : Round) (y : Word) :=
  price i * scale i v.2 * FairCoin.law y < M (y++[false])

def depth (i : ℕ) (v : Round) (j : ℕ) := v.1.length + (span i + 5)*(j+1)

def ban (i : ℕ) (h : Hole) : Set Path := cyl h.1 \ {α | α ∈ cyl (early i (pref α h.2))}

def clear (i : ℕ) (l : List Hole) : Set Path := {α | ∀ h ∈ l, α ∉ ban i h}

def zone (K : Event) (i : ℕ) (v : Round) : Set Path :=
  cyl v.1 ∩ {α | ∀ y, K i v y → α ∉ cyl y}

def remnant (K : Event) (B : Batches) (i : ℕ) (v : Round) : Set Path :=
  zone K i v ∩ {α | ∀ j, α ∈ clear i (B i v j)}

def thick (i : ℕ) (A : Set Path) (x : Word) :=
  (1-ρ i/4) * mass (cyl x) ≤ mass (A ∩ cyl x)

structure Ready (M : Word → ℝ) (P : ℕ → Set Path) (T K : Event) (B : Batches) : Prop where
  legal : Legal T K
  paid : ∀ i v y, K i v y → charge M i v y
  one : ∀ i v j, (B i v j).length ≤ 1
  shape : ∀ i v j h, h ∈ B i v j → h.1.length = depth i v j ∧ h.1.length ≤ h.2
  high : ∀ i v j h, h ∈ B i v j → thick i
    ((P j ∩ zone K i v) ∩ clear i (past (B i v) j)) h.1
  found : ∀ i v j (x : Word), x.length = depth i v j → v.1 <+: x →
    thick i (P j ∩ remnant K B i v) x → ∃ h, h ∈ B i v j
  survived : ∀ i v j h, h ∈ B i v j → ∀ α ∈ remnant K B i v ∩ cyl h.1,
    T i v (pref α h.2) ∧ ¬ charge M i v (pref α h.2)

theorem ρ_pos (i : ℕ) : 0 < ρ i := by unfold ρ; positivity

theorem ρ_le (i : ℕ) : ρ i ≤ 1/64 := by
  apply one_div_le_one_div_of_le (by norm_num)
  exact (by norm_num : (64:ℝ) ≤ 2^6).trans (pow_le_pow_right₀ (by norm_num) (by unfold span; omega))

theorem early_length (i : ℕ) (y : Word) : (early i y).length = y.length + span i := by simp [early]

end UniversalPrior.Weak
