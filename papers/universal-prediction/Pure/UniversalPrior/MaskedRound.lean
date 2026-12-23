import Pure.UniversalPrior.Masked

namespace UniversalPrior.Masked
open Weak
def sprevious (W : System) (B : SBatches) (i : ℕ) (v : Round) (j : ℕ) : Set Path :=
  {α | ∃ k < j, α ∉ sclear W i (B i v k)}

def sthick (W : System) (i : ℕ) (d : ℝ) (A : Set Path) (x : Word) :=
  (1-W.slack i/d) * mass W (Weak.cyl x) ≤ mass W (A ∩ Weak.cyl x)

structure SReady (W : System) (M : Word → ℝ) (a : Program) (T K : Event) (B : SBatches) : Prop where
  legal : Legal W T K
  paid : ∀ i v y, K i v y → charge W M i v y
  one : ∀ i v j, (B i v j).length ≤ 1
  shape : ∀ i v j h, h ∈ B i v j → h.1.length = depth W i v j ∧ h.1.length + W.gap ≤ h.2.1
  aligned : ∀ i v j h, h ∈ B i v j → W.period ∣ h.2.1
  positive : ∀ i v j h, h ∈ B i v j → 0 < W.μ h.1
  mask : ∀ i v j h, h ∈ B i v j → mass W (masked h) ≤ W.slack i/16 * mass W (Weak.cyl h.1)
  high : ∀ i v j h, h ∈ B i v j → ∀ l, answer W a i v j l →
    sthick W i 4 (closedList l ∩ zone K i v) h.1
  prior : ∀ i v j h, h ∈ B i v j →
    mass W (sprevious W B i v j ∩ domain h) ≤ W.slack i/8 * mass W (Weak.cyl h.1)
  found : ∀ i v j l, answer W a i v j l → ∀ x : Word, x.length = depth W i v j → v.1 <+: x → 0 < W.μ x →
    sthick W i 16 (closedList l ∩ sremnant W K B i v) x → ∃ h, h ∈ B i v j
  survived : ∀ i v j h, h ∈ B i v j → ∀ α ∈ sremnant W K B i v ∩ domain h,
    T i v (pref α h.2.1) ∧ ¬ charge W M i v (pref α h.2.1)


end UniversalPrior.Masked
