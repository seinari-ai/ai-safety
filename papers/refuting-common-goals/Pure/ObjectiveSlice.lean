import Pure.ObjectiveMass

/-! Discrete thick slices of three-dimensional flags. A strip transverse to
one slicing direction cuts out one interval in each slice. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real
noncomputable section

abbrev F := Flag 2

def Wedge (S : Finset F) (δ h : ℝ) := ∃ g H : F → ℝ, ∀ p ∈ S, |g p| ≤ 1 ∧ h ≤ |H p| ∧ |H p| ≤ 2*h ∧
  ∀ q ∈ S, p ≠ q → |offset p q| < δ → |1+H p*(q.x 0-p.x 0+g p*(q.x 1-p.x 1))| < 1/8

def WideWedge (d : ℝ) := ∀ A : ℝ, ∃ S : Finset F, S.Nonempty ∧ (∀ p ∈ S, p.unit) ∧
  A ≤ log S.card ∧ ∃ h : ℝ, 0 < h ∧ Wedge S (rad (log S.card/d) 1) h

def Leak (S : Finset F) (δ l : ℝ) := ∃ g : F → ℝ, ∀ p ∈ S, |g p| ≤ 1 ∧
  ∀ q ∈ S, |offset p q| < δ → |q.x 0-p.x 0+g p*(q.x 1-p.x 1)| ≤ l

def planeSum (φ : ℝ → ℝ) (Q B : Finset F) (x y g s z f : F → ℝ) (w b : ℝ) :=
  ∑ p ∈ B, ∑ q ∈ Q, φ ((y q-s p*x q-z p-w*f p*g q)/b)

def Planar := ∃ (φ : ℝ → ℝ) (C : ℝ) (k : ℕ), 0 < C ∧ (∀ t, 0 ≤ φ t) ∧ (∀ t, φ t ≤ 1) ∧
    (∀ t, |t| ≤ 1/16 → φ t = 1) ∧ (∀ t, 1 ≤ |t| → φ t = 0) ∧
    ∀ (Q B : Finset F) (x y g s z f : F → ℝ) (w P : ℝ),
      (∀ q ∈ Q, |x q| ≤ 1 ∧ |y q| ≤ 1 ∧ |g q| ≤ 1) →
      (∀ p ∈ B, |s p| ≤ 1 ∧ |z p| ≤ 4 ∧ |f p| ≤ 1) → 0 < w → w ≤ 1 → 0 ≤ P →
      (∀ X Y : ℝ, ((Q.filter (fun q => |x q-X| ≤ 10*w ∧ |y q-Y| ≤ 10*w)).card:ℝ) ≤ P) →
      (planeSum φ Q B x y g s z f w w - 2*planeSum φ Q B x y g s z f w (w/2))^2 * w ≤
        C*(1+|log w|)^k * Q.card * P *
          (∑ p ∈ B, ∑ q ∈ B, if |s p-s q| ≤ 100*w ∧ |z p-z q| ≤ 100*w then (1:ℝ) else 0)

def TerminalBound := ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧ ∀ (S : Finset F) (δ l P L : ℝ),
  (∀ p ∈ S, p.unit) → 0 < δ → 32*δ < l → l ≤ 1 → 0 ≤ P → P ≤ L → (S.card:ℝ) ≤ L →
  (∀ r, δ ≤ r → r ≤ l → mass S r r 1 ≤ P*r^2) →
  (∀ r, δ ≤ r → r ≤ 1 → mass S 1 r r ≤ L*r^2) → Leak S δ l →
  (∑ p ∈ S, ((S.filter (fun q => |offset p q| < δ)).card:ℝ))^2 ≤
    C*(1+|log δ|)^k*δ^2*S.card^2*P*L

end
end ObjectiveTransport.Triple.CPZProof.Slice
