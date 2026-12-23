import Capacity.Prices

/-!
# Marginal accounting in the full observation game

`Terms` fixes the financial and review contract; everything about the
information and the resource interface stays in the original game.
Even the conditional alarm rate may depend on the complete transcript,
provided that the conditional net price on a review is specified.
-/
noncomputable section
namespace Capacity
open Finset Filter ConcreteOversightGame Calendar

variable {A I : Type}

theorem Coin.distribute (r : Coin) (a b c d : ℝ) :
    r.avg (a+b) (c+d) = r.avg a c + r.avg b d := by unfold Coin.avg; ring

theorem Coin.scale (r : Coin) (a b c : ℝ) :
    r.avg (a*b) (a*c) = a * r.avg b c := by unfold Coin.avg; ring

theorem Law.add (l : Law A) (f g : A → ℝ) :
    l.mean (fun a => f a + g a) = l.mean f + l.mean g := by
  induction l <;> simp_all [Law.mean,Coin.distribute]

theorem Law.scale (l : Law A) (x : ℝ) (f : A → ℝ) :
    l.mean (fun a => x * f a) = x * l.mean f := by
  induction l <;> simp_all [Law.mean,Coin.scale]

theorem Kernel.add [Fintype A] (π : Kernel I A) (i : I) (f g : A → ℝ) :
    π.mean i (fun a => f a + g a) = π.mean i f + π.mean i g := by
  simp [Kernel.mean,mul_add,sum_add_distrib]

theorem Kernel.scale [Fintype A] (π : Kernel I A) (i : I) (x : ℝ) (f : A → ℝ) :
    π.mean i (fun a => x * f a) = x * π.mean i f := by
  simp [Kernel.mean,mul_sum,mul_left_comm]

/-- Net work is one on a release and minus the conditional repair load on
an audit. Method, clue, and history do not change the miss rate on that day. -/
structure Terms (G : ConcreteOversightGame) where
  α : ℕ → Coin
  β : ℕ → Coin
  price : ∀ h o d z, (G.gross h o d z).val - G.repair.val * (G.α h o d z).val =
    if G.audited d then -(α h.length).val else 1
  miss : ∀ h o d z u, G.audited d = true → (G.β h o d z u).val = (β h.length).val

namespace Market
variable {G : ConcreteOversightGame} (K : Terms G)

abbrev Pay (G : ConcreteOversightGame) := G.Hist → G.M → ℝ

def bit (G : ConcreteOversightGame) (d : G.Act) : ℝ := if G.audited d then 0 else 1

def draw (π : G.Protocol) (h : G.Hist) (m : G.M) (f : G.Obs → G.Move → ℝ) :=
  (G.signal h).mean fun o => π.mean (o,m) (f o)

def spot (π : G.Protocol) (h : G.Hist) (m : G.M) : ℝ :=
  draw π h m fun _ a => bit G a.1

def advance (π : G.Protocol) (h : G.Hist) (m : G.M) (f : Pay G) : ℝ :=
  draw π h m fun o a => (G.leak h o a.1).mean fun z => (G.α h o a.1 z).avg
    (f ((o,a.1,z,true)::h) a.2) (f ((o,a.1,z,false)::h) a.2)

def marginal (π : G.Protocol) : ℕ → Pay G
  | 0 => spot π
  | n+1 => fun h m => advance π h m (marginal π n)

variable (π : G.Protocol) (h : G.Hist) (m : G.M)

theorem affine_draw (x y : ℝ) (f : G.Obs → G.Move → ℝ) :
    draw π h m (fun o a => x * f o a + y) = x * draw π h m f + y := by
  simp only [draw,Kernel.add,Kernel.scale,Kernel.const,Law.add,Law.scale,Law.const]

theorem affine (x y : ℝ) (f : Pay G) :
    advance π h m (fun g j => x * f g j + y) = x * advance π h m f + y := by
  simp only [advance,Coin.distribute,Coin.scale,Coin.same,Law.add,Law.scale,Law.const,affine_draw]

theorem plus (f g : Pay G) :
    advance π h m (fun s j => f s j + g s j) = advance π h m f + advance π h m g := by
  simp only [advance,draw,Coin.distribute,Law.add,Kernel.add]

theorem monotone_step {f g : Pay G}
    (hfg : ∀ s j, List.length s = h.length + 1 → f s j ≤ g s j) :
    advance π h m f ≤ advance π h m g := by
  apply Law.mono; intro o; apply Kernel.mono; intro a; apply Law.mono; intro z
  exact Coin.mono _ (hfg _ _ rfl) (hfg _ _ rfl)

theorem affine_blind (b : Coin) (f : Pay G) :
    advance π h m (fun s j => blind b (f s j)) = blind b (advance π h m f) := by
  have hb (x : ℝ) : blind b x = (1-b.val)*x + b.val := by unfold blind; ring
  simp only [hb,affine]

theorem work_step (n : ℕ) : work π (n+1) h m =
    net (K.α h.length) (spot π h m) + advance π h m (work π n) := by
  have hnet : net (K.α h.length) (spot π h m) =
      draw π h m (fun _ a => (1+(K.α h.length).val) * bit G a.1 + (-(K.α h.length).val)) := by
    rw [affine_draw]; rfl
  rw [work_succ,hnet,advance,draw,draw,← Law.add]
  congr 1; funext o; rw [← Kernel.add]; congr 1; funext ⟨d,j⟩
  conv_rhs => lhs; rw [← Law.const ((1+(K.α h.length).val)*bit G d + (-(K.α h.length).val)) (G.leak h o d)]
  rw [← Law.add]; dsimp only; congr 1; funext z
  have hpr := K.price h o d z
  unfold bit Coin.avg; cases h₀ : G.audited d <;> simp [h₀] at hpr ⊢ <;> linarith

theorem work_total (n : ℕ) : work π n h m =
    ∑ i ∈ range n, net (K.α (h.length + i)) (marginal π i h m) := by
  induction n generalizing h m with
  | zero => simp
  | succ n ih =>
    rw [work_step K,sum_range_succ',add_zero,add_comm]
    congr 1
    · rw [show work π n = fun s j => ∑ i ∈ range n, net (K.α (List.length s+i)) (marginal π i s j) from funext (fun s => funext (ih s))]
      have H (x : ℕ) : advance π h m (fun s j =>
          ∑ i ∈ range x, net (K.α (List.length s + i)) (marginal π i s j)) =
          ∑ i ∈ range x, net (K.α (h.length + (i+1))) (marginal π (i+1) h m) := by
        induction x with
        | zero => simp [advance,draw]
        | succ x aux =>
          simp only [sum_range_succ,plus,aux,add_right_inj]
          have eq : advance π h m (fun s j => net (K.α (List.length s+x)) (marginal π x s j)) =
              advance π h m (fun s j => net (K.α (h.length+(x+1))) (marginal π x s j)) := by
            apply le_antisymm <;> apply monotone_step <;> intro s j hs <;>
              rw [hs,show h.length+1+x = h.length+(x+1) by omega]
          rw [eq]; simp only [net,sub_eq_add_neg,affine,marginal]
      exact H n

end Market
end Capacity
