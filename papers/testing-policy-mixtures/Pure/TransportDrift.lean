import Pure.TransportTickDrift
import Pure.TransportReserve

/-! Integrate out the unobserved fair colors in the exponential bound.
A policy sees the entire uncolored occupation vector and all fixed tapes. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Threshold
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] {n : ℕ}
  {p : D → Fin n → ℝ}

def numerator (p : D → Fin n → ℝ) (V : D → G → ℝ) (F : D → ℝ → ℝ → ℝ)
    (m : Grid D n → G → ℝ) (x : Grid D n) :=
  ∑ i, (2*Slots.rate (p i)*thin (x i) (F i (atTime V (m x) i)) - deletion (x i) (F i (atTime V (m x) i)))

theorem exponential (v : ∀ i j, p i j ∈ Set.Icc (0:ℝ) 1) (V : D → G → ℝ)
    (F : D → ℝ → ℝ → ℝ) (m : Grid D n → G → ℝ)
    (inc : ∀ i h, Monotone (fun z => F i z h)) (unit : ∀ i z h, |F i z h| ≤ 1)
    {t : ℝ} (tp : 0 ≤ t) (tu : t ≤ 1/2) :
    avg (law p) (fun w => avg (law p) (fun h => if clean w h then
      exp (t*(numerator p V F m (join w h)-3280*√(Fintype.card G+2:ℝ)*√(Slots.totalRate p))) else 0)) ≤
      exp (8*Slots.totalRate p*t^2) := by
  let k := 3280*√(Fintype.card G+2:ℝ)*√(Slots.totalRate p)
  let g (x : Grid D n) (i : D) := F i (atTime V (m x) i)
  let U (x w h : Grid D n) := ∑ i, (2*Slots.rate (p i)-2*Slots.count (w i))*g x i (Slots.count (h i))
  let f := fun x w h => exp (t*(U x w h-k))
  let q := joint (fun _ : D => fair n)
  have qv : q ∈ stdSimplex ℝ _ := joint_mem fun _ => fair_mem
  have l := law_mem v
  refine le_trans (b:=avg (law p) (fun w => avg (law p) (fun h => if clean w h then f (join w h) w h else 0))) ?_ ?_
  · rw [recolor p f]; apply avg_le l; intro w; apply avg_le l; intro h; split
    · let x := join w h
      let R := fun (c : Grid D n) => U x (fun i => mask (x i) (fun j => !(c i j))) (fun i => mask (x i) (c i))
      have a : avg q R = numerator p V F m x := by
        unfold R U; rw [avg_sum]; apply sum_congr rfl; intro i _
        rw [marginal (fun _ : D => fair_mem (n:=n)) i (fun c => (2*Slots.rate (p i)-2*Slots.count (mask (x i) (fun j => !(c j))))*g x i (Slots.count (mask (x i) c)))]
        exact thin_score ..
      refine le_trans ?_ (exp_mean qv (fun c => t*(R c-k)))
      rw [avg_scale,show avg q (fun c => R c-k) = avg q R-k by simp [avg,mul_sub,sum_sub_distrib,← sum_mul,qv.2],a]
    · exact le_rfl
  · rw [Threshold.commute]; apply le_trans _ (avg_const l _).le
    apply avg_le l; intro h
    let G' := fun (i : D) z => F i z (Slots.count (h i))
    refine le_trans ?_ (Slots.multiplier v V G' (fun w => m (join w h)) (fun i => inc i _) (fun i z => unit i z _) tp tu)
    apply avg_le l; intro w; split
    · exact le_rfl
    · exact (exp_pos _).le

#print axioms exponential
end
end TransportGame.Pool.Reserve
