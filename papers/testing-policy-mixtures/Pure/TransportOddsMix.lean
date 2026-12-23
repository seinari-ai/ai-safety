import Pure.TransportOddsPower

namespace TransportGame.Pool.Odds
open Finset Real Tape
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {s t ε α N : ℝ} {n r : ℕ}

theorem small_chi {L : ℝ} (b : Bool) (hn : 1 ≤ N) (hs : s = 1/N) (st : s ≤ t) (tu : t ≤ 1)
    (he : 0 < ε) (le : ε ≤ 1/4) (h : (n:ℝ)*(t-s) ≤ 1)
    (hr : (r:ℝ)*(t-s) ≤ 1) (tiny : (n:ℝ)*ε^2*s^2/t ≤ 1/18) (tr : (r:ℝ)*ε^2*s^2/t ≤ 1/18)
    (small : 10^14*N^2*t*((n:ℝ)*ε^2*s^2/t)*((r:ℝ)*ε^2*s^2/t) ≤ L) (a : α = 1/(128*N*t)) :
    N*chi (law s t ε α n r (!b)) (law s t ε α n r b) ≤ L/1024 := by
  have np : 0 < N := by linarith
  have sp : 0 < s := by rw [hs]; positivity
  have tp := sp.trans_le st
  have nt : 1 ≤ N*t := by rw [hs] at st; linarith only [(div_le_iff₀ np).mp st]
  have ap : 0 < α := by rw [a]; positivity
  have au : α ≤ 1 := by rw [a,div_le_iff₀ (by positivity)]; linarith only [nt]
  have nn : 0 ≤ energy s t ε r := sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (heavy_pos tp i).le
  have c := (contrast (n := n) (r := r) sp tp he le ap au b).trans (mul_le_mul
    (energy_bound sp tp st tu he le h tiny) (energy_bound sp tp st tu he le hr tr) nn (by positivity))
  rw [a] at c

  have cp := mul_le_mul_of_nonneg_left c (show 0 ≤ 128*N^2*t by positivity)
  rw [← mul_assoc,show 128*N^2*t*(4*(1/(128*N*t))) = 4*N by field_simp] at cp
  rw [a]; linarith only [cp,small,show 0 ≤ 10^14*N^2*t*((n:ℝ)*ε^2*s^2/t)*((r:ℝ)*ε^2*s^2/t) by positivity]

def panel (s t ε : ℝ) (b : Bool) (u : I → Option Bool) := fun i => bin s t ε b (u i)

theorem mix_bound (hn : 1 ≤ N) (card : (Fintype.card I:ℝ) = N) (hs : s = 1/N) (st : s ≤ t) (tu : t ≤ 1)
    (he : 0 < ε) (le : ε ≤ 1/4) (h : (n:ℝ)*(t-s) ≤ 1)
    (hr : (r:ℝ)*(t-s) ≤ 1) (tiny : (n:ℝ)*ε^2*s^2/t ≤ 1/18) (tr : (r:ℝ)*ε^2*s^2/t ≤ 1/18)
    (small : 10^14*N^2*t*((n:ℝ)*ε^2*s^2/t)*((r:ℝ)*ε^2*s^2/t) ≤ 1) (a : α = 1/(128*N*t))
    (f : Tape n r I → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0:ℝ) 1) :
    avg (joint (fun _ : I => prior α)) (fun u =>
      avg (tape (panel s t ε false u) (panel s t ε false u) n r) f -
      avg (tape (panel s t ε false u) (panel s t ε true u) n r) f) ≤ 1/8 := by
  have np : 0 < N := by linarith
  have sp : 0 < s := by rw [hs]; positivity
  have tp := sp.trans_le st
  have ap : 0 < α := by rw [a]; positivity
  have au : α ≤ 1 := by rw [hs] at st; rw [a,div_le_iff₀ (by positivity)]; linarith only [(div_le_iff₀ np).mp st]
  have m (b : Bool) : avg (joint (fun _ : I => prior α)) (fun u =>
      avg (tape (panel s t ε false u) (panel s t ε b u) n r) f) = avg (joint (fun _ : I => law s t ε α n r b)) f :=
    mixture (prior α) (fun i => pair (iid (flag (bin s t ε false i)) n) (iid (flag (bin s t ε b i)) r)) f
  have sub {A : Type} [Fintype A] (w g h : A → ℝ) : avg w (fun u => g u-h u) = avg w g - avg w h := by
    simp only [avg,mul_sub,sum_sub_distrib]
  rw [sub,m,m]
  refine product_gap (law_mem sp tp he le ap au false) (law_mem sp tp he le ap au true) (fun x => ?_) ?_ f hf
  · exact lt_of_lt_of_le (mul_pos ap (mul_pos (heavy_pos tp _) (heavy_pos tp _))) (floor_mass sp tp he le ap au true x)
  · rw [card]; exact small_chi true hn hs st tu he le h hr tiny tr small a

#print axioms mix_bound
end
end TransportGame.Pool.Odds
