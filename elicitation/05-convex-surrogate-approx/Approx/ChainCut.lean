import Approx.ChainEnds
import Approx.Cut

/-!
# Deleting a rank at the chain scale

On each size level, find the most separated pair. A one-sided cut can
charge every atom once above the lower end, or once below the upper end
with the opposite direction. The sum of the two prices is the integrated
width. This uses the full force of the projection construction.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Path
open Chain Rewards Weak

variable {X : Type*} [DecidableEq X] [Fintype X] {m : ℕ} {U : Finset X} {ε : ℝ}

theorem certificates (hm : 0 < m) (hu : #U = 3*m) :
    ∃ (v : Vector (Finset X)) (g : Vector (Finset X) →ₗ[ℝ] ℝ),
      (∀ x, tied (MRR X) x → g x = 0) ∧ (∀ y, g (Pi.single y 1) ≤ 1) ∧
      (m:ℝ)^3 * layer m ≤ 2*g v ∧ ∀ i j, MRR X i v - MRR X j v ≤ 1 := by
  have hn := hu.symm.trans_le (card_le_univ U)
  obtain ⟨A,hs,ha⟩ := exists_subset_card_eq (show m ≤ #U by omega)
  obtain ⟨v,hv⟩ := exists_signal (burst (Fintype.card X) m A)
  let F := ↥U.powerset
  have hc (y : F) : #y.val ≤ 3*m := (card_le_card (mem_powerset.mp y.property)).trans_eq hu
  choose s t h₁ h₂ he using fun y : F => separated hm hn hs ha hu hv (hc y)
  let g (z : F → Finset X) : Vector (Finset X) →ₗ[ℝ] ℝ :=
    ∑ y : F, ((LinearMap.proj y.val : Vector (Finset X) →ₗ[ℝ] ℝ) - LinearMap.proj (z y))
  have apply (z : F → Finset X) (x : Vector (Finset X)) :
      g z x = ∑ y : F, (x y.val - x (z y)) := by simp [g,LinearMap.sum_apply]
  have unit (z : F → Finset X) (a : Finset X) : g z (Pi.single a 1) ≤ 1 := by
    rw [apply,sum_sub_distrib]
    apply le_trans (sub_le_self _ (sum_nonneg (fun y _ => by simp [Pi.single_apply]; split <;> norm_num)))
    change ∑ y ∈ U.powerset.attach, (Pi.single a 1 : Vector (Finset X)) y.val ≤ 1
    rw [Finset.sum_attach U.powerset (fun y => (Pi.single a 1 : Vector (Finset X)) y)]
    simp only [Pi.single_apply,sum_ite_eq']; split <;> norm_num
  have vanish (z : F → Finset X) (hz : ∀ y, #(z y) = #y.val) (x : Vector (Finset X))
      (hx : tied (MRR X) x) : g z x = 0 := by
    rw [apply]
    exact sum_eq_zero fun y _ => sub_eq_zero.mpr ((hit_tie reciprocal_dec _).mp hx _ _ (hz y).symm)
  have hb : (m:ℝ)^3 * layer m ≤ g t v + g s (-v) := by
    have he' := sum_le_sum (s := univ) fun (y : F) _ => he y
    rw [show (m:ℝ)^3 * layer m = m^2 * ((m:ℝ) * layer m) by ring,← integral U hu,
      ← sum_attach,mul_sum,apply,apply,← sum_add_distrib]
    refine le_trans he' (le_of_eq ?_)
    exact sum_congr rfl fun y _ => by simp; ring
  have hv' := pulse_at hv (by omega : m+1 < Fintype.card X)
  rcases le_total (g s (-v)) (g t v) with h|h
  · exact ⟨v,g t,vanish _ h₂,unit t,by linarith,fun i j => by linarith [(hv' i).2,(hv' j).1]⟩
  refine ⟨-v,g s,vanish _ h₁,unit s,by linarith,fun i j => ?_⟩
  rw [map_neg,map_neg]; linarith [(hv' i).1,(hv' j).2]

theorem cut (X : Type*) [DecidableEq X] [Fintype X] (hm : 0 < m) (hn : 3*m ≤ Fintype.card X)
    (hε : 0 ≤ ε) (ht : 2 ≤ ε * ((m:ℝ)^3 * layer m)) :
    dim (MRR X) hε < 2^Fintype.card X - (Fintype.card X + 1) := by
  obtain ⟨U,_,hU⟩ := exists_subset_card_eq (show 3*m ≤ #(univ : Finset X) by rwa [card_univ])
  obtain ⟨v,g,hz,hg,hv,he⟩ := certificates hm hU
  have h : 1 ≤ ε * g v := by linarith [mul_le_mul_of_nonneg_left hv hε]
  have hp : 0 < g v := pos_of_mul_pos_right (one_pos.trans_le h) hε
  rw [← first_rank reciprocal_dec (ref X)]
  exact cut_ratio hε _ v g hz hp hg fun i j => (he i j).trans h

/-- The two first-drop bounds differ by an absolute factor. -/
theorem drops (X : Type*) [DecidableEq X] [Fintype X] (hn : 3 ≤ Fintype.card X) (hε : 0 ≤ ε)
    (ht : 4500 * Real.sqrt (Fintype.card X + 1) ≤ ε * ((Fintype.card X:ℝ)^3 * 3^Fintype.card X)) :
    dim (MRR X) hε < 2^Fintype.card X - (Fintype.card X + 1) := by
  let n := Fintype.card X
  let m := n/3
  have hm : 0 < m := by unfold m n; omega
  have h₁ : 3*m ≤ n := by unfold m; omega
  have h₂ : n ≤ 3*m+2 := by unfold m; omega
  apply cut X hm h₁ hε
  have hc : (n:ℝ) ≤ 5*(m:ℝ) := by exact_mod_cast (by omega : n ≤ 5*m)
  have hs : Real.sqrt (6*m+1) ≤ 2 * Real.sqrt (n+1) := by
    rw [Real.sqrt_le_iff,mul_pow,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith [(show 3*(m:ℝ) ≤ n by exact_mod_cast h₁)]⟩
  have hl : 0 ≤ layer m := by unfold layer; positivity
  have hb : (3:ℝ)^n ≤ 9 * (2 * Real.sqrt (n+1)) * layer m := (level_scale h₂).trans (by gcongr)
  have hc' := mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) hc 3) hb
    (by positivity) (by positivity)) hε
  apply le_of_mul_le_mul_left _ (show 0 < 2250 * Real.sqrt (n+1) by positivity)
  change 4500 * Real.sqrt (n+1) ≤ ε * ((n:ℝ)^3 * 3^n) at ht
  linarith only [ht,hc']

end ConvexReports.Approx.Path
