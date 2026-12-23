import Approx.Weak

/-!
# A rank drop with an explicit budget

The two-label price gives an alternative finite bound, starting at n = 2.
Its constant beats the coarser numerical form of `Path.drops` at small n.
The two-level certificate in `Approx.ChainCut` is sharper asymptotically.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Chain Rewards

namespace Weak
variable {X : Type*} [DecidableEq X] [Fintype X] {a b : X} {U : Finset X}

def charge (a b : X) (U : Finset X) : Vector (Finset X) →ₗ[ℝ] ℝ :=
  ∑ s ∈ U.powerset, (-(-1:ℝ)^#s) • ((LinearMap.proj (insert a s) : Vector (Finset X) →ₗ[ℝ] ℝ) - LinearMap.proj (insert b s))

omit [Fintype X] in
theorem charge_apply (a b : X) (U : Finset X) (x : Vector (Finset X)) :
    charge a b U x = ∑ s ∈ U.powerset, -(-1:ℝ)^#s * (x (insert a s) - x (insert b s)) := by
  simp [charge,LinearMap.sum_apply]

omit [Fintype X] in
theorem charge_unit (ha : a ∉ U) (hb : b ∉ U) (y : Finset X) :
    |charge a b U (Pi.single y 1)| ≤ 1 := by
  have hy : y ∩ U ∈ U.powerset := mem_powerset.mpr inter_subset_right
  rw [charge_apply,sum_eq_single_of_mem _ hy,abs_mul,abs_neg,abs_pow,abs_neg,abs_one,one_pow,one_mul]
  · simp only [Pi.single_apply]; split_ifs <;> norm_num
  · intro s hs he
    have hm (i : X) (hi : i ∉ U) : insert i s ≠ y := by
      rintro rfl
      exact he (by rw [insert_inter_of_notMem hi,inter_eq_left.mpr (mem_powerset.mp hs)])
    simp [hm a ha,hm b hb]

theorem charge_zero (ha : a ∉ U) (hb : b ∉ U) (x : Vector (Finset X))
    (hx : tied (MRR X) x) : charge a b U x = 0 := by
  rw [charge_apply]
  apply sum_eq_zero
  intro s hs
  have he := (hit_tie reciprocal_dec _).mp hx (insert a s) (insert b s) (by
    rw [card_insert_of_notMem (fun e => ha (mem_powerset.mp hs e)),
      card_insert_of_notMem (fun e => hb (mem_powerset.mp hs e))])
  rw [he,sub_self,mul_zero]

theorem charge_large {v : Vector (Finset X)} (h : zeta v = signal a b) (hab : a ≠ b)
    (ha : a ∉ U) (hb : b ∉ U) (hn : #U + 2 = Fintype.card X) :
    3^#U * (Fintype.card X:ℝ)^2 ≤ 2 * charge a b U v := by
  rw [charge_apply,mul_sum,← volume,sum_mul]
  apply sum_le_sum
  intro s hs
  have hsub := mem_powerset.mp hs
  rw [pair_sum h hab (fun e => ha (hsub e)) (fun e => hb (hsub e))]
  have hc := card_le_card hsub
  have hp := pair_price (Fintype.card X) s (by omega)
  linarith

end Weak

open Weak

theorem drops (X : Type*) [DecidableEq X] [Fintype X] (hn : 2 ≤ Fintype.card X)
    {ε : ℝ} (hε : 0 ≤ ε)
    (ht : 8 ≤ ε * (3^(Fintype.card X-2) * (Fintype.card X:ℝ)^2)) :
    dim (MRR X) hε < 2^Fintype.card X - (Fintype.card X + 1) := by
  have hh := Fintype.one_lt_card_iff_nontrivial.mp (show 1 < Fintype.card X from hn)
  obtain ⟨a,b,hab⟩ := exists_pair_ne X
  let U := (univ : Finset X) \ {a,b}
  have ha : a ∉ U := by simp [U]
  have hb : b ∉ U := by simp [U]
  have hu : #U = Fintype.card X - 2 := by
    rw [show U = _ from rfl,card_sdiff_of_subset (subset_univ _),card_univ,card_pair hab]
  obtain ⟨v,hv⟩ := exists_signal (signal a b)
  have hg := charge_large hv hab ha hb (by omega)
  rw [hu] at hg
  have hp : (0:ℝ) < Fintype.card X := by exact_mod_cast (by omega : 0 < Fintype.card X)
  have hv' : 0 < charge a b U v := by linarith [show (0:ℝ) <
    3^(Fintype.card X-2) * (Fintype.card X:ℝ)^2 by positivity]
  rw [← first_rank reciprocal_dec (ref X)]
  exact deletion hε _ v (charge a b U) (charge_zero ha hb) hv' (charge_unit ha hb)
    (small hv) (by linarith [mul_le_mul_of_nonneg_left hg hε])

end ConvexReports.Approx
