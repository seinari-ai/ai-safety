import Approx.LocalFilter

/-!
# One prefix-adaptive sketch for all rankings and all relevance outcomes

For cutoff L and m ≥ 1 with 512·4⁻ᵐ ≤ εL, the logarithm of the factor
cost is O((1+log(n/L))√(Lm)). Projection contributes a polynomial in n
and 1/ε to the dimension. The estimate is uniform over the full simplex.
-/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx
open Chain JL

variable {X : Type*} [Fintype X] [DecidableEq X] {L m b w d : ℕ} {ε : ℝ}

namespace Local

theorem formula (a : Order X) (y : Finset X) : MRR X a (Pi.single y 1) =
    ∑ i ∈ range (Fintype.card X), tick a y i := by
  rw [MRR,no_hit_atom,Path.walk_range,Position.length]
  apply sum_congr rfl
  intro i hi
  have he := AP.size a (Nat.succ_le_of_lt (mem_range.mp hi))
  unfold AP.front at he
  simp [Path.atRank,he,tick,AP.front]

theorem tail_bound (a : Order X) (y : Finset X) (hl : L ≤ Fintype.card X) :
    |MRR X a (Pi.single y 1) - ∑ i ∈ range L, tick a y i| ≤
      reciprocal (L+1) - reciprocal (Fintype.card X+1) := by
  rw [formula,← sum_Ico_eq_sub _ hl]
  apply (abs_sum_le_sum_abs ..).trans
  have hp := sum_Ico_sub (fun i => -reciprocal (i+1)) hl
  simp only [neg_sub_neg] at hp
  rw [← hp]
  apply sum_le_sum
  intro i _
  rw [tick,abs_mul,abs_of_pos (drop_pos _)]
  apply mul_le_of_le_one_right (drop_pos _).le
  unfold missed; split <;> norm_num

theorem fit (hl : 0 < L) (hL : L ≤ Fintype.card X) (hn : Fintype.card X ≤ 2^b*L)
    (hm : 0 < m) (hw : L*m ≤ w^2) (he : 512*(1/4:ℝ)^m ≤ ε*L)
    (ht : reciprocal (L+1) - reciprocal (Fintype.card X+1) ≤ ε/8) :
    ∃ M : Order X → Finset X → ℝ, Factor (budget b w) M ∧
      ∀ a y, |MRR X a (Pi.single y 1) - M a y| ≤ ε/4 := by
  obtain ⟨M,hM,ha⟩ := initial le_rfl hL hn hm hw he
  refine ⟨M,hM.mono (mul_le_of_le_one_left (by unfold budget; positivity)
    (sub_le_self _ (pos _).le)),fun a y => ?_⟩
  have h := ha a y
  rw [show (L:ℝ)*(ε/(8*L)) = ε/8 by field_simp] at h
  have hb := (tail_bound a y hL).trans ht
  exact (abs_sub_le _ _ _).trans ((add_le_add hb h).trans (by linarith))

/-- A convenient bound on the logarithm of the sketch alphabet. -/
theorem bits (X : Type*) [Fintype X] [DecidableEq X] :
    Fintype.card (Order X) + Fintype.card (Finset X) ≤ 2^((Fintype.card X)^2+1) := by
  let n := Fintype.card X
  have hh : Fintype.card (Order X) ≤ 2^(n^2) := by
    unfold Order; rw [Fintype.card_coe]
    apply (List.toFinset_card_le _).trans
    rw [List.length_permutations,length_toList,card_univ,pow_two,pow_mul]
    exact (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  rw [Fintype.card_finset,pow_succ,mul_two]
  exact Nat.add_le_add hh (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _))

end Local

open Local

/-- One finite bound for the full-alphabet and short-prefix regimes. -/
theorem prefix_sketch (hε : 0 < ε) (hu : ε ≤ 1) (hl : 0 < L) (hL : L ≤ Fintype.card X)
    (hn : Fintype.card X ≤ 2^b*L) (hm : 0 < m) (hw : L*m ≤ w^2)
    (he : 512*(1/4:ℝ)^m ≤ ε*L) (ht : reciprocal (L+1) - reciprocal (Fintype.card X+1) ≤ ε/8)
    (hd : 0 < d) (hs : 32768*((Fintype.card X:ℝ)^2+2)*(budget b w)^2 ≤ ε^2*d) :
    dim (MRR X) hε.le ≤ d := by
  obtain ⟨M,hM,ha⟩ := fit hl hL hn hm hw he ht
  have hr : ε/4 ≤ budget b w := le_trans (b := 1) (by linarith) (one_le_pow₀ (by norm_num))
  have hb : 1024*(2*((Fintype.card X^2+1:ℕ):ℝ)+2)*(budget b w)^2 ≤ (ε/4)^2*d := by
    push_cast; linarith
  obtain ⟨f,g,hg⟩ := hM.project (by positivity) hr hd (bits X) hb
  rw [← Fintype.card_fin d]
  refine sketch hε.le f g (fun a y => ?_)
  exact (abs_sub_le _ _ _).trans ((add_le_add (ha a y) (hg a y)).trans (by linarith))

end ConvexReports.Approx
