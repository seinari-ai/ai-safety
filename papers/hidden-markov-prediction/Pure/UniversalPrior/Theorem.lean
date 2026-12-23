import Pure.UniversalPrior.Rise
import Pure.UniversalPrior.Semimeasure
import Pure.UniversalPrior.LowerCut

/-!
# Every universal lower semicomputable semimeasure makes recurring errors

Negative answer to question 1 of Lattimore and Hutter, *On Martin-Löf
(Non-)Convergence of Solomonoff’s Universal Mixture*, §7 of the journal manuscript.

The construction is uniform in a program enumerating the lower cut. It
searches all block lengths `2*i+3`, with a quota of `5/2^(2*i+3)` at each
unmarked node. Domination selects one scale after this family is built.
`Search.witness` derives the history, its randomness and both error bounds.
-/
namespace UniversalPrior

theorem ratio_nonconvergence (r : Word → ℝ) (hr : Super r) (hl : Lower r) (hd : Dominant r) :
    ∃ α, Random α ∧ Errors r α ∧ DenseErrors r α := by
  obtain ⟨A,hA,hb,ha⟩ := hl
  obtain ⟨f,hf,hpr⟩ := fair_run A hA
  let D := fun i n : ℕ => (run A (2*i+3) f n).2.2
  have hm (i : ℕ) (x : Word) : Monotone (fun n => paid (D i n) x) :=
    fun _ _ h => (growth (k := 2*i+3) (by omega) A f h).amt x
  have hq (i n : ℕ) : paid (D i n) [] ≤ 5/(2:ℝ)^(2*i+3) := by
    have tr := tree_run (k := 2*i+3) (by omega) A f n
    exact tr.cap _ tr.root tr.clean
  obtain ⟨p,hp,hn,hadd,hroot,hlub⟩ := paid_limit D hpr hm hq
  obtain ⟨i,hi⟩ := spike hd p hp hn hadd hroot
  have hs : Search A (2*i+3) f r (p i) := by
    refine ⟨by omega,?_,hf,hr,hb,ha,hlub i,hi⟩
    exact le_trans (by norm_num : (5:ℝ) ≤ 2^3) (pow_le_pow_right₀ (by norm_num) (by omega))
  exact hs.witness hd

open Filter
open scoped Topology Classical

/-- The hypotheses quantify over all binary semimeasures with recursively
 enumerable strict lower cuts. Both actual-bit forecasts fail to converge to
 1/2 on the same random history. Positive lower density is expressed as
 `n ≤ B * (number of joint errors before n + K)` for every n. The final
 conjunct spells out the randomness criterion of equation (3). -/
theorem nonconvergence {M : Word → ℝ} (hm : Semimeasure M) (hl : LowerCut M)
    (hd : ∀ S, Semimeasure S → LowerCut S → ∃ c : ℝ, 0 < c ∧ ∀ x, c * S x ≤ M x) :
    ∃ α, Random α ∧ (∃ ε : ℝ, 0 < ε ∧ ∃ B K : ℕ, ∀ n,
      n ≤ B * (((Finset.range n).filter (MassErrorAt M α ε)).card + K)) ∧
      ¬ Tendsto (raw M α) atTop (𝓝 (1/2)) ∧ ¬ Tendsto (normalized M α) atTop (𝓝 (1/2)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c < (1 / (2:ℝ)^n) / M (pref α n)) :=
  mass_transfer hm (hl.lower hm.nonneg) (fun S hs he => hd S hs he.cut) ratio_nonconvergence

#print axioms nonconvergence
end UniversalPrior
