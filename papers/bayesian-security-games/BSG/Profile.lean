module

public import BSG.ProfilePoly

/-! Exact recovery of a Bayes–Nash equilibrium from a sufficiently accurate
joint-mass profile, with a polynomial precision bound fixed before seeing it. -/

@[expose] public section
namespace BSG
open Arxiv.«2610.08796» Groundwork
namespace Profile

private theorem len_filter (l : List Row) (p : Row → Bool) : len (l.filter p) ≤ len l := by
  induction l with
  | nil => exact le_rfl
  | cons r l ih =>
    cases he : p r <;> simp only [List.filter_cons, he, Bool.false_eq_true, ite_false,
      ite_true, len_cons] <;> omega

private theorem tolerance_le (k : ℕ) (g : GameInput) (e : EquilibriumOutput) :
    tolerance k g ≤ 1 / 2 ^ ((len (selected k g e) + 2) ^ k) := by
  apply one_div_le_one_div_of_le (pow_pos (by decide : (0 : ℚ) < 2) _)
  apply pow_le_pow_right₀ (by decide : (1 : ℚ) ≤ 2)
  exact Nat.pow_le_pow_left (Nat.add_le_add_right (len_filter _ _) 2) k

theorem fix_near {k : ℕ} {recover : List Row × List ℚ → List ℚ}
    (hr : Recovery k recover) (g : GameInput) (e : EquilibriumOutput)
    (h : Near g e (tolerance k g)) : Near g (fixProfile k recover g e) 0 := by
  have hlen : ∀ r ∈ selected k g e, r.1.length = (encode g e).length := by
    intro r hmem
    rw [encode, length_pack]
    exact rows_length g r (List.mem_filter.mp hmem).1
  have fits : Fits (selected k g e) (encode g e) (1 / 2 ^ ((len (selected k g e) + 2) ^ k)) := by
    intro r hmem
    have hle : rowEval r (encode g e) ≤ r.2 + tolerance k g :=
      of_decide_eq_true (List.mem_filter.mp hmem).2
    exact hle.trans (add_le_add_right (tolerance_le k g e) _)
  obtain ⟨hl, hf⟩ := hr.2 _ _ hlen fits
  conv_rhs at hl => rw [encode, length_pack]
  refine near_zero h (div_nonneg zero_le_one (pow_nonneg (by decide : (0 : ℚ) ≤ 2) _)) ?_
  intro r hmem hle
  have hsel : r ∈ selected k g e := List.mem_filter.mpr ⟨hmem, decide_eq_true hle⟩
  rw [fixProfile, encode_decode g _ hl]
  simpa only [add_zero] using hf r hsel

end Profile

/-- Correct all inequalities close to being satisfied at once. The subset is chosen
by the input profile; the larger candidate list bounds its encoded length uniformly. -/
theorem profile_reduction : ProfileReduction := by
  intro k recover hr
  refine ⟨Profile.bits k, Profile.correct k recover, Profile.unary_bits k,
    Profile.poly_correct k hr.1, ?_⟩
  intro g e hg h
  exact Profile.nash hg (Profile.fix_near hr g e h)

end BSG
