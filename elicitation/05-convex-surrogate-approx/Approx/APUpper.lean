import Approx.APKernel
import Approx.APLow

/-! # Linear approximate dimension for mean average precision

The number of bands grows with alphabet size. The sum of their bit
budgets grows linearly. One outcome activates one band, so its error
is charged once.
-/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx
open AP Chain JL

variable {L : ℕ} {ε : ℝ}

theorem map_sketch (X : Type*) [Fintype X] [DecidableEq X] (hε : 0 ≤ ε)
    (hL : 0 < L) (ht : 4 ≤ ε * 2^L) :
    dim (mapScore X) hε ≤ 22528 * (3 * L * 2^L)^2 * Fintype.card X := by
  let n := Fintype.card X
  let J := fun i : Fin n => Fin (AP.width L n i.val)
  choose f g he using fun i : Fin n => compress X hL i.val
  let b (i : Fin n) := bundle (f i) (lo L n i.val) (hi L n i.val)
  let F (a : Order X) (s : Sigma J) := b s.1 a s.2
  have choose_col (y : Finset X) : ∃ G : Vector (Sigma J), ∀ a : Order X,
      |mapScore X a (Pi.single y 1) - dot (F a) G| ≤ ε/2 := by
    by_cases hy : #y = 0
    · refine ⟨0,fun a => ?_⟩
      rw [card_eq_zero.mp hy,formula]
      simpa [hits,dot] using (show 0 ≤ ε/2 by positivity)
    obtain ⟨i,hi'⟩ := address hL (Nat.pos_of_ne_zero hy) (show #y ≤ n from card_le_univ y)
    refine ⟨fun s => if s.1 = i then g s.1 y s.2 else 0,fun a => ?_⟩
    have hs := stack (J := J) (fun j => b j a) (fun j => g j y) (fun j => j = i) i (fun _ => Iff.rfl)
    refine le_trans (le_of_eq (congrArg (fun z => |mapScore X a (Pi.single y 1) - z|) hs))
      ((approximate a y hi' (he i)).trans ?_)
    rw [div_le_div_iff₀ (by exact_mod_cast scale_pos L) (by norm_num),scale,Nat.cast_pow,Nat.cast_ofNat]
    linarith
  choose G hG using choose_col
  refine (sketch hε F G (fun a y => hG y a)).trans ?_
  simp only [Fintype.card_sigma,J,Fintype.card_fin]; exact total L n

/-- The constants are uniform in alphabet size, for arbitrary dependent
binary relevance laws on every finite alphabet. -/
theorem map_growth (hε : 0 < ε) (hr : ε < 1/8) :
    ∃ C : ℕ, ∀ (X : Type) [Fintype X] [DecidableEq X],
      (Fintype.card X:ℝ) * (1-8*ε) - 1 ≤ dim (mapScore X) hε.le ∧
      dim (mapScore X) hε.le ≤ C * Fintype.card X := by
  obtain ⟨L,hL⟩ := pow_unbounded_of_one_lt (4/ε) (show (1:ℝ) < 2 by norm_num)
  have ht := (div_lt_iff₀ hε).mp hL
  have hp : 0 < L := by by_contra! hn; rw [Nat.eq_zero_of_le_zero hn,pow_zero] at ht; linarith
  refine ⟨22528 * (3 * L * 2^L)^2,fun X _ _ => ⟨?_,map_sketch X hε.le hp (by linarith)⟩⟩
  let n := Fintype.card X
  let k := ⌊4*n*ε⌋₊
  have hk : (k:ℝ) ≤ 4*n*ε := Nat.floor_le (by positivity)
  by_cases hn : n = 0
  · change (n:ℝ) * _ - 1 ≤ _; rw [hn]; push_cast
    linarith [Nat.cast_nonneg (dim (mapScore X) hε.le) (α := ℝ)]
  have hv : (k:ℝ) < n := by nlinarith [show (0:ℝ) < n by positivity]
  have hh := map_linear X k (show k < n by exact_mod_cast hv) hε.le (Nat.lt_floor_add_one _)
  have hh' : (n:ℝ) ≤ dim (mapScore X) hε.le + (2*k+1:ℝ) := by exact_mod_cast hh
  change (n:ℝ) * _ - 1 ≤ _; linarith

end ConvexReports.Approx
