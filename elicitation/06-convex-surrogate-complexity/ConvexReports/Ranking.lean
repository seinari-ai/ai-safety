import ConvexReports.Layers
import ConvexReports.Rewards

/-!
# Dimension of ranking by prefix-set interactions

Features are arbitrary linear statistics indexed by active subsets. At a
prefix s give credit for each feature contained in s, weighted by prefix
size. If the feature map is onto and has a positive equalizing law, every
active order k costs exactly (n choose k) − 1 coordinates.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Chain

variable {X Y I : Type*} [DecidableEq X] [Fintype X] [Fintype Y] {P : I → Vector Y}
    {J : Finset ℕ} {w : ℕ → ℝ}

/-- Action values at free feature coordinates. -/
def terms (J : Finset ℕ) (w : ℕ → ℝ) (s : Finset X) : Vector (Active X J) →ₗ[ℝ] ℝ :=
  w #s • ∑ t ∈ s.powerset, fill J t

def score (T : Vector Y →ₗ[ℝ] Vector (Active X J)) (w : ℕ → ℝ) (a : Order X) :=
  (gain (terms J w) a).comp T

def count (n : ℕ) (J : Finset ℕ) := (∑ j ∈ J, n.choose j) - #J

variable {T : Vector Y →ₗ[ℝ] Vector (Active X J)}

theorem terms_tie (hw : ∀ k, w k ≠ 0) (z : Vector (Active X J)) :
    Rewards.tied (gain (terms J w)) z ↔ ∀ b c, index J b = index J c → z b = z c := by
  rw [tie_iff,← fill_level]
  conv_rhs => rw [← zeta_level,← rescale_level hw]
  simp [terms,zeta,LinearMap.sum_apply]

omit [Fintype Y] in
theorem score_tie (hw : ∀ k, w k ≠ 0) (p : Vector Y) :
    Rewards.tied (score T w) p ↔ ∀ b c, index J b = index J c → T p b = T p c :=
  terms_tie hw (T p)

theorem score_rank (hw : ∀ k, w k ≠ 0) (hJ : ∀ j ∈ J, j ≤ Fintype.card X)
    (hT : Function.Surjective T) (a : Order X) :
    Rewards.rank (score T w) a = count (Fintype.card X) J := by
  have hκ := index_onto hJ
  rw [Rewards.kernel_rank (W := gain (terms J w)) a T hT (fun _ _ => rfl)
    (liftSize (index J)) (size_inj hκ) (fun z => (terms_tie hw z).trans (size_range _ hκ z).symm),
    active_card,Fintype.card_coe]
  rfl

theorem sharp [Nonempty Y] (hw : ∀ k, w k ≠ 0) (hJ : ∀ j ∈ J, j ≤ Fintype.card X)
    (hT : Function.Surjective T) {p : Vector Y} (hp : ∀ y, 0 < p y)
    (he : ∀ b c, index J b = index J c → T p b = T p c) (hr : Rewards.Rich P (score T w)) :
    Exact P (fun i => Rewards.optimal (score T w) (P i)) (count (Fintype.card X) J) := by
  rw [← score_rank hw hJ hT (ref X)]
  exact Rewards.sharp _ hp ((score_tie hw p).mpr he) hr

omit [Fintype Y] in
/-- Arbitrary-order prefix features can equivalently be specified through
expected values on individual outcomes. -/
theorem on_atom [DecidableEq Y] (a : Order X) (y : Y) : score T w a (Pi.single y 1) =
    walk (fun s => w #s * ∑ t ∈ s.powerset, fill J t (T (Pi.single y 1))) ∅ a.val := by
  simp [score,gain,eval,terms,LinearMap.sum_apply]

/-- A distribution supported on an arbitrary face, or the entire simplex,
may be used on the upper side. For the lower side we need a channel from a
rich experiment preserving the set of optimizing actions. -/
theorem through_channel {Z K : Type*} [Fintype Z] {Q : K → Vector Z}
    {R : Order X → Vector Z →ₗ[ℝ] ℝ} {d : ℕ} (hs : Exact Q (fun i => Rewards.optimal R (Q i)) d)
    (hP : ∀ i, ∑ y, P i y = 1) (hd : Rewards.rank (score T w) (ref X) = d)
    (f : K → I) (M : Z → Vector Y) (hm : ∀ z y, 0 ≤ M z y)
    (he : ∀ i y, ∑ z, Q i z * M z y = P (f i) y)
    (ha : ∀ i, Rewards.optimal (score T w) (P (f i)) = Rewards.optimal R (Q i)) :
    Exact P (fun i => Rewards.optimal (score T w) (P i)) d := by
  refine ⟨?_,fun k h => hs.lower _ ?_⟩
  · rw [← hd]
    exact Rewards.upper one_pos hP _ fun _ => Set.Subset.rfl
  have hi := (h.restrict f).channel M hm he
  simpa only [ha] using hi

end ConvexReports.Chain
