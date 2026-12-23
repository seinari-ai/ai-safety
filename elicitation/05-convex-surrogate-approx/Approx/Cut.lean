import Approx.Projection

/-! # One-sided rank deletion from a functional on outcome mixtures

In contrast with two-sided deletion we need an upper bound on the price
of an atom, not a bound on its absolute value. This lets us use a quadratic
form nonnegative on the whole probability simplex.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx
open Rewards

variable {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] [DecidableEq Y]
    {R : A → Vector Y →ₗ[ℝ] ℝ} {ε : ℝ}

theorem one_sided (hε : 0 ≤ ε) (a : A) (v : Vector Y) (g : Vector Y →ₗ[ℝ] ℝ)
    (hg : ∀ x, tied R x → g x = 0) (hp : 0 < g v) (h : ∀ y, g (Pi.single y 1) ≤ g v)
    (hv : ∀ i j, R i v - R j v ≤ ε) : dim R hε < rank R a := by
  let T := (diff R a).rangeRestrict
  obtain ⟨s,hs⟩ := T.exists_rightInverse_of_surjective (LinearMap.range_rangeRestrict _)
  let f := g.comp s
  have he (x : Vector Y) : f (T x) = g x := by
    have hh : diff R a (s (T x) - x) = 0 := by
      rw [map_sub,sub_eq_zero]; exact congrArg Subtype.val (LinearMap.congr_fun hs (T x))
    exact sub_eq_zero.mp (by simpa only [map_sub,f,LinearMap.comp_apply] using hg _ ((Rewards.zero_iff _ _).mp hh))
  apply Inball.drop hε
  refine ⟨T v,fun i j => ?_,f,?_,?_⟩
  · change R i v - R a v - (R j v - R a v) ≤ ε
    rw [sub_sub_sub_cancel_right]; exact hv i j
  · intro hn; have hh := he v; rw [hn,LinearMap.zero_apply] at hh; exact hp.ne hh
  rintro _ ⟨p,hp,rfl⟩
  change f (T p) ≤ f (T v)
  rw [he,he,← sum_basis p g]
  refine (sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left (h y) (hp.1 y))).trans_eq ?_
  rw [← sum_mul,hp.2,one_mul]

theorem cut_ratio (hε : 0 ≤ ε) (a : A) (v : Vector Y) (g : Vector Y →ₗ[ℝ] ℝ)
    (hg : ∀ x, tied R x → g x = 0) (hp : 0 < g v) (h : ∀ y, g (Pi.single y 1) ≤ 1)
    (hv : ∀ i j, R i v - R j v ≤ ε * g v) : dim R hε < rank R a := by
  have he : g ((g v)⁻¹ • v) = 1 := by rw [map_smul,smul_eq_mul,inv_mul_cancel₀ hp.ne']
  refine one_sided hε a ((g v)⁻¹ • v) g hg (he.symm ▸ one_pos) (fun y => (h y).trans_eq he.symm) ?_
  intro i j
  rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_sub,inv_mul_le_iff₀ hp,mul_comm]
  exact hv i j

end ConvexReports.Approx
