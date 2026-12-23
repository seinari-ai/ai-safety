import Approx.Cut

/-! # Polar test for persistence

Every failed ball inclusion at a strictly positive tie has a normalized
supporting price. For a uniform tie its strict positivity follows by
summing prices over all the point masses.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Inball
open Rewards Targets

variable {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] [DecidableEq Y] [Nonempty Y]
    {R : A → Vector Y →ₗ[ℝ] ℝ} {o : A} {ε : ℝ}

omit [Nonempty A] in
theorem polar (ht : tied R (fun _ => 1)) (hε : 0 ≤ ε) (h : ¬ inside R o ε) :
    ∃ (v : Vector Y) (g : Dual ℝ (Vector Y)), (∀ x, tied R x → g x = 0) ∧
      (∀ y, g (Pi.single y 1) ≤ 1) ∧ (∀ i j, |R i v - R j v| ≤ ε) ∧ g v = 1 := by
  obtain ⟨w,hw,f,hf,he⟩ := boundary hε h
  let T := (diff R o).rangeRestrict
  have hs : Function.Surjective T := LinearMap.range_eq_top.mp (LinearMap.range_rangeRestrict _)
  obtain ⟨v,hv⟩ := hs w
  let F := f.comp T
  have van (x) (hx : tied R x) : F x = 0 := by
    have h₀ : T x = 0 := Subtype.ext ((Rewards.zero_iff o x).mpr hx)
    rw [show F = f.comp T from rfl,LinearMap.comp_apply,h₀,map_zero]
  have ha (y : Y) : F (Pi.single y 1) ≤ f w := he _ ⟨Pi.single y 1,
    ⟨fun i => by simp only [Pi.single_apply]; split <;> norm_num,by simp⟩,rfl⟩
  have hp : 0 < f w := by
    by_contra! hh
    have hu : (∑ y, F (Pi.single y 1)) = 0 := by
      simpa only [one_mul] using (sum_basis (fun _ => 1) F).trans (van _ ht)
    have h₀ := (sum_eq_zero_iff_of_nonpos (fun y _ => (ha y).trans hh)).mp hu
    apply hf; apply LinearMap.ext; intro x
    obtain ⟨z,rfl⟩ := hs x
    change F z = 0
    rw [← sum_basis z F]; exact sum_eq_zero fun i hi => by rw [h₀ i hi,mul_zero]
  refine ⟨v,(f w)⁻¹ • F,fun x hx => by simp [van x hx],fun y => ?_,?_,?_⟩
  · rw [LinearMap.smul_apply,smul_eq_mul,inv_mul_le_iff₀ hp,mul_one]; exact ha y
  · rw [← hv] at hw
    change ∀ i j, R i v - R o v - (R j v - R o v) ≤ ε at hw
    simp only [sub_sub_sub_cancel_right] at hw
    exact fun i j => abs_le.mpr ⟨by linarith only [hw j i],hw i j⟩
  rw [LinearMap.smul_apply,smul_eq_mul,show F v = f w from congrArg f hv,inv_mul_cancel₀ hp.ne']

theorem resistance (ht : tied R (fun _ => 1)) (hε : 0 ≤ ε)
    (h : ∀ (v : Vector Y) (g : Dual ℝ (Vector Y)), (∀ x, tied R x → g x = 0) →
      (∀ y, g (Pi.single y 1) ≤ 1) → (∀ i j, |R i v - R j v| ≤ 2*ε) → g v < 1) :
    dim R hε = rank R o := by
  apply full hε; by_contra he
  obtain ⟨v,g,hg,hu,hv,hh⟩ := polar ht (by positivity) he
  exact (h v g hg hu hv).ne hh

end ConvexReports.Approx.Inball
