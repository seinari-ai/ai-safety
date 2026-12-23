import Approx.JL
import Approx.Features

/-! # Bilinear certificates over the relevance alphabet -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Rewards JL

variable {A X I : Type*} [Fintype X] [Fintype I] [DecidableEq X] [Fintype A] [Nonempty A]
    {ε : ℝ} {R : A → Vector (Finset X) →ₗ[ℝ] ℝ}

theorem sketch (hε : 0 ≤ ε) (f : A → Vector I) (g : Finset X → Vector I)
    (h : ∀ a y, |R a (Pi.single y 1) - dot (f a) (g y)| ≤ ε/2) :
    dim R hε ≤ Fintype.card I := by
  let W (a : A) := test (fun y => dot (f a) (g y))
  let a := Classical.arbitrary A
  have hp : can R ε (rank W a) := by
    refine proxy a (fun _ => -(ε/2)) (fun b y => ?_)
    rw [show W b (Pi.single y 1) = dot (f b) (g y) from test_atom _ _]
    obtain ⟨hl,hr⟩ := abs_le.mp (h b y)
    exact ⟨hl,by linarith⟩
  refine (minimal hε hp).trans ?_
  let T := LinearMap.pi (fun i : I => test (fun y => g y i))
  have hk : T.ker ≤ (diff W a).ker := by
    intro p hp
    have he (i : I) : ∑ y, p y * g y i = 0 := by
      rw [← test_apply]; exact congrFun (LinearMap.mem_ker.mp hp) i
    have hw (b : A) : W b p = 0 := by
      simp only [W,test_apply,dot,mul_sum]
      rw [sum_comm]
      apply sum_eq_zero; intro i _
      simp_rw [mul_left_comm (p _) (f b i),← mul_sum,he,mul_zero]
    rw [LinearMap.mem_ker,Rewards.zero_iff]
    exact fun i j => (hw i).trans (hw j).symm
  have h₁ := Submodule.finrank_mono hk
  have h₂ := T.range.finrank_le
  rw [finrank_pi] at h₂
  have h₃ := T.finrank_range_add_finrank_ker
  have h₄ := (diff W a).finrank_range_add_finrank_ker
  unfold rank; omega

/-- Stack row features; an outcome addresses just one block. -/
theorem stack {J : I → Type*} [∀ i, Fintype (J i)] (f : ∀ i, Vector (J i))
    (g : ∀ i, Vector (J i)) (p : I → Prop) [DecidablePred p] (i : I)
    (h : ∀ j, p j ↔ j = i) :
    dot (fun u : Sigma J => f u.1 u.2) (fun u => if p u.1 then g u.1 u.2 else 0) =
      dot (f i) (g i) := by
  rw [dot,Fintype.sum_sigma]
  simp [h,mul_ite,dot,sum_ite_irrel]

end ConvexReports.Approx
