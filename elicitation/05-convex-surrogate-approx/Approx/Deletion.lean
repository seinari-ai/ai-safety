import Approx.Features

/-!
# Removing one exact dimension

A functional that vanishes on the tie space can be used to remove a weak
signal by an explicit rank-one perturbation. Its size is measured on atoms.
-/

noncomputable section
open Module
open scoped Classical
namespace ConvexReports.Approx
open Rewards

variable {A Y : Type*} [Fintype A] [Nonempty A] [Fintype Y] [DecidableEq Y]
    {R : A → Vector Y →ₗ[ℝ] ℝ} {ε B : ℝ}

theorem deletion (hε : 0 ≤ ε) (a : A) (v : Vector Y) (g : Vector Y →ₗ[ℝ] ℝ)
    (hg : ∀ x, tied R x → g x = 0) (hp : 0 < g v) (h : ∀ y, |g (Pi.single y 1)| ≤ 1)
    (hv : ∀ b, |R b v| ≤ B) (ht : 2*B ≤ ε * g v) : dim R hε < rank R a := by
  let W (b : A) := R b - (R b v / g v) • g
  have he (b : A) (p : Vector Y) : W b p = R b p - (R b v / g v) * g p := rfl
  have hk : (diff R a).ker < (diff W a).ker := by
    constructor
    · intro p h₁
      rw [LinearMap.mem_ker,Rewards.zero_iff] at h₁ ⊢
      intro b c; rw [he,he,hg p h₁,h₁ b c]; ring
    · intro h₁
      have h₂ : v ∈ (diff W a).ker := by
        rw [LinearMap.mem_ker,Rewards.zero_iff]
        intro b c
        simp only [he,div_mul_cancel₀ _ hp.ne',sub_self]
      exact hp.ne' (hg _ ((Rewards.zero_iff a v).mp (LinearMap.mem_ker.mp (h₁ h₂))))
  have hd : rank W a < rank R a := by
    have hk' := Submodule.finrank_lt_finrank_of_lt hk
    have h₁ := (diff W a).finrank_range_add_finrank_ker
    have h₂ := (diff R a).finrank_range_add_finrank_ker
    unfold rank; omega
  refine lt_of_le_of_lt (minimal hε (proxy (W := W) a (fun _ => - (B / g v)) ?_)) hd
  intro b y
  have hb : |R b v / g v * g (Pi.single y 1)| ≤ B / g v := by
    rw [abs_mul,abs_div,abs_of_pos hp]
    exact (mul_le_of_le_one_right (by positivity) (h y)).trans
      (div_le_div_of_nonneg_right (hv b) hp.le)
  have hu : 2 * (B / g v) ≤ ε := by rw [← mul_div_assoc,div_le_iff₀ hp]; exact ht
  rw [he,sub_sub_cancel]
  exact ⟨(abs_le.mp hb).1,by linarith [(abs_le.mp hb).2]⟩

end ConvexReports.Approx
