import Pure.ObjectiveRegularize
import Pure.ObjectiveBranchEffective
import Pure.ObjectiveMoving

/-! One tilted minimizer gives a positive residual excess, global forward
slope gain and successful tests arbitrarily close to that same minimizer. -/
namespace ObjectiveTransport.Triple.CPZProof
open Regularization

theorem wedge_min {f : Profile} {d : ℝ} (hf : Branch (balance 2 f)) (hd : 2 < d)
    (edge : ∀ x y, 0 ≤ x → 0 ≤ y → x+y=1 → d ≤ face f x y) :
    ∃ a b γ : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b < 1 ∧ 0 < γ ∧ 2*(1-a-b) < d-face f a b ∧
    (∀ u v, a ≤ u → b ≤ v → u+v ≤ 1 → (2+γ)*(u+v-a-b) ≤ face f u v - face f a b) ∧
    ∀ ε : ℝ, 0 < ε → ∃ x y t : ℝ, a ≤ x ∧ b ≤ y ∧ 0 < t ∧ x+y+t < 1 ∧ x+y+t < a+b+ε ∧
      ∀ s j : ℝ, 0 ≤ s → 0 ≤ j → t ≤ s+j → s ≤ 1-x-y →
        0 < initial (balance 2 f) t x y + error (balance 2 f) s x y + 1/(2:ℝ)*j := by
  have bal (x y : ℝ) : face (balance 2 f) x y = (face f x y + (x+y))/2 := by
    norm_num [face,balance]
  obtain ⟨α,hα,uα⟩ := exists_between (show 3/2 < (d+1)/2 by linarith)
  obtain ⟨a,b,ha,hb,strict,low,slope⟩ := tilt hf uα (by
    intro x y hx hy eq; rw [bal]; linarith [edge x y hx hy eq])
  refine ⟨a,b,2*α-3,ha,hb,strict,by linarith,?_,?_,?_⟩
  · rw [bal] at low; linarith [mul_lt_mul_of_pos_left strict (show 0 < 2*α-3 by linarith)]
  · intro u v hu hv uv
    have h := slope u v (ha.trans hu) (hb.trans hv) uv
    rw [bal,bal] at h; linarith only [h]
  intro ε he
  let r := 1-(a+b)
  have hr : 0 < r := sub_pos.mpr strict
  have eq : a+b+r=1 := by unfold r; ring
  have h := effective (branch hf ha hb hr eq) (α := α) (β := α) (by linarith)
    (by intro x y hx hy xy; rw [← mul_add]; exact tilted_blowup ha hb hr eq slope x y hx hy xy)
    (show 0 < ε/r/3 by positivity) (show 0 < (1:ℝ)/2 by norm_num)
  have e := pull_near hr eq h
  rwa [show r*(3*(ε/r/3)) = ε by field_simp] at e

#print axioms wedge_min
end ObjectiveTransport.Triple.CPZProof
