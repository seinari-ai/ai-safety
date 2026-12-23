import Pure.ControlledBudget
import Pure.ControlledWarm


/-! Minimax expected duration. The admissible costs include every bounded
experiment and the limits of convergent truncations, with both expectations. -/
namespace Controlled.State
open Filter Topology Machine Coin Real
noncomputable section
variable {A S U : Type} [Fintype S] [Fintype U] {P : Machine A Bool S} {Q : Machine A Bool U}
  {ε δ τ : ℝ} {D : ℕ}

def costs (P : Machine A Bool S) (Q : Machine A Bool U) (ε : ℝ) : Set ℝ :=
  {z | (∃ (k : ℕ) (e : Experiment A Bool k), 1-ε ≤ P.report e ∧ Q.report e ≤ ε ∧
      z = max (P.expected e) (Q.expected e)) ∨
    ∃ (e : ∀ k, Experiment A Bool k) (a b m n : ℝ),
      Tendsto (fun k => P.report (e k)) atTop (𝓝 a) ∧
      Tendsto (fun k => Q.report (e k)) atTop (𝓝 b) ∧
      Tendsto (fun k => P.expected (e k)) atTop (𝓝 m) ∧
      Tendsto (fun k => Q.expected (e k)) atTop (𝓝 n) ∧ 1-ε ≤ a ∧ b ≤ ε ∧ z = max m n}

def minimax (P : Machine A Bool S) (Q : Machine A Bool U) (ε : ℝ) := sInf (costs P Q ε)

/-- The two requirements are expressed entirely by transcript laws. -/
structure Observable (P : Machine A Bool S) (Q : Machine A Bool U) (D : ℕ) (τ δ b : ℝ) : Prop where
  positive : 0 < τ
  small : (1+δ)*τ < 1
  budget : ∃ V, P.Budget Q (2*((1+δ)*τ)^2/(1-(1+δ)*τ)) V ∧ V [] ≤ b
  policy : ∃ G, Reaches G D [] ∧ P.CanExtract Q G (high ((1-δ)*τ)) (low ((1-δ)*τ))

variable {b : ℝ} (g : Observable P Q D τ δ b) (p : 0 < δ) (q : δ < 1) (he : 0 < ε) (hf : ε < 1/2)
include g p he hf

theorem lower {z} (hz : z ∈ costs P Q ε) :
    (constant ε-b/2) * (1-(1+δ)*τ) / (1+δ)^2 ≤ τ^2 * z := by
  obtain ⟨V,h,v⟩ := g.budget
  have hr : 0 < (1-ε)/ε := div_pos (by linarith) he
  have r := inv_pos.mpr hr
  have t := sub_pos.mpr g.small
  have cap : 0 ≤ 2*((1+δ)*τ)^2/(1-(1+δ)*τ) := by positivity
  have a : (1-2*ε) * target ε ≤ z * (2*((1+δ)*τ)^2/(1-(1+δ)*τ)) + b := by
    rcases hz with ⟨k,e,x,y,rfl⟩ | ⟨e,i,j,m,n,u,w,s,_,x,y,rfl⟩
    · exact (score_lower he hf.le x y).trans ((h.score_bound e hr r).trans
        (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) cap) v))
    · exact (score_lower he hf.le x y).trans ((h.limit e u w s hr r).trans
        (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) cap) v))
  rw [← sub_le_iff_le_add,← mul_div_assoc,le_div_iff₀ t] at a
  rw [div_le_iff₀ (by positivity),constant]; linarith only [a]

include q

theorem upper : ∃ z ∈ costs P Q ε,
    τ^2 * z ≤ τ^2 * D + envelope ε ((1-δ)*τ) / (1-δ)^2 := by
  have l := sub_pos.mpr q
  have h := mul_pos l g.positive
  have b := (mul_lt_mul_of_pos_right (show 1-δ < 1+δ by linarith) g.positive).trans g.small
  obtain ⟨k,t,a,c,u,v⟩ := achievable h b he hf
  obtain ⟨G,reach,ext⟩ := g.policy
  obtain ⟨e,r,s,i,j⟩ := ext.warm reach t
  refine ⟨_,Or.inl ⟨_,e,a.trans r.ge,s.le.trans c,rfl⟩,?_⟩
  rw [i,j,max_add_add_left, mul_add]
  apply add_le_add_right
  rw [le_div_iff₀ (by positivity),mul_comm _ ((1-δ)^2),← mul_assoc,← mul_pow]
  rw [mul_max_of_nonneg _ _ (sq_nonneg _)]
  exact max_le u v

theorem bounds :
    (constant ε-b/2) * (1-(1+δ)*τ) / (1+δ)^2 ≤ τ^2 * minimax P Q ε ∧
    τ^2 * minimax P Q ε ≤ τ^2 * D + envelope ε ((1-δ)*τ) / (1-δ)^2 := by
  obtain ⟨z,hz,cap⟩ := upper g p q he hf
  have pos := pow_pos g.positive 2
  have low := fun x hx => (div_le_iff₀' pos).mpr (lower g p he hf (z:=x) hx)
  exact ⟨(div_le_iff₀' pos).mp (le_csInf ⟨z,hz⟩ low),
    (mul_le_mul_of_nonneg_left (csInf_le ⟨_,low⟩ hz) pos.le).trans cap⟩

#print axioms bounds
end
end Controlled.State
