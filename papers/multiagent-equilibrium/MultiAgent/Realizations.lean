import MultiAgent.Machine

/-! The class of admissible controllers can actually distinguish the two
extremal realizations. The uniformity theorem is about implementability,
not pointwise invariance of all source profiles. -/
namespace MultiAgent
open Machine ReflectiveOracle

namespace Echo

def game : EmbeddedGame 1 := ⟨1, fun x _ => (x 0).val⟩

def p : Codes game := fun _ => ⟨0, .emit (.react
  (fun s => .copy (0,s)) (fun _ v _ => if v (0,none) then 1 else 0))⟩

noncomputable def M := network p (fun _ => 0)

private theorem constant_calibrated (c : Prob) (h : c = zeroP ∨ c = oneP) :
    M.Calibrated (fun _ => c) := by
  intro j
  have e : M.chance (fun _ => c) j = c.val := by
    change (1 - (0 : ℝ)) * c.val + 0 * (1 - c.val) = c.val
    simp
  rw [e]
  have hc : (M.cut j).val = 1/2 := rfl
  rw [hc]
  rcases h with rfl | rfl <;> simp only [zeroP, oneP] <;> constructor <;> intro <;>
    first | exact True.intro | linarith

theorem different : play p least 0 = 0 ∧ play p greatest 0 = 1 := by
  let j : game.Port := (0,0,none)
  have hl : least.prob M ≤ fun _ => zeroP :=
    M.step.lfp_le_fixed ((M.fixed_iff _).mpr (constant_calibrated _ (.inl rfl)))
  have hg : (fun _ => oneP) ≤ greatest.prob M :=
    M.step.le_gfp ((M.fixed_iff _).mpr (constant_calibrated _ (.inr rfl))).ge
  have h0 := least.impossible M j (le_antisymm (hl j) (least.prob M j).property.1)
  have h1 := greatest.sure M j (le_antisymm (greatest.prob M j).property.2 (hg j))
  change (if least.bit M j then (1 : game.Move) else 0) = 0 ∧
    (if greatest.bit M j then (1 : game.Move) else 0) = 1
  rw [h0, h1]
  exact ⟨rfl,rfl⟩

end Echo
end MultiAgent
