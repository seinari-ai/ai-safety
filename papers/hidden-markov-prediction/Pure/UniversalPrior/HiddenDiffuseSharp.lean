import Pure.UniversalPrior.HiddenSeparation
import Pure.UniversalPrior.HiddenHitting

/-! A common destination from all accessible vertices forces diffuse mass
zero or one. Unreachable terminal classes may differ, and are precisely
what allows the full change hierarchy under this promise. -/
namespace UniversalPrior.Hidden
open Finset MeasureTheory Weak
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

theorem single_diffuse (h : ∃ t, Access c t ∧ ∀ s, Access c s → Reach c s t) :
    diffuse c = if Branch c then 1 else 0 := by
  split
  · rename_i hb
    obtain ⟨t,_,dest⟩ := h
    obtain ⟨u,hu,hc,hs⟩ := hb
    have all (s) (ha : Access c s) : Split c s :=
      split_pull c (onward c (dest s ha) (hc t (dest u hu))) hs
    let g (s) := if Access c s then 1 - diffuse (fromState c s) else 0
    have bd (s) (cl : Closed c s) : g s = 0 := by
      by_cases ha : Access c s <;> simp [g,ha,diffuse_closed c s cl]
      rw [if_pos (all s ha),sub_self]
    have harm (s) (_ : ¬ Closed c s) (hp : 0 < g s) : g s = ∑ b, ∑ j, c.step s b j * g j := by
      have ha : Access c s := by by_contra bad; simp [g,bad] at hp
      have eq (b j) : c.step s b j * g j = c.step s b j * (1 - diffuse (fromState c j)) := by
        by_cases pos : 0 < c.step s b j
        · obtain ⟨r,hr,rs⟩ := (access_iff c s).mp ha
          have ac := (access_iff c j).mpr ⟨r,hr,onward c rs ⟨[b],by simpa using pos⟩⟩
          rw [show g j = _ from if_pos ac]
        · rw [le_antisymm (le_of_not_gt pos) (step_nonneg c s b j),zero_mul,zero_mul]
      simp only [eq,mul_sub,mul_one,sum_sub_distrib,c.sum]
      unfold g; rw [if_pos ha,diffuse_step]
    have ge (s) : c.initial s ≤ c.initial s * diffuse (fromState c s) := by
      by_cases hi : 0 < c.initial s
      · have ha : Access c s := ⟨[],by rwa [flow_nil]⟩
        have le := max_reach c g bd harm s
        rw [show g s = _ from if_pos ha] at le
        exact le_mul_of_one_le_right hi.le (sub_nonpos.mp le)
      · rw [le_antisymm (le_of_not_gt hi) (init_nonneg c s),zero_mul]
    apply le_antisymm
    · unfold diffuse; rw [probReal_compl_eq_one_sub (countable_pointAtoms _).measurableSet]
      exact sub_le_self _ measureReal_nonneg
    · rw [diffuse_initial,← c.init_sum]; exact sum_le_sum (fun s _ => ge s)
  · rename_i hn
    exact le_antisymm (le_of_not_gt (fun hp => hn ((branch_iff_diffuse c).mpr hp))) measureReal_nonneg

theorem diffuse_sharp (n : ℕ) : ∃ c : ℕ → Chain (Fin (n+1)), NamedRational c ∧
    ∀ q : ℝ, 0 ≤ q → q < 1 → ¬ Level (2*n) (fun x => q < diffuse (c x)) ∧
      ¬ ComputablePred (fun x => q < diffuse (c x)) := by
  obtain ⟨c,hc,hl,hn⟩ := sharp_noncomputable n
  refine ⟨c,hc,fun q lo hi => ?_⟩
  have e : (fun x => q < diffuse (c x)) = fun x => Branch (c x) := by
    funext x; apply propext; rw [single_diffuse _ (hc.single x)]
    split <;> simp [*,lo.not_gt]
  rw [e]; exact ⟨hl,hn⟩

#print axioms single_diffuse
#print axioms diffuse_sharp
end UniversalPrior.Hidden
