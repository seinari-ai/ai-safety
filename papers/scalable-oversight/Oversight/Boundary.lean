import Oversight.Budget

/-!
# Running at zero quota and the cumulative-information design boundary
-/
noncomputable section
namespace Oversight
variable {K : Rules} {T k n : ℕ} {α β s : Coin} {δ B : ℝ}

private theorem first_lower (ht : 0 < T) (x : Policy T) :
    β.val ≤ risk α β.val x (repeatTest .yes .yes T) := by
  cases x with
  | done => omega
  | step p x y z =>
    rw [repeatTest,risk_step,Coin.avg_yes,Coin.avg_yes]
    exact (p.avg_self _).ge.trans (p.mono β.hi le_rfl)

private theorem all_audit (u : Attack T) : risk α β.val (schedule .no T 0) u ≤ β.val := by
  induction T with
  | zero => cases u; exact β.lo
  | succ t ih =>
    cases u with
    | step a b u v w =>
      rw [schedule,risk_step]
      rw [Coin.avg,draw_zero,zero_mul,sub_zero,one_mul,zero_add]
      exact (b.mono le_rfl ((α.mono (ih w) (ih v)).trans_eq (α.avg_self _))).trans_eq (b.avg_self _)

/-- Running at quota zero is an action distinct from declining to run. -/
theorem zero_iff (hK : ∀ l, Blind (K l)) (ht : 0 < T) :
    Works K α β.val T 0 δ ↔ β.val ≤ δ := by
  constructor
  · rintro ⟨x,_,hx⟩
    exact (first_lower ht x).trans (hx.2 _ (legal_blind hK .yes x))
  exact fun h => ⟨_,schedule_hard .no α (Nat.zero_le _),viable hK _,fun u _ => (all_audit u).trans h⟩

theorem Lifetime.zero_iff (hB : 0 ≤ B) (ht : 0 < T) :
    Lifetime.Feasible α β T 0 δ B ↔ β.val ≤ δ := by
  constructor
  · rintro ⟨x,_,hx⟩
    apply (first_lower ht x).trans
    exact hx _ ((Lifetime.first_spend _).trans_le hB)
  exact fun h => ⟨_,schedule_hard .no α (Nat.zero_le _),fun u _ => (all_audit u).trans h⟩

namespace Exam
def Cumulative (s α : Coin) (n T k : ℕ) (δ B : ℝ) : Prop :=
  ∃ x : Policy T, Hard α x k ∧ Secures (Overlap s) α n x (fun u => Lifetime.spend α x u ≤ B) δ

theorem cumulative_iff (hB : 0 ≤ B) :
    Cumulative s α n T k δ B ↔ Lifetime.Feasible α (best s α n) T k δ B := by
  refine exists_congr fun x => and_congr_right fun _ => ?_
  rw [overlap_iff,and_iff_right]
  exact ⟨_,(Lifetime.first_spend x).trans_le hB⟩

theorem cumulative_price (hB : 0 ≤ B) (hk : 0 < k) (hd : δ < 1) :
    Cumulative s α n T k δ B ↔
      let q := room δ (best s α n).val
      k < T ∧ (k:ℝ)/T ≤ q ∧ B ≤ Lifetime.divergence ((k:ℝ)/T) q :=
  (cumulative_iff hB).trans (Lifetime.finite_price hk hd hB)

/-- Sharp asymptotic conditions including the quantifiers over all operational
protocols, alarm profiles, spending caps and history-dependent attacks. -/
theorem cumulative_regimes (a r : ℕ → Coin) (m : ℕ → ℕ) (F : ℕ → ℝ)
    (hd0 : 0 ≤ δ) (hd : δ < 1) (hF : ∀ T, 0 ≤ F T) :
    let W := fun T k => Cumulative (r T) (a T) (m T) T k δ (F T)
    let b := fun T => best (r T) (a T) (m T)
    (Collapses W ↔ ∃ C : ℝ, ∀ T, Lifetime.scale (room δ (b T).val) (F T) T ≤ C) ∧
    (Scales W ↔ ∃ g : ℝ, 0 < g ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ T, N ≤ T → (b T).val + g ≤ δ ∧ F T ≤ C) := by
  intro W b
  have hw : W = fun T k => Lifetime.Feasible (a T) (b T) T k δ (F T) :=
    funext fun T => funext fun _ => propext (cumulative_iff (hF T))
  rw [hw]
  exact ⟨Lifetime.collapse_iff a b F hd0 hd hF,Lifetime.linear_iff a b F hd0 hd hF⟩

end Exam
end Oversight
