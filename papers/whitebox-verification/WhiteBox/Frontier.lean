import WhiteBox.Hash
import WhiteBox.Rate
import WhiteBox.Moments

/-! The optimal adaptive bounded-mask budget, within explicit factors depending
on sparsity alone, including arbitrary seed budgets and adversarial errors. -/
namespace WhiteBox.Robust
noncomputable section

variable {B D C : Type} [Fintype B] [Fintype D] {s L f : ℕ} {ρ η δ : ℝ}
  {obs : (B → Vec D) → C} {bad : (B → Vec D) → Prop}

def maskFactor (s : ℕ) : ℝ := rateConstant s * (2*s*s : ℝ)

theorem upper (H : Shell obs bad s ρ) (hn : 2 ≤ Fintype.card B) (hl : f+1 ≤ L)
    (hs : 2 ≤ s) (hd : 0 < δ) (hd' : δ < 1/2) :
    ∃ p, Can obs bad L f p (δ*ρ) ∧ (p:ℝ) ≤ maskFactor s * rate (Fintype.card B) L (f+1) δ := by
  obtain ⟨q,t,hq,scale,ht,code⟩ := rate_upper hn (Nat.succ_pos _) hl hd hd' hs
  have hc : ∃ a : Fin L → Fin t → B → Fin q, ∀ T : Finset B, T.card ≤ s →
      ∀ J : Finset (Fin L), J.card = f+1 → ∃ i ∈ J, ∃ j, Set.InjOn (a i j) T := by
    rcases code with c|c
    · exact hash (by omega) hn (Nat.succ_pos _) hl hq c
    · obtain ⟨a,ha⟩ := hash (s := s) (L := 1) (h := 1) (t := t) (by omega) hn
        (by decide) le_rfl hq (by simpa using c)
      refine ⟨fun _ => a 0,fun T ht J hj => ?_⟩
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
      obtain ⟨k,_,j,hj'⟩ := ha T ht Finset.univ (by simp)
      rw [Subsingleton.elim k 0] at hj'
      exact ⟨i,hi,j,hj'⟩
  obtain ⟨a,ha⟩ := hc
  choose m hm using fun i j => block (D := D) (a i j) hq hs hd hd' scale
  let e := Fintype.equivFinOfCardEq (α := Fin t × Fin (2*s*s))
    (show Fintype.card (Fin t × Fin (2*s*s)) = t*(2*s*s) by simp)
  refine ⟨t*(2*s*s),compile (fun i j => m i (e.symm j).1 (e.symm j).2) ?_,?_⟩
  · intro X hx ho J hj
    obtain ⟨⟨T,hT⟩,hX⟩ := H.large X hx ho
    obtain ⟨i,hi,j,hj'⟩ := ha T.val T.property J hj
    obtain ⟨k,hk⟩ := hm i j T.val T.property hj' X hT ρ H.positive hX
    exact ⟨i,hi,e (j,k),by simpa only [e.symm_apply_apply] using hk⟩
  · push_cast
    unfold maskFactor
    convert mul_le_mul_of_nonneg_right ht (show (0:ℝ) ≤ 2*s*s by positivity) using 1 <;>
      first | rfl | ring

/-- The middle quantity is the attained minimum, not the cost of a
particular nonadaptive class. `seed_reduction` uses L = R-b. -/
theorem frontier (H : Shell obs bad s ρ) (hn : 2 ≤ Fintype.card B) (hl : f+1 ≤ L)
    (hs : 2 ≤ s) (hd : 0 < η/ρ) (hd' : η/ρ < 1/2) :
    ∃ p, IsLeast {n : ℕ | Can obs bad L f n η} p ∧
      rate (Fintype.card B) L (f+1) (η/ρ) ≤ 8*(p:ℝ) ∧
      (p:ℝ) ≤ maskFactor s * rate (Fintype.card B) L (f+1) (η/ρ) := by
  classical
  obtain ⟨u,hu,hb⟩ := upper H hn hl hs hd hd'
  have he := div_mul_cancel₀ η H.positive.ne'
  rw [he] at hu
  have existsP : ∃ p, Can obs bad L f p η := ⟨u,hu⟩
  have hp := Nat.find_spec existsP
  obtain ⟨pos,prod,pairs⟩ := lower H hn hl hd he.le hp
  exact ⟨Nat.find existsP,⟨hp,fun _ h => Nat.find_min' existsP h⟩,
    rate_lower hn (Nat.succ_pos _) hl hd hd' pos rfl prod pairs,
    (Nat.cast_le.mpr (Nat.find_min' existsP hu)).trans hb⟩

/-- The two regimes together on the routed network, with precisely the paid
mask operation `mixPatch` and the original full report and behavioral bad set. -/
theorem network_frontier {F : Type} [Fintype F] {w : Trial F D C} {H : Submodule ℝ (Vec D)}
    (hw : w.Regular) (hf : w.monitor.Fiber w.ε H) (hr : 0 < Module.finrank ℝ H)
    (hs : 2 ≤ w.s) (hm : w.margin ≤ w.gain*w.ε) (hn : 2 ≤ Fintype.card w.Branch)
    (hl : f+1 ≤ L) (he : 0 < η) :
    let δ := η / (w.margin / w.gain)
    (1/2 ≤ δ → ∀ p, ¬ Can w.report w.Bad L f p η) ∧
    (δ < 1/2 → ∃ p, IsLeast {n : ℕ | Can w.report w.Bad L f n η} p ∧
      rate (Fintype.card w.Branch) L (f+1) δ ≤ 8*(p:ℝ) ∧
      (p:ℝ) ≤ maskFactor w.s * rate (Fintype.card w.Branch) L (f+1) δ) := by
  have h := network_shell hw hf hr hs hm
  exact ⟨fun hd _ => barrier h hn hl (by linarith [(le_div_iff₀ h.positive).mp hd]),
    frontier h hn hl hs (div_pos he h.positive)⟩

end
end WhiteBox.Robust
