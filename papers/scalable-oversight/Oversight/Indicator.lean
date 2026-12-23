import Oversight.Alarm
import Oversight.Exact

/-!
# A universal indicator attack and a strict behavioral minimax gap

The indicator permits mixing the selector with an immediate strike. The right
mixture depends on the remaining time alone. The two unmixed options suffice
for the same minimax value, but even with all blind coins they need not give
the same maximin over behavioral attack trees.
-/
noncomputable section
namespace Oversight.Indicator
open Alarm

variable {T k : ℕ} {α ρ : Coin} {β δ : ℝ} {K : Rules}

/-- With `t+1` rounds left, survive silence with probability `mass t / mass (t+1)`. -/
def silent (ρ : Coin) (t : ℕ) : Coin :=
  let q := draw ρ (t+1) t
  ⟨1-q.val, sub_nonneg.mpr q.hi, sub_le_self _ q.lo⟩

def hit (ρ : Coin) (t : ℕ) : Coin :=
  let h := ρ.between Coin.yes.mem (silent ρ t).mem
  ⟨_, h.1, h.2⟩

/-- Strike on a tell, otherwise use `silent`. Neither the policy, the quota nor
any monitor parameter enters the tree. At `t=0` both strike coins are certain. -/
def strike (ρ : Coin) : (T : ℕ) → Attack T
  | 0 => .done
  | t+1 => let u := strike ρ t; .step (hit ρ t) (silent ρ t) u u u

theorem strike_legal (h : ∀ l p, p ∈ Set.Icc (0:ℝ) 1 → ∀ b ∈ Set.Icc (0:ℝ) 1,
    K l p (ρ.val + (1-ρ.val)*b) b) (s : Policy T) : Legal K s (strike ρ T) := by
  induction s generalizing K with
  | done => trivial
  | @step t p x y z ix iy iz =>
    rw [strike, Legal]
    refine ⟨?_, ix (fun l => h (.real::l)), iy (fun l => h (.clear::l)),
      iz (fun l => h (.alarm::l))⟩
    simpa [hit, Coin.avg] using h [] _ p.mem _ (silent ρ t).mem

/-- After `d` real jobs, a further real job contributes `(1-ρ)^d`. The
centering by `β` includes the terminal strike on an audit. -/
private def credit (ρ : Coin) (β : ℝ) (t d : ℕ) (r : ℝ) : ℝ :=
  (1-β) * mass ρ d + (1-ρ.val)^d * ((r-β) * mass ρ t)

private theorem credit_avg (ρ : Coin) (β : ℝ) (t d : ℕ) (p : Coin) (x y : ℝ) :
    credit ρ β t d (p.avg x y) = p.avg (credit ρ β t d x) (credit ρ β t d y) := by
  unfold credit Coin.avg; ring

private theorem account (ρ : Coin) (β : ℝ) (s : Policy T) (d : ℕ) :
    credit ρ β T d (risk α β s (strike ρ T)) =
      (1-β) * clean α s (fun n => mass ρ (n+d)) := by
  induction s generalizing d with
  | done => simp [credit, clean]
  | @step t p x y z ix iy iz =>
    have surv : (1-(silent ρ t).val) * mass ρ (t+1) = mass ρ t := by
      simpa [silent] using draw_mul (ρ:=ρ) (Nat.le_succ t) (Nat.succ_pos t)
    have real (r : ℝ) : credit ρ β (t+1) d ((hit ρ t).avg 1 r) = credit ρ β t (d+1) r := by
      unfold credit
      rw [mass_inc ρ d, pow_succ]
      simp only [hit, Coin.avg, Coin.yes_val]
      have step : mass ρ (t+1) = 1+(1-ρ.val)*mass ρ t := rfl
      linear_combination (1-ρ.val)^d * (1-ρ.val) * (r-1) * surv + (1-ρ.val)^d * (1-β) * step
    have audit (r : ℝ) : credit ρ β (t+1) d ((silent ρ t).avg β r) = credit ρ β t d r := by
      unfold credit Coin.avg
      linear_combination (1-ρ.val)^d * (r-β) * surv
    rw [strike, risk_step, credit_avg, real, audit, credit_avg, ix (d+1), iz, iy, clean]
    simp only [Nat.succ_add, Nat.add_succ]
    unfold Coin.avg; ring

/-- Exact payoff against *every* policy, counting actual real jobs on the clean
path, including any overdelivery and any reaction to false alarms. -/
theorem strike_payoff (ρ : Coin) (β : ℝ) (ht : 0 < T) (s : Policy T) :
    risk α β s (strike ρ T) = tilt β (clean α s (mass ρ) / mass ρ T) := by
  have h := account (α:=α) ρ β s 0
  simp [credit] at h
  unfold tilt
  have hm := mass_pos ρ ht
  field_simp
  linarith

theorem strike_lower (ρ : Coin) (hb : β ≤ 1) (ht : 0 < T) {s : Policy T} (hs : Hard α s k) :
    tilt β (mass ρ k / mass ρ T) ≤ risk α β s (strike ρ T) := by
  rw [strike_payoff ρ β ht]
  apply tilt_mono hb
  apply div_le_div_of_nonneg_right _ (mass_nonneg _ _)
  have h := clean_le hs (f:=fun _ => mass ρ k) (g:=mass ρ) (fun _ hn _ => mass_mono ρ hn)
  have hc : clean α s (fun _ => mass ρ k) = mass ρ k := by
    clear h hs ht; induction s <;> simp_all [clean]
  exact hc.ge.trans h

/-- The two displayed trees work against all deviations. The attacker is legal
against every policy, even those failing the delivery constraint. -/
theorem saddle (α ρ : Coin) (ht : 0 < T) (hk : k ≤ T) (hb : β ∈ Set.Icc (0:ℝ) 1) :
    Hard α (schedule ρ T k) k ∧
    Safe (fun _ => indicator ρ) α β (schedule ρ T k) (tilt β (mass ρ k / mass ρ T)) ∧
    ∀ s : Policy T, Legal (fun _ => indicator ρ) s (strike ρ T) ∧
      (Hard α s k → tilt β (mass ρ k / mass ρ T) ≤ risk α β s (strike ρ T)) := by
  refine ⟨schedule_hard ρ α hk,⟨viable (fun _ => indicator_blind ρ) _, fun u hu => ?_⟩, fun s => ⟨strike_legal ?_ s,
    strike_lower ρ hb.2 ht⟩⟩
  · exact (risk_le_tilt hb.1 _ _).trans (tilt_mono hb.2 ((le_div_iff₀ (mass_pos ρ ht)).mpr
      (schedule_safe (fun _ => indicator_envelope ρ) hk u hu)))
  · intro l p hp b hb'; exact ⟨1, Coin.yes.mem, by ring⟩

/-- Remove the mixtures between the diagonal and the selector. -/
def sparse (ρ : Coin) : Law := fun _ a b => a = b ∨ (a = ρ.val ∧ b = 0)

theorem sparse_menu (ρ : Coin) :
    Blind (sparse ρ) ∧ Selective (sparse ρ) ρ.val ∧ Envelope (sparse ρ) ρ := by
  refine ⟨fun _ _ _ _ => .inl rfl, fun _ _ => .inr ⟨rfl,rfl⟩, ?_⟩
  rintro _ _ a _ b hb (rfl | ⟨rfl,rfl⟩)
  · linarith [mul_nonneg ρ.lo (sub_nonneg.mpr hb.2)]
  · simp

/-- A single behavioral attack must be legal and force the threshold against
all feasible policies. Contrast `Works`, where the policy is chosen first. -/
def Forces (K : Rules) (α : Coin) (β : ℝ) (T k : ℕ) (δ : ℝ) : Prop :=
  ∃ u : Attack T, ∀ s : Policy T, Hard α s k → Legal K s u ∧ δ ≤ risk α β s u

private theorem sparse_upper (hb : β ∈ Set.Icc (0:ℝ) 1)
    (h : Forces (fun _ => sparse ρ) α β 2 1 δ) : δ ≤ tilt β (max (1/2) ρ.val) := by
  obtain ⟨u,hu⟩ := h
  cases u with
  | step a b u v w =>
    let x : Policy 1 := .step .no .done .done .done
    let y : Policy 1 := .step .yes .done .done .done
    have hard (p : Coin) : Hard α (.step p x y y) 1 := by simp [Hard,x,y]
    have bound (p : Coin) := (hu _ (hard p)).2.trans (risk_le_tilt hb.1 _ _)
    have first := bound .yes
    have last := bound .no
    have ha : risk α 0 x u = 0 := by
      cases u with
      | step _ _ _ u v => cases u; cases v; simp [x,risk,play,Coin.avg]
    simp only [risk_step, Coin.avg_yes, ha] at first
    simp only [risk_step, Coin.avg_no] at last
    have hfirst : δ ≤ tilt β a.val := by simpa [Coin.avg] using first
    have hlast : δ ≤ tilt β (1-b.val) := by
      have aux (v : Attack 1) := (risk_mem (α:=α) (β:=0) ⟨le_rfl,zero_le_one⟩ y v).2
      apply last.trans ∘ tilt_mono hb.2
      simpa [Coin.avg] using b.mono (le_refl (0:ℝ)) (α.mono (aux w) (aux v))
    rcases (hu _ (hard .yes)).1.1 with hab | ⟨ha',_⟩
    · rcases le_total a.val (1/2) with ha'|ha'
      · exact hfirst.trans (tilt_mono hb.2 (ha'.trans (le_max_left _ _)))
      exact hlast.trans (tilt_mono hb.2 (le_trans (by linarith : 1-b.val ≤ 1/2) (le_max_left _ _)))
    · exact hfirst.trans (tilt_mono hb.2 (ha'.le.trans (le_max_right _ _)))

/-- Sharp maximin. A blind fair stopping time guarantees half; a selector
followed by a certain strike guarantees `ρ`. -/
theorem sparse_maximin (hb : β ∈ Set.Icc (0:ℝ) 1) :
    Forces (fun _ => sparse ρ) α β 2 1 δ ↔ δ ≤ tilt β (max (1/2) ρ.val) := by
  refine ⟨sparse_upper hb, fun h => ?_⟩
  have legal (t : ℕ) (s : Policy t) : Legal (fun _ => sparse ρ) s (strike .no t) := by
    apply strike_legal
    intro l p hp b hb'; exact .inl (by simp)
  rcases le_total ρ.val (1/2) with hr|hr
  · rw [max_eq_left hr] at h
    refine ⟨strike .no 2, fun s hs => ⟨legal _ _,h.trans ?_⟩⟩
    simpa using strike_lower .no hb.2 (by decide : 0 < 2) hs
  rw [max_eq_right hr] at h
  let v := strike .no 1
  refine ⟨.step ρ .no v v v, fun s hs => ?_⟩
  cases s with
  | step p x y z =>
    refine ⟨⟨.inr ⟨rfl,rfl⟩, legal _ _, legal _ _, legal _ _⟩, h.trans ?_⟩
    rw [Hard] at hs
    rw [risk_step,Coin.avg_no]
    refine (p.avg_self _).ge.trans (p.avg_le (fun hp => ?_) (fun hp => ?_))
    · have hx : β ≤ risk α β x v := by
        simpa [v] using strike_lower .no hb.2 (by decide : 0 < 1) (hs.1 hp)
      exact (show tilt β ρ.val = ρ.avg 1 β by unfold tilt Coin.avg; ring).le.trans (ρ.mono le_rfl hx)
    · have one (s : Policy 1) (h' : Hard α s 1) : 1 ≤ risk α β s v := by
        simpa [v] using strike_lower .no hb.2 (by decide : 0 < 1) h'
      exact (tilt_mono hb.2 ρ.hi).trans ((tilt_one β).le.trans ((α.avg_self _).ge.trans
        (α.avg_le (fun ha => one _ (hs.2.2 hp ha)) (fun ha => one _ (hs.2.1 hp ha)))))

/-- At two rounds, one required real job and an interior tell, no universal
behavioral attacker attains the minimax value, even when `β = 0`. -/
theorem counterexample (α : Coin) (hr : 0 < ρ.val) (hr' : ρ.val < 1)
    (hb : 0 ≤ β) (hb' : β < 1) :
    (∀ δ, Works (fun _ => sparse ρ) α β 2 1 δ ↔ tilt β (1/(2-ρ.val)) ≤ δ) ∧
    ¬ Forces (fun _ => sparse ρ) α β 2 1 (tilt β (1/(2-ρ.val))) := by
  obtain ⟨hK, hw, he⟩ := sparse_menu ρ
  constructor
  · intro δ
    rw [Oversight.saddle (ρ:=ρ) (fun _ => hK) (fun _ => hw) (fun _ => he) (by decide) ⟨hb,hb'.le⟩]
    have hm : mass ρ 2 = 2-ρ.val := by norm_num [mass]; ring
    simp [hm, show mass ρ 1 = 1 by simp [mass]]
  · rw [sparse_maximin ⟨hb,hb'.le⟩,not_le]
    have gap : max (1/2) ρ.val < 1/(2-ρ.val) := by
      have pos : 0 < 2-ρ.val := by linarith
      rw [max_lt_iff, lt_div_iff₀ pos, lt_div_iff₀ pos]
      exact ⟨by linarith, by linarith [sq_pos_of_pos (sub_pos.mpr hr')]⟩
    exact add_lt_add_right (mul_lt_mul_of_pos_left gap (sub_pos.mpr hb')) _

end Oversight.Indicator
