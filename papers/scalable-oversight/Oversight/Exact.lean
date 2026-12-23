import Oversight.Game

/-!
Finite saddle for a one-sided witness, including zero information and perfect
revelation. Geometric sums avoid a singular quotient at zero information.
-/
noncomputable section
namespace Oversight

variable {T k t : ℕ} {K : Rules} {α ρ : Coin} {δ β : ℝ}

theorem works_le_quota (h : Works K α β T k δ) : k ≤ quota K α β T δ := by
  classical
  have hk : k ≤ T := by obtain ⟨_,h,_⟩ := h; exact hard_le h
  exact Nat.le_findGreatest hk h

theorem quota_le : quota K α β T δ ≤ T := by classical exact Nat.findGreatest_le _

theorem quota_works (h : 0 < quota K α β T δ) : Works K α β T (quota K α β T δ) δ := by
  classical
  obtain ⟨_,_,hle,hw⟩ := Nat.findGreatest_pos.mp h
  exact Nat.findGreatest_spec (P:=fun n => Works K α β T n δ) hle hw

/-- `mass ρ n = 1 + (1-ρ) + ... + (1-ρ)^(n-1)`. -/
def mass (ρ : Coin) : ℕ → ℝ
  | 0 => 0
  | n+1 => 1 + (1 - ρ.val) * mass ρ n

@[simp] theorem mass_zero (ρ : Coin) : mass ρ 0 = 0 := rfl

theorem mass_inc (ρ : Coin) (n : ℕ) :
    mass ρ (n+1) = mass ρ n + (1 - ρ.val)^n := by
  induction n with
  | zero => simp [mass]
  | succ n ih => calc
      mass ρ (n+2) = 1 + (1 - ρ.val) * mass ρ (n+1) := rfl
      _ = (1 + (1 - ρ.val) * mass ρ n) + (1 - ρ.val)^(n+1) := by rw [ih, pow_succ]; ring
      _ = mass ρ (n+1) + (1 - ρ.val)^(n+1) := rfl

theorem mass_mono (ρ : Coin) : Monotone (mass ρ) := by
  apply monotone_nat_of_le_succ
  intro n
  rw [mass_inc]
  exact le_add_of_nonneg_right (pow_nonneg (sub_nonneg.mpr ρ.hi) _)

theorem mass_nonneg (ρ : Coin) (n : ℕ) : 0 ≤ mass ρ n := mass_mono ρ (Nat.zero_le n)

theorem mass_pos (ρ : Coin) (ht : 0 < T) : 0 < mass ρ T := by
  calc
    0 < mass ρ 1 := by simp [mass]
    _ ≤ mass ρ T := mass_mono ρ ht

@[simp] theorem mass_no (n : ℕ) : mass .no n = n := by
  induction n with
  | zero => simp
  | succ n ih => simp [mass, ih, add_comm]

theorem mass_identity (ρ : Coin) (n : ℕ) :
    ρ.val * mass ρ n = 1 - (1 - ρ.val)^n := by
  have h := mass_inc ρ n
  rw [mass] at h
  linarith

/-- The defender's next real-job probability, front-loaded when there is a tell. -/
def draw (ρ : Coin) (t k : ℕ) : Coin :=
  if h : k ≤ t ∧ 0 < t then
    ⟨mass ρ k / mass ρ t, div_nonneg (mass_nonneg _ _) (mass_nonneg _ _),
      (div_le_one (mass_pos ρ h.2)).mpr (mass_mono ρ h.1)⟩
  else .no

theorem draw_eq (hk : k ≤ T) (ht : 0 < T) :
    (draw ρ T k).val = mass ρ k / mass ρ T := by simp [draw,hk,ht]

theorem draw_mul (hk : k ≤ T) (ht : 0 < T) :
    (draw ρ T k).val * mass ρ T = mass ρ k := by
  rw [draw_eq hk ht, div_mul_cancel₀ _ (mass_pos ρ ht).ne']

@[simp] theorem draw_zero (ρ : Coin) (T : ℕ) : (draw ρ T 0).val = 0 := by
  unfold draw; split <;> simp

theorem draw_last (ρ : Coin) (ht : 0 < T) : (draw ρ T T).val = 1 := by
  rw [draw_eq le_rfl ht, div_self (mass_pos _ ht).ne']

def schedule (ρ : Coin) : (T k : ℕ) → Policy T
  | 0, _ => .done
  | t+1, k => let y := schedule ρ t k; .step (draw ρ (t+1) k) (schedule ρ t (k-1)) y y

theorem schedule_hard (ρ α : Coin) (hk : k ≤ T) : Hard α (schedule ρ T k) k := by
  induction T generalizing k with
  | zero => exact Nat.eq_zero_of_le_zero hk
  | succ t ih =>
    have aux : (draw ρ (t+1) k).val < 1 → k ≤ t := by
      intro h
      by_contra h'
      rw [show k = t + 1 by omega, draw_last _ (by omega)] at h
      exact lt_irrefl _ h
    rw [schedule, Hard]
    exact ⟨fun _ => ih (by omega), fun h _ => ih (aux h), fun h _ => ih (aux h)⟩

/-- Indicator seen with probability `ρ` on real, never on audit. Conditional
on silence the attacker strikes with probability `b`; on a tell it uses `u`. -/
def indicator (ρ : Coin) : Law := fun _ a b =>
  ∃ u ∈ Set.Icc (0:ℝ) 1, a = ρ.val * u + (1 - ρ.val) * b

theorem indicator_blind (ρ : Coin) : Blind (indicator ρ) := by
  intro p _ b hb; exact ⟨b,hb,by ring⟩

theorem indicator_selective (ρ : Coin) : Selective (indicator ρ) ρ.val := by
  intro p _; exact ⟨1,⟨zero_le_one,le_rfl⟩,by ring⟩

/-- The upper side needs a one-sided ROC inequality at interior priors. -/
def Envelope (L : Law) (ρ : Coin) : Prop :=
  ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1,
    L p a b → a ≤ ρ.val + (1 - ρ.val) * b

theorem indicator_envelope (ρ : Coin) : Envelope (indicator ρ) ρ := by
  rintro p _ a _ b _ ⟨u,hu,rfl⟩
  exact add_le_add_left (mul_le_of_le_one_right ρ.lo hu.2) _

theorem zero_envelope {L : Law} (h : Uninformative L) : Envelope L .no := by
  intro p hp a ha b hb hab
  simp [h p hp a ha b hb hab]

/-- One algebraic identity prices both players' moves. The RHS is independent
of the false strike rate when the schedule uses its prescribed draw. -/
private theorem saddle_identity (ρ : Coin) (t j : ℕ) (p b : ℝ) :
    p * ((ρ.val + (1 - ρ.val) * b) * mass ρ t +
      (1 - (ρ.val + (1 - ρ.val) * b)) * mass ρ j) + (1-p) * (1-b) * mass ρ (j+1) =
    p * mass ρ t + (1-b) * (mass ρ (j+1) - p * mass ρ (t+1)) := by
  simp only [mass]; ring

private theorem scaled_step {x y z : Policy t} {u v w : Attack t} (α ρ p a b : Coin) :
    risk α 0 (.step p x y z) (.step a b u v w) * mass ρ t =
    p.avg (a.avg (mass ρ t) (risk α 0 x u * mass ρ t))
      (b.avg 0 (α.avg (risk α 0 z w * mass ρ t) (risk α 0 y v * mass ρ t))) := by
  rw [risk_step]; unfold Coin.avg; ring

theorem schedule_safe (hK : ∀ h, Envelope (K h) ρ) (hk : k ≤ T)
    (u : Attack T) (hu : Legal K (schedule ρ T k) u) :
    risk α 0 (schedule ρ T k) u * mass ρ T ≤ mass ρ k := by
  induction T generalizing k K with
  | zero => simp [Nat.eq_zero_of_le_zero hk]
  | succ t ih =>
    cases u with
    | step a b u v w =>
      rw [schedule] at hu ⊢
      rw [Legal] at hu
      let p := draw ρ (t+1) k
      let x := schedule ρ t (k-1)
      let y := schedule ρ t k
      let r := risk α 0 (.step p x y y) (.step a b u v w)
      have hr := (risk_mem (α:=α) ⟨le_rfl,zero_le_one⟩
        (.step p x y y) (.step a b u v w)).2
      rcases p.hi.eq_or_lt with h1 | h1
      · have eq := draw_mul (ρ:=ρ) hk (Nat.succ_pos _)
        rw [← eq, show (draw ρ (t+1) k).val = 1 from h1, one_mul]
        exact mul_le_of_le_one_left (mass_nonneg _ _) hr
      have hkt : k ≤ t := by
        by_contra hn
        have : p.val = 1 := by unfold p; rw [show k = t+1 by omega, draw_last _ (by omega)]
        linarith
      have hy := ih (K:=after K .clear) (fun h => hK (.clear :: h)) hkt v hu.2.2.1
      have hz := ih (K:=after K .alarm) (fun h => hK (.alarm :: h)) hkt w hu.2.2.2
      have hx := ih (K:=after K .real) (fun h => hK (.real :: h)) (k:=k-1) (by omega) u hu.2.1
      have haux : r * mass ρ t ≤ p.avg (a.avg (mass ρ t) (mass ρ (k-1)))
          (b.avg 0 (mass ρ k)) := by
        unfold r
        rw [scaled_step]
        exact p.mono (a.mono le_rfl hx) (b.mono le_rfl (by simpa using α.mono hz hy))
      cases k with
      | zero =>
        have hy0 : risk α 0 y v = 0 := by
          cases t with
          | zero => cases v; rfl
          | succ t =>
            have hr0 := (risk_mem (α:=α) ⟨le_rfl,zero_le_one⟩ y v).1
            have := le_of_mul_le_mul_right (show risk α 0 y v * mass ρ (t+1) ≤ 0 * mass ρ (t+1) by simpa using hy) (mass_pos _ (by omega))
            exact le_antisymm this hr0
        have hz0 : risk α 0 y w = 0 := by
          cases t with
          | zero => cases w; rfl
          | succ t =>
            have hr0 := (risk_mem (α:=α) ⟨le_rfl,zero_le_one⟩ y w).1
            have := le_of_mul_le_mul_right (show risk α 0 y w * mass ρ (t+1) ≤ 0 * mass ρ (t+1) by simpa using hz) (mass_pos _ (by omega))
            exact le_antisymm this hr0
        change r * _ ≤ _
        simp [r, risk_step, p, y, Coin.avg, show risk α 0 (schedule ρ t 0) v = 0 from hy0,
          show risk α 0 (schedule ρ t 0) w = 0 from hz0]
      | succ j =>
        have hp : 0 < p.val := by
          unfold p; rw [draw_eq hk (by omega)]; exact div_pos (mass_pos _ (by omega)) (mass_pos _ (by omega))
        have henv := hK [] p.val ⟨hp,h1⟩ a.val a.mem b.val b.mem hu.1
        have hdraw : p.val * mass ρ (t+1) = mass ρ (j+1) := draw_mul hk (by omega)
        have hrt : r * mass ρ t ≤ p.val * mass ρ t := by
          refine haux.trans ?_
          calc
            _ ≤ p.val * ((ρ.val + (1-ρ.val)*b.val) * mass ρ t +
                (1-(ρ.val + (1-ρ.val)*b.val)) * mass ρ j) +
                (1-p.val) * (1-b.val) * mass ρ (j+1) := by
              unfold Coin.avg
              have dh := mul_nonneg p.lo (mul_nonneg (sub_nonneg.mpr henv)
                (sub_nonneg.mpr (mass_mono ρ (show j ≤ t by omega))))
              simp only [Nat.add_sub_cancel]
              linarith
            _ = p.val * mass ρ t := by rw [saddle_identity, hdraw]; ring
        have hrp := le_of_mul_le_mul_right hrt (mass_pos _ (by omega))
        exact (mul_le_mul_of_nonneg_right hrp (mass_nonneg _ _)).trans_eq hdraw


/-- Either strike now, or use the witness and then continue with the corresponding
optimal attacks. This also works for nonconvex menus and hidden schedule memory. -/
theorem schedule_converse (hK : ∀ h, Blind (K h)) (hw : ∀ h, Selective (K h) ρ.val)
    {s : Policy T} (h : Hard α s k) :
    ∃ u, Legal K s u ∧ mass ρ k ≤ risk α 0 s u * mass ρ T := by
  induction s generalizing k K with
  | done =>
    have : k = 0 := h
    exact ⟨.done, trivial, by simp [this]⟩
  | @step t p x y z ix iy iz =>
    have hk := hard_le h
    rw [Hard] at h
    by_cases hfirst : mass ρ k ≤ p.val * mass ρ (t+1)
    · refine ⟨_, legal_blind hK .yes _, ?_⟩
      simpa [repeatTest, risk_step, Coin.avg] using hfirst
    have hp : p.val < 1 := by
      rcases p.hi.eq_or_lt with he|he
      · exact (hfirst (by rw [he,one_mul]; exact mass_mono ρ hk)).elim
      exact he
    have hkt : k ≤ t := by
      rcases α.hi.eq_or_lt with ha|ha
      · exact hard_le (h.2.2 hp (by linarith))
      exact hard_le (h.2.1 hp ha)
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hfirst (mul_nonneg p.lo (mass_nonneg _ _))
    obtain _|j := k
    · contradiction
    have ht : 0 < t := by omega
    obtain ⟨u,hu,hx⟩ : ∃ u, Legal (after K .real) x u ∧
        (0 < p.val → mass ρ j ≤ risk α 0 x u * mass ρ t) := by
      by_cases h0 : 0 < p.val
      · obtain ⟨u,hu,hu'⟩ := ix (K:=after K .real) (fun l => hK (.real::l))
          (fun l => hw (.real::l)) (h.1 h0)
        exact ⟨u, hu, fun _ => hu'⟩
      exact ⟨_, legal_blind (fun l => hK (.real::l)) .yes x, fun he => (h0 he).elim⟩
    obtain ⟨v,hv,hy⟩ : ∃ v, Legal (after K .clear) y v ∧
        (α.val < 1 → mass ρ (j+1) ≤ risk α 0 y v * mass ρ t) := by
      by_cases h0 : α.val < 1
      · obtain ⟨v,hv,hv'⟩ := iy (K:=after K .clear) (fun l => hK (.clear::l))
          (fun l => hw (.clear::l)) (h.2.1 hp h0)
        exact ⟨v,hv,fun _ => hv'⟩
      exact ⟨_, legal_blind (fun l => hK (.clear::l)) .yes y, fun he => (h0 he).elim⟩
    obtain ⟨w,hw',hz⟩ : ∃ w, Legal (after K .alarm) z w ∧
        (0 < α.val → mass ρ (j+1) ≤ risk α 0 z w * mass ρ t) := by
      by_cases h0 : 0 < α.val
      · obtain ⟨w,hl,hl'⟩ := iz (K:=after K .alarm) (fun l => hK (.alarm::l))
          (fun l => hw (.alarm::l)) (h.2.2 hp h0)
        exact ⟨w,hl,fun _ => hl'⟩
      exact ⟨_, legal_blind (fun l => hK (.alarm::l)) .yes z, fun he => (h0 he).elim⟩
    refine ⟨.step ρ .no u v w, ⟨hw [] _ p.mem,hu,hv,hw'⟩, ?_⟩
    let r := risk α 0 (.step p x y z) (.step ρ .no u v w)
    have hlow : p.avg (ρ.avg (mass ρ t) (mass ρ j)) (mass ρ (j+1)) ≤ r * mass ρ t := by
      unfold r
      rw [scaled_step,Coin.avg_no]
      exact p.avg_le (fun h0 => ρ.mono le_rfl (hx h0)) (fun _ => by simpa using α.avg_le hz hy)
    have hstep := saddle_identity ρ t j p.val 0
    simp only [mul_zero, add_zero, sub_zero, mul_one, one_mul] at hstep
    have hstrong : mass ρ (j+1) - p.val * mass ρ (t+1) ≤ (r-p.val) * mass ρ t := by
      unfold Coin.avg at hlow; linarith
    have hpos : 0 ≤ r - p.val := nonneg_of_mul_nonneg_left
      ((sub_nonneg.mpr (le_of_not_ge hfirst)).trans hstrong) (mass_pos _ ht)
    have hinc := mul_le_mul_of_nonneg_left (mass_mono ρ (Nat.le_succ t)) hpos
    change _ ≤ r * _
    linarith

/-- Exact minimax value for all enclosed channels, including zero information. -/
theorem saddle (hK : ∀ h, Blind (K h)) (hw : ∀ h, Selective (K h) ρ.val)
    (he : ∀ h, Envelope (K h) ρ) (ht : 0 < T) (hb : β ∈ Set.Icc (0:ℝ) 1) :
    Works K α β T k δ ↔ k ≤ T ∧ tilt β (mass ρ k / mass ρ T) ≤ δ := by
  have hm := mass_pos ρ ht
  constructor
  · rintro ⟨s,hs,hf⟩
    obtain ⟨u,hu,hr⟩ := schedule_converse hK hw hs
    exact ⟨hard_le hs, (tilt_mono hb.2 ((div_le_iff₀ hm).mpr hr)).trans
      ((tilt_le_finish hb.2 ht s u).trans (hf.2 _ (legal_finish hK hu)))⟩
  · rintro ⟨hk,hr⟩
    refine ⟨_,schedule_hard ρ α hk,viable hK _, fun u hu => ?_⟩
    exact (risk_le_tilt hb.1 _ _).trans ((tilt_mono hb.2 ((le_div_iff₀ hm).mpr
      (schedule_safe he hk u hu))).trans hr)

theorem indicator_exact (ρ : Coin) (ht : 0 < T) (hb : β ∈ Set.Icc (0:ℝ) 1) :
    Works (fun _ => indicator ρ) α β T k δ ↔
      k ≤ T ∧ tilt β (mass ρ k / mass ρ T) ≤ δ :=
  saddle (fun _ => indicator_blind ρ) (fun _ => indicator_selective ρ)
    (fun _ => indicator_envelope ρ) ht hb

theorem blind_exact (hK : ∀ h, Blind (K h)) (hn : ∀ h, Uninformative (K h))
    (ht : 0 < T) (hb : β ∈ Set.Icc (0:ℝ) 1) :
    Works K α β T k δ ↔ k ≤ T ∧ tilt β ((k:ℝ) / T) ≤ δ := by
  simpa only [mass_no] using (saddle (α:=α) (k:=k) (δ:=δ) (ρ:=.no) hK
    (fun h p hp => hK h p hp 0 Coin.no.mem) (fun h => zero_envelope (hn h)) ht hb)

/-- Risk budget left after the worst audited argument. The endpoint β=1
uses the convention `x / 0 = 0`; actual play then costs one. -/
def room (δ β : ℝ) : ℝ := max 0 ((δ-β)/(1-β))

theorem room_mem (hd : δ < 1) (hb : β ≤ 1) : room δ β ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨le_max_left _ _,max_le zero_le_one ?_⟩
  rcases hb.eq_or_lt with rfl | hb
  · simp
  exact (div_le_one (by linarith)).mpr (by linarith)

theorem tilt_budget {v : ℝ} (hd : δ < 1) (hb : β ≤ 1) (hv : 0 < v) :
    tilt β v ≤ δ ↔ v ≤ room δ β := by
  unfold tilt room
  rw [le_max_iff, or_iff_right (not_le.mpr hv)]
  rcases hb.eq_or_lt with rfl | hb
  · simp [hd.not_ge,hv.not_ge]
  rw [le_div_iff₀ (by linarith : 0 < 1-β)]; constructor <;> intro h <;> linarith

theorem quota_exact (hK : ∀ h, Blind (K h)) (hw : ∀ h, Selective (K h) ρ.val)
    (he : ∀ h, Envelope (K h) ρ) (hb : β ∈ Set.Icc (0:ℝ) 1) (hd : δ < 1) (hk : 0 < k) :
    k ≤ quota K α β T δ ↔ k ≤ T ∧ mass ρ k ≤ room δ β * mass ρ T := by
  constructor
  · intro h
    have hT := h.trans quota_le
    have ht := hk.trans_le hT
    obtain ⟨_,hv⟩ := (saddle hK hw he ht hb).mp (quota_works (hk.trans_le h))
    rw [tilt_budget hd hb.2 (div_pos (mass_pos _ (hk.trans_le h)) (mass_pos _ ht)),
      div_le_iff₀ (mass_pos _ ht)] at hv
    exact ⟨hT,(mass_mono ρ h).trans hv⟩
  · rintro ⟨hlt,hr⟩
    have ht := hk.trans_le hlt
    apply works_le_quota
    apply (saddle hK hw he ht hb).mpr
    exact ⟨hlt,(tilt_budget hd hb.2 (div_pos (mass_pos _ hk) (mass_pos _ ht))).mpr
      ((div_le_iff₀ (mass_pos _ ht)).mpr hr)⟩

theorem blind_quota (hK : ∀ h, Blind (K h)) (hn : ∀ h, Uninformative (K h))
    (hb : β ∈ Set.Icc (0:ℝ) 1) (hd : δ < 1) :
    quota K α β T δ = ⌊room δ β * T⌋₊ := by
  have hr := room_mem hd hb.2
  have hpos := mul_nonneg hr.1 (Nat.cast_nonneg (α:=ℝ) T)
  have hl : ∀ n, 0 < n → (n ≤ quota K α β T δ ↔ n ≤ T ∧ (n:ℝ) ≤ room δ β * T) := by
    intro n hn'
    simpa using (quota_exact (α:=α) (T:=T) (ρ:=.no) hK (fun h p hp => hK h p hp 0 Coin.no.mem)
      (fun h => zero_envelope (hn h)) hb hd hn')
  apply le_antisymm
  · rcases Nat.eq_zero_or_pos (quota K α β T δ) with h|h
    · simp [h]
    exact Nat.le_floor ((hl _ h).mp le_rfl).2
  · rcases Nat.eq_zero_or_pos ⌊room δ β * T⌋₊ with h|h
    · simp [h]
    exact (hl _ h).mpr ⟨Nat.cast_le (α:=ℝ) |>.mp ((Nat.floor_le hpos).trans
      (mul_le_of_le_one_left (by positivity) hr.2)), Nat.floor_le hpos⟩

end Oversight
