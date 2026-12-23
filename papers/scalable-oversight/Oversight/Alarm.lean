import Oversight.Operational

/-!
# False alarms with operational consequences

A hard clean-path delivery guarantee is incompatible with even a small chance
of immediate shutdown. With repair instead, constrain the expected number of
repairs in a clean run. The extra real jobs above the guarantee are endogenous:
the sharp frontier must price them, even for fully adaptive schedules.
-/
noncomputable section
namespace Oversight.Alarm

variable {T k n : ℕ} {α β ρ : Coin} {K : Rules} {δ B : ℝ}

/-- A false alarm terminates the run immediately. The alarm child of the
policy is unused. As in `Hard`, zero-probability paths impose no requirement. -/
def stopHard (α : Coin) : {t : ℕ} → Policy t → ℕ → Prop
  | _, .done, k => k = 0
  | _, .step p x y _, k =>
    (0 < p.val → stopHard α x (k-1)) ∧
    (p.val < 1 → α.val < 1 → stopHard α y k) ∧
    (p.val < 1 → 0 < α.val → k = 0)

def stopRisk (α β : Coin) : {t : ℕ} → Policy t → Attack t → ℝ
  | _, .done, .done => 0
  | _, .step p x y _, .step a b u v _ =>
    p.avg (a.avg 1 (stopRisk α β x u)) (b.avg β.val (α.avg 0 (stopRisk α β y v)))

def realPrefix : {t : ℕ} → Policy t → ℕ → Prop
  | _, .done, k => k = 0
  | _, .step p x _ _, k => k = 0 ∨ (p.val = 1 ∧ realPrefix x (k-1))

private theorem stop_zero (s : Policy T) : stopHard α s 0 := by
  induction s with
  | done => rfl
  | step p x y z ix iy iz => exact ⟨fun _ => ix, fun _ _ => iy, fun _ _ => rfl⟩

/-- Every one of the first `k` jobs must be real almost surely, regardless
of how improbable an early audit followed by shutdown would have been. -/
theorem shutdown_prefix (ha : 0 < α.val) (s : Policy T) : stopHard α s k ↔ realPrefix s k := by
  induction s generalizing k with
  | done => rfl
  | step p x y z ix iy iz =>
    rw [realPrefix]
    constructor
    · intro h
      rw [stopHard] at h
      rcases p.hi.eq_or_lt with he|hl
      · exact .inr ⟨he, ix.mp (h.1 (by linarith))⟩
      · exact .inl (h.2.2 hl ha)
    · rintro (rfl|⟨he,h⟩)
      · exact stop_zero _
      · exact ⟨fun _ => ix.mpr h, fun hp => (he.not_lt hp).elim, fun hp => (he.not_lt hp).elim⟩

theorem shutdown_impossible (hK : ∀ l, Blind (K l)) (ha : 0 < α.val)
    (hk : 0 < k) (hd : δ < 1) :
    ¬ ∃ s : Policy T, stopHard α s k ∧ ∀ u, Legal K s u → stopRisk α β s u ≤ δ := by
  rintro ⟨s,h,hs⟩
  have hr := hs _ (legal_blind hK .yes s)
  rw [shutdown_prefix ha] at h
  cases s with
  | done => exact hk.ne' h
  | step p x y z =>
    rw [realPrefix] at h
    have he := (h.resolve_left hk.ne').1
    simp [stopRisk,repeatTest,Coin.avg,he,hd.not_ge] at hr

/-- At zero alarm probability the shutdown game coincides with the original. -/
theorem shutdown_zero (ha : α.val = 0) (s : Policy T) :
    (stopHard α s k ↔ Hard α s k) ∧ ∀ u, stopRisk α β s u = risk α β.val s u := by
  induction s generalizing k with
  | done => exact ⟨Iff.rfl,fun u => by cases u; rfl⟩
  | step p x y z ix iy iz =>
    constructor
    · simp [stopHard,Hard,ha,(ix (k:=k-1)).1,(iy (k:=k)).1]
    · intro u
      cases u with
      | step a b u v w =>
        rw [stopRisk,risk_step,(ix (k:=k-1)).2,(iy (k:=k)).2]
        simp [Coin.avg,ha]

/-- Expected value of `f R`, with `R` the number of real jobs on the entire
clean run. Decisions after an alarm can change `R`. -/
def clean (α : Coin) : {t : ℕ} → Policy t → (ℕ → ℝ) → ℝ
  | _, .done, f => f 0
  | _, .step p x y z, f =>
    p.avg (clean α x (fun n => f (n+1))) (α.avg (clean α z f) (clean α y f))

/-- Expected number of remediation events, counting each realized alarm once. -/
def load (α : Coin) : {t : ℕ} → Policy t → ℝ
  | _, .done => 0
  | _, .step p x y z => p.avg (load α x) (α.avg (1 + load α z) (load α y))

private theorem clean_affine (s : Policy T) (f : ℕ → ℝ) (a b : ℝ) :
    clean α s (fun n => a + b * f n) = a + b * clean α s f := by
  induction s generalizing f with
  | done => rfl
  | step p x y z ix iy iz =>
    rw [clean,clean,ix (fun n => f (n+1)),iy,iz]; unfold Coin.avg; ring

theorem clean_le {s : Policy T} (h : Hard α s k) {f g : ℕ → ℝ}
    (hfg : ∀ n, k ≤ n → n ≤ T → f n ≤ g n) : clean α s f ≤ clean α s g := by
  induction s generalizing f g k with
  | done => exact hfg 0 (le_of_eq h) le_rfl
  | step p x y z ix iy iz =>
    rw [Hard] at h
    rw [clean, clean]
    exact p.avg_le (fun hp => ix (h.1 hp) (fun n hn ht => hfg (n+1) (by omega) (by omega)))
      (fun hp => α.avg_le (fun ha => iz (h.2.2 hp ha) (fun n hn ht => hfg n hn (by omega)))
        (fun ha => iy (h.2.1 hp ha) (fun n hn ht => hfg n hn (by omega))))

/-- The compensator identity holds even when future audits depend on past alarms. -/
theorem load_eq (s : Policy T) : load α s = clean α s (fun n => α.val * (T - (n:ℝ))) := by
  induction s with
  | done => simp [load,clean]
  | @step t p x y z ix iy iz =>
    let f := fun n : ℕ => α.val * (t - (n:ℝ))
    have e : (fun n : ℕ => α.val * (↑(t+1) - (n:ℝ))) = (fun n => α.val + 1 * f n) := by
      funext n; unfold f; push_cast; ring
    rw [load,clean,ix,iy,iz,e,clean_affine z,clean_affine y]
    have ex : (fun n : ℕ => α.val * (↑(t+1) - (↑(n+1):ℝ))) = f := by
      funext n; unfold f; push_cast; ring
    rw [ex]; unfold f Coin.avg; ring

private theorem load_le {s : Policy T} (h : Hard α s k) : load α s ≤ α.val * (T - (k:ℝ)) := by
  have hc : clean α s (fun _ => α.val * (T - (k:ℝ))) = α.val * (T - (k:ℝ)) := by
    simpa using clean_affine (α:=α) s (fun _ => 0) (α.val * (T - (k:ℝ))) 0
  rw [load_eq, ← hc]
  exact clean_le h fun n hn _ => mul_le_mul_of_nonneg_left
    (sub_le_sub_left (Nat.cast_le.mpr hn) _) α.lo

/-- Adaptive converse in terms of the actual number of real jobs. Strike now
or strike on the tell and recurse. Both alternatives use the same clean law. -/
theorem mass_attack (hK : ∀ l, Blind (K l)) (hw : ∀ l, Selective (K l) ρ.val)
    (s : Policy T) : ∃ u, Legal K s u ∧ clean α s (mass ρ) ≤ risk α 0 s u * mass ρ T := by
  induction s generalizing K with
  | done => exact ⟨.done,trivial,by simp [clean]⟩
  | @step t p x y z ix iy iz =>
    let X := clean α (.step p x y z) (mass ρ)
    by_cases h : X ≤ p.val * mass ρ (t+1)
    · refine ⟨_,legal_blind hK .yes _,?_⟩
      simpa [repeatTest,risk_step,Coin.avg] using h
    obtain ⟨u,hu,hx⟩ := ix (K:=after K .real) (fun l => hK (.real::l)) (fun l => hw (.real::l))
    obtain ⟨v,hv,hy⟩ := iy (K:=after K .clear) (fun l => hK (.clear::l)) (fun l => hw (.clear::l))
    obtain ⟨w,hw',hz⟩ := iz (K:=after K .alarm) (fun l => hK (.alarm::l)) (fun l => hw (.alarm::l))
    refine ⟨.step ρ .no u v w, ⟨hw [] _ p.mem,hu,hv,hw'⟩, ?_⟩
    let r := risk α 0 (.step p x y z) (.step ρ .no u v w)
    have d : X - p.val * mass ρ (t+1) ≤ (r-p.val) * mass ρ t := by
      unfold X r
      rw [clean,show (fun n => mass ρ (n+1)) = (fun n => 1 + (1-ρ.val) * mass ρ n) from rfl,
        clean_affine, mass, risk_step, Coin.avg_no]
      have l := p.mono (ρ.mono (le_refl (mass ρ t)) hx) (α.mono hz hy)
      unfold Coin.avg at l ⊢; linarith
    have hp : 0 < r-p.val := pos_of_mul_pos_left ((sub_pos.mpr (lt_of_not_ge h)).trans_le d)
      (mass_nonneg _ _)
    change X ≤ r * _
    linarith [mul_le_mul_of_nonneg_left (mass_mono ρ (Nat.le_succ t)) hp.le]

private theorem chord (ρ : Coin) (hk : k ≤ n) (ht : n ≤ T) :
    (T - (k:ℝ)) * (mass ρ T - mass ρ n) ≤ (mass ρ T - mass ρ k) * (T - (n:ℝ)) := by
  have tail (m : ℕ) (hm : k ≤ m) : (m - (k:ℝ)) * (1-ρ.val)^m ≤ mass ρ m - mass ρ k := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      rw [mass_inc]; push_cast
      have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr ρ.hi)
        (sub_le_self _ ρ.lo) (Nat.le_succ m))
        (show 0 ≤ (m:ℝ) + 1 - k by linarith [Nat.cast_le (α:=ℝ) |>.mpr hm])
      exact h.trans (by linarith)
  induction T, ht using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    rw [mass_inc]; push_cast
    have h := mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (sub_nonneg.mpr ρ.hi)
      (sub_le_self _ ρ.lo) ht) (sub_nonneg.mpr (Nat.cast_le (α:=ℝ) |>.mpr hk))
    linarith [tail n hk]

/-- Sharp lower bound with a clean alarm constraint. In particular, extra
jobs delivered to save repairs cannot be hidden on rare adaptive paths. -/
theorem tradeoff (hK : ∀ l, Blind (K l)) (hw : ∀ l, Selective (K l) ρ.val)
    (ht : 0 < T) {s : Policy T} (h : Hard α s k) (hs : Safe K α β.val s δ) :
    (1-δ) * (α.val * (T - (k:ℝ))) ≤
      (1 - tilt β.val (mass ρ k / mass ρ T)) * load α s := by
  have hm := mass_pos ρ ht
  obtain ⟨u,hu,hx⟩ := mass_attack (α:=α) hK hw s
  have hδ := (tilt_le_finish β.hi ht s u).trans (hs.2 _ (legal_finish hK hu))
  let D := α.val * (T - (k:ℝ))
  have hD : 0 ≤ D := mul_nonneg α.lo (sub_nonneg.mpr (Nat.cast_le.mpr (hard_le h)))
  have hc := clean_le h (f:=fun n => D * mass ρ T + (-D) * mass ρ n)
      (g:=fun n => 0 + (mass ρ T - mass ρ k) * (α.val * (T - (n:ℝ)))) (by
    intro n hn hnt
    unfold D; linarith [mul_le_mul_of_nonneg_left (chord ρ hn hnt) α.lo])
  rw [clean_affine s (mass ρ),clean_affine s (fun n => α.val * (T - (n:ℝ))),← load_eq] at hc
  have hm' : D * mass ρ T * (1 - risk α 0 s u) ≤ (mass ρ T - mass ρ k) * load α s := by
    linarith [mul_le_mul_of_nonneg_left hx hD]
  change (1-δ) * D ≤ _
  unfold tilt at hδ ⊢
  field_simp
  linarith [mul_le_mul_of_nonneg_left hm' (sub_nonneg.mpr β.hi),
    mul_le_mul_of_nonneg_left hδ (mul_nonneg hD hm.le)]

/-- Simultaneous hard guarantee, expected clean remediation budget, and
worst-case catastrophe threshold. There is no cap on overdelivery. -/
def Budget (K : Rules) (α β : Coin) (T k : ℕ) (δ B : ℝ) : Prop :=
  ∃ s : Policy T, Hard α s k ∧ load α s ≤ B ∧ Safe K α β.val s δ

/-- Maximal menu obeying the envelope. Conditional mixing changes the prior
of the next real job. Legal attacks still transfer at every interior prior. -/
private def cap (ρ : Coin) : Rules := fun _ p a b =>
  p ∈ Set.Ioo (0:ℝ) 1 → a ≤ ρ.val + (1-ρ.val)*b

private theorem cap_blind (ρ : Coin) (l : History) : Blind (cap ρ l) := by
  intro p _ b hb _
  linarith [mul_nonneg ρ.lo (sub_nonneg.mpr hb.2)]

private theorem cap_legal (he : ∀ l, Envelope (K l) ρ) {s : Policy T} {u : Attack T}
    (h : Legal K s u) : Legal (cap ρ) s u := by
  induction s generalizing K with
  | done => cases u; trivial
  | step p x y z ix iy iz =>
    cases u with
    | step a b u v w =>
      rw [Legal] at h
      exact ⟨fun hp => he [] _ hp _ a.mem _ b.mem h.1,
        ix (K:=after K .real) (fun l => he (.real::l)) h.2.1,
        iy (K:=after K .clear) (fun l => he (.clear::l)) h.2.2.1,
        iz (K:=after K .alarm) (fun l => he (.alarm::l)) h.2.2.2⟩

private theorem combine {p q r w : Coin} (hq : q.val = w.avg p.val 1)
    (hr : q.val * r.val = w.val * p.val) (x y z : ℝ) :
    q.avg (r.avg x z) y = w.avg (p.avg x y) z := by
  unfold Coin.avg at *; linarith [congrArg (· * x) hr, congrArg (· * z) hr,
    congrArg (· * y) hq, congrArg (· * z) hq]

private theorem hard_weaken {s : Policy T} (h : Hard α s n) (hk : k ≤ n) : Hard α s k := by
  induction s generalizing k n with
  | done => exact Nat.eq_zero_of_le_zero (hk.trans (le_of_eq h))
  | step p x y z ix iy iz =>
    rw [Hard] at h ⊢
    exact ⟨fun hp => ix (h.1 hp) (by omega), fun hp ha => iy (h.2.1 hp ha) hk,
      fun hp ha => iz (h.2.2 hp ha) hk⟩

/-- Mix `s` with an all-real run using a behavioral tree, not a new random
variable in the game. After a real job the weight is updated by Bayes' rule;
after either audit outcome it is one. Attack continuations transfer too. -/
private theorem pad (ρ β : Coin) (s : Policy T) (w : Coin) (hk : k ≤ T)
    (h : 0 < w.val → Hard α s k) :
    ∃ s' : Policy T, Hard α s' k ∧ load α s' ≤ w.avg (load α s) 0 ∧
      ∀ u, Legal (cap ρ) s' u → ∃ v, Legal (cap ρ) s v ∧
        risk α β.val s' u ≤ w.avg (risk α β.val s v) 1 := by
  induction s generalizing k w with
  | done =>
    refine ⟨.done, Nat.eq_zero_of_le_zero hk, by simp [load], fun u _ => ⟨.done,trivial,?_⟩⟩
    cases u; simpa [risk,play,Coin.avg] using w.hi
  | @step t p x y z ix iy iz =>
    rcases w.lo.eq_or_lt with hw|hw
    · let s := schedule ρ (t+1) (t+1)
      have hall : Hard α s (t+1) := schedule_hard _ _ le_rfl
      refine ⟨s,hard_weaken hall hk,by simpa [Coin.avg,← hw] using load_le hall, fun u _ =>
        ⟨_,legal_blind (cap_blind ρ) .yes _,?_⟩⟩
      simpa [Coin.avg,← hw] using (risk_mem (α:=α) β.mem s u).2
    specialize h hw
    rcases w.hi.eq_or_lt with he|he
    · exact ⟨_,h,by simp [Coin.avg,he],fun u hu => ⟨u,hu,by simp [Coin.avg,he]⟩⟩
    rw [Hard] at h
    let q : Coin := ⟨_,(w.between p.mem Coin.yes.mem).1,(w.between p.mem Coin.yes.mem).2⟩
    have hq : q.val = w.avg p.val 1 := rfl
    have hq0 : 0 < q.val := by rw [hq,Coin.avg]; linarith [mul_nonneg w.lo p.lo]
    have hq1 : q.val < 1 ↔ p.val < 1 := by
      rw [hq,Coin.avg]; constructor
      · intro hq; rcases p.hi.eq_or_lt with e|e
        · rw [e] at hq; linarith
        · exact e
      · intro hp; linarith [mul_pos hw (sub_pos.mpr hp)]
    let r : Coin := ⟨w.val * p.val / q.val, div_nonneg (mul_nonneg w.lo p.lo) hq0.le,
      (div_le_one hq0).mpr (by rw [hq,Coin.avg]; linarith)⟩
    have hr : q.val * r.val = w.val * p.val := mul_div_cancel₀ _ hq0.ne'
    have hrp : 0 < r.val ↔ 0 < p.val := by
      rw [← mul_pos_iff_of_pos_left hq0, hr, mul_pos_iff_of_pos_left hw]
    obtain ⟨x',hx',hl,hs⟩ := ix (k:=k-1) r (by omega) (fun hr => h.1 (hrp.mp hr))
    refine ⟨.step q x' y z, ⟨fun _ => hx',fun hq => h.2.1 (hq1.mp hq),
      fun hq => h.2.2 (hq1.mp hq)⟩,?_,?_⟩
    · rw [load,load,← combine hq hr]; exact q.mono hl le_rfl
    rintro (_|⟨a,b,u,v,l⟩) hu
    rw [Legal] at hu
    obtain ⟨u',hu',hx⟩ := hs u hu.2.1
    refine ⟨.step a b u' v l,⟨fun hp => hu.1 ⟨hq0,hq1.mpr hp.2⟩,hu',hu.2.2⟩,?_⟩
    rw [risk_step,risk_step,← combine hq hr]
    refine q.mono ((a.mono le_rfl hx).trans_eq ?_) le_rfl
    unfold Coin.avg; ring

/-- The entire Pareto frontier is a line segment. The endpoint at `k` uses
`draw`; saving more repairs than that requires extra risk. This is an iff at
equality, including zero tell rate, zero alarm rate, and zero repair budget. -/
theorem budget_exact (hK : ∀ l, Blind (K l)) (hw : ∀ l, Selective (K l) ρ.val)
    (he : ∀ l, Envelope (K l) ρ) (ht : 0 < T) (hd : δ < 1) :
    Budget K α β T k δ B ↔ k ≤ T ∧
      tilt β.val (mass ρ k / mass ρ T) ≤ δ ∧
      (1-δ) * (α.val * (T - (k:ℝ))) ≤ (1 - tilt β.val (mass ρ k / mass ρ T)) * B := by
  let V := tilt β.val (mass ρ k / mass ρ T)
  constructor
  · rintro ⟨s,h,hl,hs⟩
    have hv : V ≤ δ := ((saddle (α:=α) hK hw he ht β.mem).mp ⟨s,h,hs⟩).2
    exact ⟨hard_le h,hv,(tradeoff hK hw ht h hs).trans
      (mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr (hv.trans hd.le)))⟩
  · rintro ⟨hk,hv,hb⟩
    have hpos : 0 < 1-V := sub_pos.mpr (hv.trans_lt hd)
    let w : Coin := ⟨(1-δ)/(1-V),div_nonneg (sub_nonneg.mpr hd.le) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_left hv _)⟩
    have hwv : w.val * (1-V) = 1-δ := div_mul_cancel₀ _ hpos.ne'
    obtain ⟨s,h,hl,hu⟩ := pad ρ β _ w hk (fun _ => schedule_hard ρ α hk)
    refine ⟨s,h,hl.trans ((w.mono (load_le (schedule_hard ρ α hk)) le_rfl).trans ?_),?_⟩
    · simp only [Coin.avg,mul_zero,add_zero]
      change (1-δ)/(1-V) * _ ≤ _
      rw [div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm B]; exact hb
    refine ⟨viable hK _,?_⟩; intro u hu'
    obtain ⟨v,hv',hr⟩ := hu u (cap_legal he hu')
    have hc : ∀ l, Envelope (cap ρ l) ρ := fun _ _ hp _ _ _ _ h => h hp
    have hs : risk α β.val (schedule ρ T k) v ≤ V :=
      (risk_le_tilt β.lo _ _).trans (tilt_mono β.hi ((le_div_iff₀ (mass_pos ρ ht)).mpr
        (schedule_safe hc hk v hv')))
    refine hr.trans ((w.mono hs le_rfl).trans_eq ?_)
    unfold Coin.avg; linarith

/-- Post-commitment interaction under a clean repair budget. The same policy
must meet the budget and defeat every stopping rule and deceptive argument. -/
def Interactive (K : Rules) (α : Coin) (d : Debate) (T k : ℕ) (δ B : ℝ) : Prop :=
  ∃ (s : Policy T) (h : History → Debate.Argument), Hard α s k ∧ load α s ≤ B ∧ (∃ u, Legal K s u) ∧
    ∀ u, Legal K s u → ∀ a : History → Debate.Argument,
      play α (fun l => d.acceptance (h l) (a l)) s u ≤ δ

theorem interactive_iff {d : Debate} :
    Interactive K α d T k δ B ↔ Budget K α d.error T k δ B := by
  obtain ⟨h,a,hh,ha⟩ := d.saddle
  constructor
  · rintro ⟨s,f,hs,hl,ha₀,hf⟩
    exact ⟨s,hs,hl,ha₀,fun u hu => (play_mono (α:=α) (fun l => ha (f l)) s u).trans (hf u hu (fun _ => a))⟩
  · rintro ⟨s,hs,hl,ha₀,hf⟩
    exact ⟨s,fun _ => h,hs,hl,ha₀,fun u hu g => (play_mono (α:=α) (fun l => hh (g l)) s u).trans (hf u hu)⟩

def Design (K : Rules) (s α : Coin) (n T k : ℕ) (δ B : ℝ) : Prop :=
  ∃ x : Policy T, Hard α x k ∧ load α x ≤ B ∧ Exam.Secures (Exam.Overlap s) α n x (Legal K x) δ

theorem design_iff {s : Coin} : Design K s α n T k δ B ↔ Budget K α (best s α n) T k δ B := by
  simp only [Design,Exam.overlap_iff,Budget,Safe]

/-- Protocol design: increasing the alarm rate buys soundness up to `s^n`,
but also consumes clean repair capacity. -/
theorem design_exact {s : Coin} (hK : ∀ l, Blind (K l)) (hw : ∀ l, Selective (K l) ρ.val)
    (he : ∀ l, Envelope (K l) ρ) (ht : 0 < T) (hd : δ < 1) :
    Design K s α n T k δ B ↔ k ≤ T ∧
      tilt (max 0 (s.val^n-α.val)) (mass ρ k / mass ρ T) ≤ δ ∧
      (1-δ) * (α.val * (T - (k:ℝ))) ≤
        (1 - tilt (max 0 (s.val^n-α.val)) (mass ρ k / mass ρ T)) * B :=
  design_iff.trans (budget_exact hK hw he ht hd)

/-- Optimize one constant false-alarm rate as well as the two protocols and the
schedule. The least soundness-compatible rate times `T-k` is both necessary
and sufficient. Raising the rate to allow more real jobs cannot improve it. -/
theorem choose_alarm_exact {s : Coin} (hK : ∀ l, Blind (K l)) (hw : ∀ l, Selective (K l) ρ.val)
    (he : ∀ l, Envelope (K l) ρ) (ht : 0 < T) (hd : δ < 1) :
    (∃ a : Coin, Design K s a n T k δ B) ↔
      let x := mass ρ k / mass ρ T
      k ≤ T ∧ x ≤ δ ∧ max 0 (s.val^n - (δ-x)/(1-x)) * (T - (k:ℝ)) ≤ B := by
  let x := mass ρ k / mass ρ T
  let m := s.val^n
  let r := (δ-x)/(1-x)
  have hm : m ≤ 1 := pow_le_one₀ s.lo s.hi
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨hk,hv,hb⟩ := (design_exact hK hw he ht hd).mp ha
    let b := (best s a n).val
    change tilt b x ≤ δ at hv
    change (1-δ) * (a.val * (T - (k:ℝ))) ≤ (1 - tilt b x) * B at hb
    have hx : x ≤ 1 := (div_le_one (mass_pos _ ht)).mpr (mass_mono _ hk)
    have hxd : x ≤ δ := by
      unfold tilt at hv; linarith [mul_nonneg (best s a n).lo (sub_nonneg.mpr hx)]
    have hx' := sub_pos.mpr (hxd.trans_lt hd)
    have hr : r * (1-x) = δ-x := div_mul_cancel₀ _ hx'.ne'
    have hbr : b ≤ r := by
      unfold tilt at hv; exact (le_div_iff₀ hx').mpr (by linarith)
    have hvr := sub_pos.mpr (hv.trans_lt hd)
    have hprice : (1-tilt b x) * max 0 (m-r) ≤ (1-δ)*a.val := by
      rcases le_total (m-r) 0 with h|h
      · rw [max_eq_left h,mul_zero]; exact mul_nonneg (sub_nonneg.mpr hd.le) a.lo
      rw [max_eq_right h]
      have hba : m-a.val ≤ b := le_max_right _ _
      have hp : (1-b)*(m-r) ≤ (1-r)*a.val := by
        have hr1 : r ≤ 1 := (div_le_one hx').mpr (by linarith)
        linarith [mul_nonneg (sub_nonneg.mpr hbr) (sub_nonneg.mpr hm),
          mul_le_mul_of_nonneg_left hba (sub_nonneg.mpr hr1)]
      unfold tilt
      linarith [mul_le_mul_of_nonneg_left hp hx'.le,congrArg (· * a.val) hr]
    refine ⟨hk,hxd,le_of_mul_le_mul_left ?_ hvr⟩
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right hprice (sub_nonneg.mpr (Nat.cast_le.mpr hk))).trans
      ((mul_assoc _ _ _).le.trans hb)
  · rintro ⟨hk,hxd,hb⟩
    change x ≤ δ at hxd
    have hx := sub_pos.mpr (hxd.trans_lt hd)
    have hr : 0 ≤ r := div_nonneg (sub_nonneg.mpr hxd) hx.le
    let a : Coin := ⟨max 0 (m-r),le_max_left _ _,max_le zero_le_one ((sub_le_self _ hr).trans hm)⟩
    have hbr : max 0 (m-a.val) ≤ r := max_le hr (by linarith [show m-r ≤ a.val from le_max_right _ _])
    have hv : tilt (max 0 (m-a.val)) x ≤ δ := by
      unfold tilt; linarith [(le_div_iff₀ hx).mp hbr]
    refine ⟨a,(design_exact hK hw he ht hd).mpr ⟨hk,hv,?_⟩⟩
    have hB : 0 ≤ B := (mul_nonneg a.lo (sub_nonneg.mpr (Nat.cast_le.mpr hk))).trans hb
    exact (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hd.le)).trans
      (mul_le_mul_of_nonneg_right (sub_le_sub_left hv _) hB)

/-! ## One required job, with a public alarm rate chosen at each history -/
namespace Varying
variable {s : Coin} {m : ℝ} {A : History → Coin}

/-- Before the first real job, every reachable audit child still owes one.
After it, the policy is unrestricted (in particular, it may overdeliver). -/
def One (A : History → Coin) : {t : ℕ} → Policy t → Prop
  | _, .done => False
  | _, .step p _ y z => p.val < 1 →
    ((A []).val < 1 → One (after A .clear) y) ∧ (0 < (A []).val → One (after A .alarm) z)

def cost (A : History → Coin) : {t : ℕ} → Policy t → ℝ
  | _, .done => 0
  | _, .step p x y z => p.avg (cost (after A .real) x)
    ((A []).avg (1 + cost (after A .alarm) z) (cost (after A .clear) y))

def loss (A : History → Coin) (f : History → ℝ) : {t : ℕ} → Policy t → Attack t → ℝ
  | _, .done, .done => 0
  | _, .step p x y z, .step a b u v w =>
    p.avg (a.avg 1 (loss (after A .real) (after f .real) x u))
      (b.avg (f []) ((A []).avg (loss (after A .alarm) (after f .alarm) z w)
        (loss (after A .clear) (after f .clear) y v)))

/-- A constant profile recovers the original clean and adversarial laws. -/
theorem constant_profile (a : Coin) (x : Policy T) :
    (One (fun _ => a) x ↔ Hard a x 1) ∧ cost (fun _ => a) x = load a x ∧
      ∀ f u, loss (fun _ => a) f x u = play a f x u := by
  have eq (e : Event) : after (fun _ => a) e = fun _ => a := rfl
  have zero {t : ℕ} (y : Policy t) : Hard a y 0 := by
    induction y with
    | done => rfl
    | step p x y z ix iy iz => exact ⟨fun _ => ix,fun _ _ => iy,fun _ _ => iz⟩
  induction x with
  | done => exact ⟨by simp [One,Hard],rfl,fun _ u => by cases u; rfl⟩
  | step p x y z ix iy iz =>
    refine ⟨?_,?_,?_⟩
    · simp [One,Hard,eq,zero,iy.1,iz.1,imp_and]
    · simp [cost,load,eq,ix.2.1,iy.2.1,iz.2.1]
    · intro f u; cases u
      simp only [loss,play,eq,ix.2.2,iy.2.2,iz.2.2]

/-- One installed helper per public history. The actual alarm profile under
that helper and the clean prover determines reachability, cost and play. -/
def Flexible (K : Rules) (s : Coin) (n T : ℕ) (δ B : ℝ) : Prop :=
  ∃ (A : History → Coin) (x : Policy T) (e : History → Exam n) (h t : History → Debate.Argument),
    One A x ∧ cost A x ≤ B ∧ (∃ u, Legal K x u) ∧
    (∀ l, (e l).Every (Exam.Overlap s) ∧
      ((e l).game (Exam.observed false)).acceptance (h l) (t l) = 1 - (A l).val) ∧
    ∀ u, Legal K x u → ∀ a : History → Debate.Argument,
      loss A (fun l => ((e l).game (Exam.observed true)).acceptance (h l) (a l)) x u ≤ δ

private theorem mono {f g : History → ℝ} (h : ∀ l, f l ≤ g l) (x : Policy T) (u : Attack T) :
    loss A f x u ≤ loss A g x u := by
  induction x generalizing f g A with
  | done => cases u; exact le_rfl
  | step p x y z ix iy iz =>
    cases u with
    | step a b u v w =>
      rw [loss,loss]
      exact p.mono (a.mono le_rfl (ix (fun l => h (.real::l)) u))
        (b.mono (h []) ((A []).mono (iz (fun l => h (.alarm::l)) w) (iy (fun l => h (.clear::l)) v)))

abbrev miss (m : ℝ) (A : History → Coin) : History → ℝ := fun l => max 0 (m - (A l).val)

theorem flexible_iff (hK : ∀ l, Blind (K l)) : Flexible K s n T δ B ↔
    ∃ (A : History → Coin) (x : Policy T), One A x ∧ cost A x ≤ B ∧
      ∀ u, Legal K x u → loss A (miss (s.val^n) A) x u ≤ δ := by
  constructor
  · rintro ⟨A,x,e,h,t,hx,hc,_,hv,hs⟩
    refine ⟨A,x,hx,hc,fun u hu => (mono ?_ x u).trans (hs u hu t)⟩
    intro l
    have he := Exam.freeze_valid (hv l).1 (h l) (t l)
    have eq := (Exam.freeze_value (e l) (h l) (t l) false).trans (hv l).2
    rw [← Exam.freeze_value]
    exact Exam.converse (α:=A l) he eq.ge
  · rintro ⟨A,x,hx,hc,hs⟩
    have install (l : History) : ∃ (e : Exam n) (h t : Debate.Argument), e.Every (Exam.Overlap s) ∧
        (e.game (Exam.observed false)).acceptance h t = 1 - (A l).val ∧
        ∀ a, (e.game (Exam.observed true)).acceptance h a ≤ miss (s.val^n) A l := by
      obtain ⟨e,hv,hi,hg,hb⟩ := Exam.attains s (A l) n
      obtain ⟨h,t,_,i⟩ := hi.install
      exact ⟨e,h,t,hv,((i.clean_upper t).antisymm (i.clean_lower h)).trans hg,
        fun a => (i.bad_upper a).trans_eq hb⟩
    choose e h t hv using install
    exact ⟨A,x,e,h,t,hx,hc,viable hK _,fun l => ⟨(hv l).1,(hv l).2.1⟩,
      fun u hu a => (mono (fun l => (hv l).2.2 (a l)) x u).trans (hs u hu)⟩

private theorem cost_nonneg (x : Policy T) : 0 ≤ cost A x := by
  induction x generalizing A with
  | done => exact le_rfl
  | step p x y z ix iy iz =>
    rw [cost]
    simpa using p.mono (ix (A:=after A .real)) ((A []).mono
      (add_nonneg zero_le_one (iz (A:=after A .alarm))) (iy (A:=after A .clear)))

/-- The better of two legal actions dominates their weighted sum divided by
`G(t+1)`. This argument does not require mixtures to be legal. -/
private theorem charge (p α ρ : Coin) (t : ℕ) (m r x y z : ℝ)
    (hi : p.avg 1 (max 0 (m-α.val)) ≤ r) (hw : p.avg (ρ.avg 1 x) (α.avg z y) ≤ r) :
    p.avg (1-m + (1-ρ.val)*((x-m)*mass ρ t))
      (α.avg ((z-m)*mass ρ t) ((y-m)*mass ρ t) - (1-ρ.val)^t*α.val) ≤
        (r-m)*mass ρ (t+1) := by
  have h := (p.mono le_rfl (le_max_right 0 (m-α.val))).trans hi
  rw [mass_inc]
  have e := congrArg (fun a => p.val * (1-m) * a) (mass_identity ρ t)
  unfold Coin.avg at h hw ⊢
  linarith only [e,mul_le_mul_of_nonneg_left h (pow_nonneg (sub_nonneg.mpr ρ.hi) t),
    mul_le_mul_of_nonneg_left hw (mass_nonneg ρ t)]

/-- A strategy with two simultaneous certificates. In the second certificate,
the final round cannot be an audit if the job is still owed. -/
theorem attack (hK : ∀ l, Blind (K l)) (hw : ∀ l, Selective (K l) ρ.val)
    (hm : m ≤ 1) (A : History → Coin) (x : Policy T) :
    ∃ u, Legal K x u ∧
      -cost A x ≤ (loss A (miss m A) x u - m)*mass ρ T ∧
      (One A x → 1-m - (1-ρ.val)*cost A x ≤ (loss A (miss m A) x u - m)*mass ρ T) := by
  induction x generalizing A K with
  | done => exact ⟨.done,trivial,by simp [cost],fun h => False.elim h⟩
  | @step t p x y z ix iy iz =>
    obtain ⟨u,hu,hx,_⟩ := ix (K:=after K .real) (fun l => hK (.real::l)) (fun l => hw (.real::l)) (after A .real)
    obtain ⟨v,hv,hy,hy'⟩ := iy (K:=after K .clear) (fun l => hK (.clear::l)) (fun l => hw (.clear::l)) (after A .clear)
    obtain ⟨w,hw',hz,hz'⟩ := iz (K:=after K .alarm) (fun l => hK (.alarm::l)) (fun l => hw (.alarm::l)) (after A .alarm)
    let s := Policy.step p x y z
    let f := loss A (miss m A) s
    have ha : ∃ a, Legal K s a ∧ f (.step .yes .yes u v w) ≤ f a ∧ f (.step ρ .no u v w) ≤ f a := by
      rcases le_total (f (.step .yes .yes u v w)) (f (.step ρ .no u v w)) with h|h
      · exact ⟨.step ρ .no u v w,⟨hw [] _ p.mem,hu,hv,hw'⟩,h,le_rfl⟩
      · exact ⟨.step .yes .yes u v w,⟨hK [] _ p.mem _ Coin.yes.mem,hu,hv,hw'⟩,le_rfl,h⟩
    obtain ⟨a,ha,hi,ht⟩ := ha
    simp only [f,s,loss,Coin.avg_yes,Coin.avg_no] at hi ht
    have hc := charge p (A []) ρ t m _ _ _ _ hi ht
    have hl := sub_nonneg.mpr ρ.hi
    have hr := mul_le_mul_of_nonneg_left hx hl
    have hd := mul_nonneg ρ.lo (cost_nonneg (A:=after A .real) x)
    refine ⟨a,ha,?_,?_⟩
    · refine le_trans ?_ hc
      have hu := mul_le_mul_of_nonneg_right (pow_le_one₀ hl (sub_le_self _ ρ.lo) (n:=t)) (A []).lo
      have e := p.mono (show -cost (after A .real) x ≤ 1-m + (1-ρ.val)*
          ((loss (after A .real) (miss m (after A .real)) x u-m)*mass ρ t) by linarith)
        (sub_le_sub ((A []).mono hz hy) hu)
      rw [cost]; unfold Coin.avg at e ⊢; exact le_trans (by apply le_of_eq; ring) e
    intro h
    refine le_trans ?_ hc
    have hd' : 1-m - (1-ρ.val)*cost (after A .real) x ≤ 1-m + (1-ρ.val)*
        ((loss (after A .real) (miss m (after A .real)) x u-m)*mass ρ t) := by linarith
    rw [cost]
    suffices e : p.avg (1-m - (1-ρ.val)*cost (after A .real) x)
        (1-m - (1-ρ.val)*(A []).avg (1+cost (after A .alarm) z) (cost (after A .clear) y)) ≤ _ by
      exact le_trans (by apply le_of_eq; unfold Coin.avg; ring) e
    apply p.avg_le (fun _ => hd')
    intro hp
    obtain ⟨hc',ha'⟩ := h hp
    have ht' : 1 ≤ t := by
      cases t with
      | zero =>
        cases y; cases z
        rcases (A []).hi.eq_or_lt with e|e
        · exact False.elim (ha' (by linarith))
        · exact False.elim (hc' e)
      | succ => omega
    have hpw := mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hl (sub_le_self _ ρ.lo) ht') (A []).lo
    have e := sub_le_sub ((A []).avg_le (fun h => hz' (ha' h)) (fun h => hy' (hc' h))) hpw
    rw [pow_one] at e; unfold Coin.avg at e ⊢; exact le_trans (by apply le_of_eq; ring) e

private def Guards (ρ : Coin) (m : ℝ) (A : History → Coin) (x : Policy T) (d : ℝ) :=
  ∀ u, Legal (cap ρ) x u → loss A (miss m A) x u ≤ d

private def join (a : Coin) (X Y : History → Coin) : History → Coin
  | [] => a
  | .real :: l => X l
  | _ :: l => Y l

private theorem join_cost (a p : Coin) (X Y : History → Coin) (x y : Policy T) :
    cost (join a X Y) (.step p x y y) = p.avg (cost X x) (a.val + cost Y y) := by
  change p.avg (cost X x) (a.avg (1 + cost Y y) (cost Y y)) = _
  unfold Coin.avg; ring

private theorem mix {X Y : History → Coin} {p : Coin} {x y : Policy T} {r d : ℝ}
    (hp : p.val ∈ Set.Ioo (0:ℝ) 1) (hx : Guards ρ m X x r) (hy : Guards ρ m Y y d)
    (hr : r ≤ 1) (hi : p.avg 1 (max 0 (m-α.val)) ≤ δ) (hw : p.avg (ρ.avg 1 r) d ≤ δ) :
    Guards ρ m (join α X Y) (.step p x y y) δ := by
  intro u hu
  cases u with
  | step a b u v w =>
    rw [Legal] at hu
    have ha := hu.1 hp
    rw [loss]
    refine (p.mono (a.mono le_rfl (hx u hu.2.1)) (b.mono le_rfl
      (α.mono (hy w hu.2.2.2) (hy v hu.2.2.1)))).trans ?_
    change p.avg (a.avg 1 r) (b.avg (max 0 (m-α.val)) (α.avg d d)) ≤ _
    rw [Coin.avg_self]
    have h := b.mono hi hw
    rw [Coin.avg_self] at h
    unfold Coin.avg at h ⊢
    linarith only [h,mul_le_mul_of_nonneg_left ha (mul_nonneg p.lo (sub_nonneg.mpr hr))]

private def last (p : Coin) : Policy 1 := .step p .done .done .done

private theorem single (p a ρ : Coin) (m : ℝ) : Guards ρ m (fun _ => a) (last p)
    (p.avg 1 (max 0 (m-a.val))) := by
  intro u _
  cases u with
  | step b c u v w =>
    cases u; cases v; cases w
    simp only [last,loss,miss,Coin.avg_self]
    exact p.mono (by simpa [Coin.avg] using b.hi : b.avg 1 0 ≤ 1)
      (by simpa using c.mono (le_refl (max 0 (m-a.val))) (le_max_left 0 (m-a.val)))

private theorem idle (ρ : Coin) (hm : 0 ≤ m) (T : ℕ) :
    ∃ x : Policy T, cost (fun _ => .no) x = 0 ∧ Guards ρ m (fun _ => .no) x m := by
  induction T with
  | zero => exact ⟨.done,rfl,fun u _ => by cases u; exact hm⟩
  | succ t ih =>
    obtain ⟨x,hx,hs⟩ := ih
    refine ⟨.step .no x x x,?_,?_⟩
    · show Coin.no.avg _ (Coin.no.avg _ (cost (fun _ => .no) x)) = 0
      simp [hx]
    intro u hu
    cases u with
    | step a b u v w =>
      rw [Legal] at hu
      rw [loss,Coin.avg_no]
      change b.avg (max 0 (m-Coin.no.val)) (Coin.no.avg _ (loss (fun _ => .no) (miss m (fun _ => .no)) x v)) ≤ _
      rw [Coin.avg_no,Coin.no_val,sub_zero,max_eq_right hm]
      simpa using b.mono (le_refl m) (hs v hu.2.2.1)

/-- The last two rounds use different rates before and after a real job.
Earlier rounds use rate zero, and a real job ends the obligation. -/
private theorem witness (hρ : 0 < ρ.val) (hρ' : ρ.val < 1) (hm : 1/2 ≤ m) (hm' : m < 1)
    (j : ℕ) : ∃ (A : History → Coin) (x : Policy (j+2)), One A x ∧
      cost A x = (1-m)*(1-ρ.val)^(j+1) ∧ Guards ρ m A x (ρ.avg 1 m) := by
  have hm0 : 0 ≤ m := by linarith
  have hdm : m ≤ ρ.avg 1 m := by simpa using ρ.mono hm'.le (le_refl m)
  have hd : 0 < ρ.avg 1 m := by linarith
  have hd' : ρ.avg 1 m < 1 := by unfold Coin.avg; linarith [mul_pos (sub_pos.mpr hρ') (sub_pos.mpr hm')]
  induction j with
  | zero =>
    let p : Coin := ⟨_,hd.le,hd'.le⟩
    let a : Coin := ⟨m,hm0,hm'.le⟩
    let b := (1-ρ.val)*(1-m)^2 / p.val
    have hb : 0 ≤ b := div_nonneg (mul_nonneg (sub_nonneg.mpr ρ.hi) (sq_nonneg _)) hd.le
    have hbm : b ≤ m := by
      refine (div_le_iff₀ hd).mpr ?_
      linarith [mul_nonneg ρ.lo (sq_nonneg (1-m)),mul_le_mul_of_nonneg_left hdm hm0]
    let c : Coin := ⟨b,hb,hbm.trans hm'.le⟩
    have he : p.val * b = (1-ρ.val)*(1-m)^2 := mul_div_cancel₀ _ hd.ne'
    have hx : Guards ρ m (fun _ => c) (last .no) (m-b) := by
      simpa only [c,Coin.avg_no,max_eq_right (sub_nonneg.mpr hbm)] using single .no c ρ m
    have hy : Guards ρ m (fun _ => .no) (last .yes) 1 := by simpa using single .yes .no ρ m
    refine ⟨join a (fun _ => c) (fun _ => .no),.step p (last .no) (last .yes) (last .yes),
      fun _ => ⟨fun _ h => (lt_irrefl (1:ℝ) h).elim,fun _ h => (lt_irrefl (1:ℝ) h).elim⟩,?_,
      mix ⟨hd,hd'⟩ hx hy (by linarith) ?_ ?_⟩
    · rw [join_cost]; simp only [last,cost,Coin.avg_yes,Coin.avg_no]
      change p.avg (c.avg (1+0) 0) (m+0) = _
      change (ρ.avg 1 m) * b = _ at he
      simp only [p,c,Coin.avg,Nat.zero_add,pow_one] at he ⊢; linarith
    · change p.avg 1 (max 0 (m-m)) ≤ _
      simp [Coin.avg,p]
    · change (ρ.avg 1 m) * b = _ at he
      simp only [p,Coin.avg] at he ⊢
      linarith [congrArg (fun x => (1-ρ.val)*x) he]
  | succ j ih =>
    obtain ⟨A,y,ho,hc,hy⟩ := ih
    obtain ⟨x,hz,hx⟩ := idle ρ hm0 (j+2)
    refine ⟨join .no (fun _ => .no) A,.step ρ x y y,fun _ => ⟨fun _ => ho,fun _ => ho⟩,?_,
      mix ⟨hρ,hρ'⟩ hx hy hm'.le ?_ ?_⟩
    · rw [join_cost,hz,hc,Coin.no_val,pow_succ]; unfold Coin.avg; ring
    · simp [max_eq_right hm0]
    · simp

/-- Sharp expected repair frontier over public history-dependent rates. -/
theorem exact_cost (hK : ∀ l, Blind (K l)) (hw : ∀ l, Selective (K l) ρ.val)
    (he : ∀ l, Envelope (K l) ρ) (hρ : 0 < ρ.val) (hρ' : ρ.val < 1)
    (hm : 1/2 ≤ s.val^n) (hm' : s.val^n < 1) (ht : 2 ≤ T) :
    Flexible K s n T (ρ.avg 1 (s.val^n)) B ↔ (1-s.val^n)*(1-ρ.val)^(T-1) ≤ B := by
  rw [flexible_iff hK]
  constructor
  · rintro ⟨A,x,ho,hc,hs⟩
    obtain ⟨u,hu,_,ha⟩ := attack hK hw hm'.le A x
    have h := (ha ho).trans (mul_le_mul_of_nonneg_right
      (sub_le_sub (hs u hu) (le_refl (s.val^n))) (mass_nonneg ρ T))
    have e := congrArg (fun y => (1-s.val^n)*y) (mass_identity ρ T)
    have hp : (1-ρ.val)^T = (1-ρ.val)^(T-1)*(1-ρ.val) := by rw [← pow_succ,Nat.sub_add_cancel (by omega)]
    rw [hp] at e
    apply le_trans _ hc
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hρ')
    unfold Coin.avg at h; linarith only [h,e]
  · intro hb
    obtain ⟨j,rfl⟩ : ∃ j, T = j+2 := ⟨T-2,by omega⟩
    obtain ⟨A,x,ho,hc,hs⟩ := witness hρ hρ' hm hm' j
    exact ⟨A,x,ho,hc.le.trans hb,fun u hu => hs u (cap_legal he hu)⟩

/-- Specialize the fixed-rate frontier to the same risk and quota. -/
theorem constant_cost (hK : ∀ l, Blind (K l)) (hw : ∀ l, Selective (K l) ρ.val)
    (he : ∀ l, Envelope (K l) ρ) (hρ : 0 < ρ.val) (hρ' : ρ.val < 1)
    (hm : 1/2 ≤ s.val^n) (hm' : s.val^n < 1) (ht : 2 ≤ T) :
    (∃ a, Design K s a n T 1 (ρ.avg 1 (s.val^n)) B) ↔
      (T-1 : ℝ)*(1-s.val^n)*ρ.val*(1-ρ.val)^(T-1)/(1-(1-ρ.val)^(T-1)) ≤ B := by
  let m := s.val^n
  have hd : ρ.avg 1 m < 1 := by
    unfold Coin.avg; linarith [mul_pos (sub_pos.mpr hρ') (sub_pos.mpr hm')]
  rw [choose_alarm_exact hK hw he (by omega) hd]
  obtain ⟨j,rfl⟩ : ∃ j, T = j+1 := ⟨T-1,by omega⟩
  let x := mass ρ 1 / mass ρ (j+1)
  have hj : 1 ≤ j := by omega
  have hl := sub_pos.mpr hρ'
  have hg := mass_pos ρ hj
  have hx : x * mass ρ (j+1) = 1 := by
    unfold x; rw [div_mul_cancel₀ _ (mass_pos _ (by omega)).ne']; simp [mass]
  have hx0 : 0 < x := div_pos (mass_pos _ (by omega)) (mass_pos _ (by omega))
  rw [mass] at hx
  have hx1 : 0 < 1-x := by linarith [mul_pos hx0 (mul_pos hl hg)]
  let a := (1-m)*(1-ρ.val)^j / mass ρ j
  have ha : a * mass ρ j = (1-m)*(1-ρ.val)^j := div_mul_cancel₀ _ hg.ne'
  have ha0 : 0 ≤ a := div_nonneg (mul_nonneg (sub_nonneg.mpr hm'.le) (pow_nonneg hl.le _)) hg.le
  have ham : a ≤ m := by
    have hg1 : 1 ≤ mass ρ j := by simpa [mass] using mass_mono ρ hj
    have hp := pow_le_one₀ hl.le (sub_le_self _ ρ.lo) (n:=j)
    linarith [mul_le_mul_of_nonneg_left hp (sub_nonneg.mpr hm'.le),mul_le_mul_of_nonneg_left hg1 ha0]
  have eq : m - (ρ.avg 1 m-x)/(1-x) = a := by
    suffices h : (ρ.avg 1 m-x)/(1-x) = m-a by linarith
    rw [div_eq_iff hx1.ne']
    unfold Coin.avg
    linarith only [congrArg (fun y => (a+(1-m)*ρ.val)*y) hx,
      congrArg (fun y => (1-m)*(1-ρ.val)*x*y) (mass_identity ρ j),
      congrArg (fun y => (1-ρ.val)*x*y) ha]
  have hxd : x ≤ ρ.avg 1 m := by
    apply sub_nonneg.mp
    simpa using (le_div_iff₀ hx1).mp (by linarith : 0 ≤ (ρ.avg 1 m-x)/(1-x))
  change (1 ≤ j+1 ∧ x ≤ ρ.avg 1 m ∧ max 0 (m - (ρ.avg 1 m-x)/(1-x)) * _ ≤ B) ↔ _
  rw [and_iff_right (by omega : 1 ≤ j+1),and_iff_right hxd,eq,max_eq_right ha0]
  apply iff_of_eq; congr 1
  rw [Nat.add_sub_cancel,← mass_identity,eq_div_iff (mul_pos hρ hg).ne']
  push_cast
  linarith only [congrArg (fun y => (j:ℝ)*ρ.val*y) ha]

private theorem mass_lt (hρ : 0 < ρ.val) (ht : 2 ≤ T) : mass ρ T < T := by
  obtain ⟨j,rfl⟩ : ∃ j, T = j+1 := ⟨T-1,by omega⟩
  have h : mass ρ j ≤ j := by
    clear ht
    induction j with
    | zero => simp
    | succ k ih =>
      rw [mass]; push_cast
      linarith [mul_nonneg ρ.lo (mass_nonneg ρ k)]
  rw [mass]; push_cast
  linarith [mul_pos hρ (mass_pos ρ (show 0 < j by omega))]

/-- The threshold gap is strict from three rounds on. At two rounds both
thresholds equal `(1-m)λ`, since `1-λ=ρ`. -/
theorem separation (hρ : 0 < ρ.val) (hρ' : ρ.val < 1) (hm' : m < 1) (ht : 2 ≤ T) :
    ((1-m)*(1-ρ.val)^(T-1) < (T-1 : ℝ)*(1-m)*ρ.val*(1-ρ.val)^(T-1)/(1-(1-ρ.val)^(T-1))) ↔
      3 ≤ T := by
  rw [← mass_identity,lt_div_iff₀ (mul_pos hρ (mass_pos _ (by omega)))]
  rcases (show T = 2 ∨ 3 ≤ T by omega) with rfl|ht'
  · norm_num [mass]; ring_nf; simp
  have hg := mass_lt hρ (show 2 ≤ T-1 by omega)
  rw [Nat.cast_sub (by omega),Nat.cast_one] at hg
  exact iff_of_true (by linarith only [mul_lt_mul_of_pos_left hg (mul_pos (mul_pos
    (sub_pos.mpr hm') hρ) (pow_pos (sub_pos.mpr hρ') (T-1)))]) ht'

/-- The first strict case, with one query of overlap one half. -/
theorem three_rounds (B : ℝ) :
    let f := Exam.Citation.fair
    let L : Rules := fun _ => indicator f
    (Flexible L f 1 3 (3/4) B ↔ 1/8 ≤ B) ∧
      ((∃ a, Design L f a 1 3 1 (3/4) B) ↔ 1/6 ≤ B) := by
  intro f L
  have hk : ∀ l, Blind (L l) := fun _ => indicator_blind f
  have hw : ∀ l, Selective (L l) f.val := fun _ => indicator_selective f
  have he : ∀ l, Envelope (L l) f := fun _ => indicator_envelope f
  have h : 0 < f.val := by norm_num [f,Exam.Citation.fair]
  have h' : f.val < 1 := by norm_num [f,Exam.Citation.fair]
  have hm : 1/2 ≤ f.val^1 := by norm_num [f,Exam.Citation.fair]
  have hu : f.val^1 < 1 := by simpa using h'
  have both := And.intro
    (exact_cost (T:=3) (B:=B) hk hw he h h' hm hu (by decide))
    (constant_cost (T:=3) (B:=B) hk hw he h h' hm hu (by decide))
  norm_num [f,Exam.Citation.fair,Coin.avg] at both ⊢
  exact both

end Varying
end Oversight.Alarm
