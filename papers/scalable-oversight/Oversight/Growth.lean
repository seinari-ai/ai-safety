import Oversight.Exact

/-!
A uniform finite ROC bound with a vanishing residual budget. The upper (safety)
construction uses uniform sampling without replacement, even at the last job.
-/
noncomputable section
namespace Oversight

variable {T t k : ℕ} {K : Rules} {α β : Coin} {δ R D : ℝ}

private def potential (R D : ℝ) (t k : ℕ) : ℝ := D * (k:ℝ) / t + R * k

private theorem potential_ge (hR : 0 ≤ R) (hD : 1 ≤ D) (t k : ℕ) :
    (k:ℝ) / t ≤ potential R D t k := by
  apply le_trans _ (le_add_of_nonneg_right (mul_nonneg hR (Nat.cast_nonneg _)))
  exact div_le_div_of_nonneg_right (le_mul_of_one_le_left (Nat.cast_nonneg _) hD) (Nat.cast_nonneg _)

/-- The uniform-sampling potential pays the fixed ROC intercept on a real job;
the remaining gain cancels against the lost continuation on a checked job. -/
private theorem budget_step (p a b : Coin) (hR : 0 ≤ R) (hD : 1 ≤ D)
    (ht : 0 < t) (hk : 0 < k) (hkt : k ≤ t) (hp : p.val * (t+1 : ℝ) = k)
    (ha : a.val ≤ R + D * b.val) :
    p.avg (a.avg 1 (potential R D t (k-1))) (b.avg 0 (potential R D t k)) ≤
    potential R D (t+1) k := by
  have ht' : 0 < (t:ℝ) := by exact_mod_cast ht
  have hkt' : (k:ℝ) ≤ t := by exact_mod_cast hkt
  have hkm : (↑(k-1) : ℝ) = k - 1 := by rw [Nat.cast_sub hk]; simp
  have hreal : a.avg 1 (potential R D t (k-1)) ≤
      potential R D t (k-1) + R + D * b.val * (1 - ((k-1:ℕ):ℝ)/t) := by
    have hl := potential_ge hR hD t (k-1)
    have hn : 0 ≤ ((k-1:ℕ):ℝ)/t := by positivity
    have hu : ((k-1:ℕ):ℝ)/t ≤ 1 := (div_le_one ht').mpr (by rw [hkm]; linarith)
    have h₁ := mul_le_mul_of_nonneg_left hl a.lo
    have h₂ := mul_le_mul_of_nonneg_right ha (sub_nonneg.mpr hu)
    unfold Coin.avg; linarith [mul_nonneg hR hn]
  have haudit : b.avg 0 (potential R D t k) ≤
      potential R D t k - b.val * (D * k / t) := by
    unfold Coin.avg potential
    linarith [mul_nonneg b.lo (mul_nonneg hR (Nat.cast_nonneg (α:=ℝ) k))]
  refine (p.mono hreal haudit).trans (le_of_eq ?_)
  unfold Coin.avg potential
  rw [hkm, Nat.cast_add, Nat.cast_one]
  have hne : (t:ℝ)+1 ≠ 0 := by positivity
  field_simp
  rw [← hp]; ring

theorem uniform_roc (hR : 0 ≤ R) (hD : 1 ≤ D)
    (he : ∀ h, ∀ p ∈ Set.Ioo (0:ℝ) 1, ∀ a ∈ Set.Icc (0:ℝ) 1,
      ∀ b ∈ Set.Icc (0:ℝ) 1, K h p a b → a ≤ R + D * b)
    (hk : k ≤ t) (u : Attack t) (hu : Legal K (schedule .no t k) u) :
    risk α 0 (schedule .no t k) u ≤ D * (k:ℝ) / t + R * k := by
  induction t generalizing k K with
  | zero => cases u; simp [risk,play,schedule,show k = 0 by omega]
  | succ t ih =>
    cases u with
    | step a b u v w =>
      rcases hk.eq_or_lt with heq|hlt
      · subst k
        exact (risk_mem (α:=α) ⟨le_rfl,zero_le_one⟩ _ _).2.trans
          ((le_of_eq (div_self (by positivity : ((t+1:ℕ):ℝ) ≠ 0)).symm).trans
          (potential_ge hR hD (t+1) (t+1)))
      rw [schedule] at hu ⊢
      rw [Legal] at hu
      rw [risk_step]
      have hx := ih (K:=after K .real) (fun h => he (.real::h)) (k:=k-1) (by omega) u hu.2.1
      have hy := ih (K:=after K .clear) (fun h => he (.clear::h)) (k:=k) (by omega) v hu.2.2.1
      have hz := ih (K:=after K .alarm) (fun h => he (.alarm::h)) (k:=k) (by omega) w hu.2.2.2
      refine ((draw .no (t+1) k).mono (a.mono le_rfl hx)
        (b.mono le_rfl ((α.mono hz hy).trans_eq (α.avg_self _)))).trans ?_
      rcases Nat.eq_zero_or_pos k with rfl|hk0
      · simp [Coin.avg]
      let p := draw .no (t+1) k
      have hp : p.val * (t+1:ℝ) = k := by simpa [p] using draw_mul (ρ:=.no) hk (Nat.succ_pos t)
      have hi : p.val ∈ Set.Ioo (0:ℝ) 1 := by
        rw [Set.mem_Ioo,show p = draw .no (t+1) k from rfl,draw_eq hk (Nat.succ_pos t),mass_no,mass_no]
        exact ⟨div_pos (by positivity) (by positivity), (div_lt_one (by positivity)).mpr (by exact_mod_cast hlt)⟩
      exact budget_step p a b hR hD (by omega) hk0 (by omega) hp
        (he [] p.val hi _ a.mem _ b.mem hu.1)

theorem uniform_bound {L : Law} (hR : 0 < R) (he : Upper L T R)
    (hk : k ≤ T) (u : Attack T) (hu : Legal (fun _ => L) (schedule .no T k) u) :
    risk α 0 (schedule .no T k) u ≤ 2 * R * k := by
  have ht : (T:ℝ) ≠ 0 := by intro h; have := he.1; rw [h,mul_zero] at this; linarith
  have h := uniform_roc (α:=α) hR.le he.1 (K:=fun _ => L)
    (fun _ p hp a ha b hb hl => (he.2 p hp a ha b hb hl).trans_eq (by ring)) hk u hu
  refine h.trans_eq ?_; field_simp; ring

theorem achievable {L : Law} (hK : Blind L) (hR : 0 < R) (he : Upper L T R)
    (hd : δ < 1) (hk : 0 < k) (hr : 2 * R * k ≤ room δ β.val) :
    Works (fun _ => L) α β.val T k δ := by
  have ht : k ≤ T := by
    have hu := he.1
    apply Nat.cast_le (α:=ℝ) |>.mp
    apply le_of_mul_le_mul_left _ hR
    linarith [(room_mem hd β.hi).2,mul_nonneg hR.le (Nat.cast_nonneg (α:=ℝ) k)]
  refine ⟨_,schedule_hard .no α ht,viable (fun _ => hK) _,fun u hu => ?_⟩
  exact (risk_le_tilt β.lo _ _).trans ((tilt_mono β.hi (uniform_bound hR he ht u hu)).trans
    ((tilt_budget hd β.hi (by positivity : (0:ℝ) < 2 * R * k)).mpr hr))

/-- Simultaneous probability of surviving all audit tests and receiving a hit
on at least one of the required real jobs. Extra real jobs can only help. -/
theorem repeat_risk (a b : Coin) {s : Policy T} (hh : Hard α s k) :
    (1-b.val)^T * (1 - (1-a.val)^k) ≤ risk α 0 s (repeatTest a b T) := by
  have ha := sub_nonneg.mpr a.hi
  have hb := sub_nonneg.mpr b.hi
  have ha1 : 1-a.val ≤ 1 := sub_le_self _ a.lo
  have hb1 : 1-b.val ≤ 1 := sub_le_self _ b.lo
  induction s generalizing k with
  | done =>
    have : k = 0 := hh
    simp [this]; exact le_rfl
  | @step t p x y z ix iy iz =>
    rcases Nat.eq_zero_or_pos k with rfl|hk
    · simp only [pow_zero,sub_self,mul_zero]
      exact (risk_mem ⟨le_rfl,zero_le_one⟩ _ _).1
    obtain _|j := k
    · contradiction
    rw [repeatTest,risk_step]
    rw [Hard] at hh
    conv_lhs => rw [← p.avg_self ((1-b.val)^(t+1) * (1-(1-a.val)^(j+1)))]
    apply p.avg_le
    · intro hp
      have hx := ix (hh.1 hp)
      refine le_trans ?_ (a.mono le_rfl hx)
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hb hb1 (Nat.le_succ t))
        (sub_nonneg.mpr (pow_le_one₀ ha ha1))).trans ?_
      simp only [Nat.add_sub_cancel,Coin.avg,pow_succ]
      linarith [mul_le_of_le_one_right a.lo (pow_le_one₀ (n:=t) hb hb1)]
    · intro hp
      have hh' := α.avg_le (fun h => iz (hh.2.2 hp h)) (fun h => iy (hh.2.1 hp h))
      rw [Coin.avg_self] at hh'
      refine le_trans ?_ (b.mono le_rfl hh')
      rw [pow_succ]; unfold Coin.avg; exact le_of_eq (by ring)

/-- Every positive witness forces a horizon-independent ceiling. -/
theorem selective_log {s : Policy T} {ρ : Coin} (hh : Hard α s k)
    (hs : Safe K α β.val s δ) (hw : ∀ h, Selective (K h) ρ.val) (hd : δ < 1)
    (hρ : 0 < ρ.val) (hu : ρ.val < 1) :
    (k:ℝ) ≤ Real.log (1-δ) / Real.log (1-ρ.val) := by
  have h := (repeat_risk ρ .no hh).trans ((play_mono (α:=α) (fun _ => β.lo) s _).trans
    (hs.2 _ (legal_repeat (K:=K) (a:=ρ) (b:=.no) hw s)))
  simp only [Coin.no_val, sub_zero, one_pow, one_mul] at h
  have hl := Real.log_le_log (sub_pos.mpr hd) (show 1-δ ≤ (1-ρ.val)^k by linarith)
  rw [Real.log_pow] at hl
  exact (le_div_iff_of_neg (Real.log_neg (sub_pos.mpr hu) (by linarith))).mpr hl

theorem selective_ceiling {s : Policy T} {ρ : Coin} (hh : Hard α s k)
    (hs : Safe K α β.val s δ) (hw : ∀ h, Selective (K h) ρ.val) (hd : δ < 1)
    (hρ : 0 < ρ.val) (hu : ρ.val < 1) :
    k ≤ ⌈Real.log (1-δ) / Real.log (1-ρ.val)⌉₊ :=
  Nat.cast_le (α:=ℝ) |>.mp ((selective_log hh hs hw hd hρ hu).trans (Nat.le_ceil _))

theorem room_le (hd0 : 0 ≤ δ) (hd : δ < 1) (β : Coin) : room δ β.val ≤ δ := by
  apply max_le hd0
  rcases β.hi.eq_or_lt with h|h
  · simpa [h]
  rw [div_le_iff₀ (by linarith : 0 < 1-β.val)]; linarith [mul_nonneg β.lo (sub_nonneg.mpr hd.le)]

theorem bernoulli_hit (a : Coin) (k : ℕ) :
    (k:ℝ) * a.val ≤ (1 - (1-a.val)^k) * (1 + k * a.val) := by
  have h₀ := sub_nonneg.mpr a.hi
  have h₁ := one_add_mul_le_pow (show -2 ≤ a.val by linarith [a.lo]) k
  have h₂ : (1-a.val) * (1+a.val) ≤ 1 := by nlinarith [sq_nonneg a.val]
  have h₃ : (1-a.val)^k * (1+k*a.val) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h₁ (pow_nonneg h₀ k)).trans
      (by rw [← mul_pow]; exact pow_le_one₀ (mul_nonneg h₀ (by linarith [a.lo])) h₂)
  linarith

def margin (δ : ℝ) := (1-δ)/2

theorem necessary {L : Law} {r : ℝ} (hK : Blind L) (hl : Lower L T r)
    (hd0 : 0 ≤ δ) (hd : δ < 1) {s : Policy T} (hh : Hard α s k)
    (hs : Safe (fun _ => L) α β.val s δ) :
    margin δ ^ 2 * r * k ≤ room δ β.val := by
  have hc : margin δ ∈ Set.Ioo (0:ℝ) 1 := by unfold margin; constructor <;> linarith
  obtain ⟨a,ha,b,hb,ha',hb',hl'⟩ := hl _ hc
  let A : Coin := ⟨a,ha.1,ha.2⟩
  let B : Coin := ⟨b,hb.1,hb.2⟩
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simpa using (room_mem hd β.hi).1
  have ht := hk.trans_le (hard_le hh)
  have hh' := repeat_risk A B hh
  have hu := legal_repeat (K:=fun _ => L) (a:=A) (b:=B) (fun _ => hl') s
  have hf := (tilt_le_finish (α:=α) β.hi ht s _).trans (hs.2 _ (legal_finish (fun _ => hK) hu))
  have hroom : risk α 0 s (repeatTest A B T) ≤ room δ β.val := by
    rcases ((risk_mem (α:=α) ⟨le_rfl,zero_le_one⟩ s (repeatTest A B T)).1).eq_or_lt with h|h
    · exact h.ge.trans (room_mem hd β.hi).1
    exact (tilt_budget hd β.hi h).mp hf
  have hmiss : 1 - margin δ ≤ (1-B.val)^T := by
    have h' := one_add_mul_le_pow (show -2 ≤ -B.val by linarith [B.hi]) T
    rw [← sub_eq_add_neg] at h'
    change (T:ℝ)*B.val ≤ margin δ at hb'
    linarith
  have hhit := sub_nonneg.mpr (pow_le_one₀ (n:=k) (sub_nonneg.mpr A.hi) (sub_le_self _ A.lo))
  have hprod := ((mul_le_mul_of_nonneg_right hmiss hhit).trans hh').trans hroom
  have hmain : (1-margin δ) * (k * A.val) ≤ room δ β.val * (1 + k*A.val) := by
    refine (mul_le_mul_of_nonneg_left (bernoulli_hit A k) (sub_nonneg.mpr hc.2.le)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hprod (add_nonneg zero_le_one (mul_nonneg (by positivity) A.lo))
  have hgap : margin δ ≤ (1-margin δ)-room δ β.val := by
    unfold margin; linarith [room_le hd0 hd β]
  have hleft := mul_le_mul_of_nonneg_right hgap (mul_nonneg (Nat.cast_nonneg (α:=ℝ) k) A.lo)
  have hright := mul_le_mul_of_nonneg_left (show margin δ * r ≤ A.val from ha')
    (mul_nonneg hc.1.le (Nat.cast_nonneg (α:=ℝ) k))
  linarith

/-- Joint finite growth law. Both bounds keep the residual error budget, so
they apply even with `β(T) ↑ δ`. -/
theorem roc_sandwich {L : Law} {r : ℝ} (hK : Blind L) (hR : 0 < R)
    (he : Upper L T R) (hl : Lower L T r) (hd0 : 0 ≤ δ) (hd : δ < 1) (α β : Coin) :
    let M := quota (fun _ => L) α β.val T δ
    margin δ ^ 2 * r * M ≤ room δ β.val ∧ room δ β.val < 2 * R * ((M:ℝ)+1) := by
  intro M
  constructor
  · rcases Nat.eq_zero_or_pos M with h|h
    · simpa [h] using (room_mem hd β.hi).1
    obtain ⟨s,hh,hs⟩ := quota_works h
    exact necessary hK hl hd0 hd hh hs
  · by_contra! h
    have hw := achievable (α:=α) hK hR he hd (Nat.succ_pos M) (by simpa using h)
    exact Nat.not_succ_le_self M (works_le_quota hw)

end Oversight
