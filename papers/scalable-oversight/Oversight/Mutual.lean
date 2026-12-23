import Oversight.Growth
import Oversight.MIgap

/-!
# Prior-dependent information and a shrinking safety budget

All information prices are in nats. Unlike a fixed rare witness, the permitted
channel can change with the defender's current conditional real-job probability.
-/
noncomputable section
namespace Oversight

variable {T t k : ℕ} {α β : Coin} {δ ε γ s w : ℝ}

/-- The risk increments of uniform sampling cost at most twice the local price
when the count/timescale ratio is small. At larger ratios use the unit bound. -/
private theorem information_step (p a b : Coin) (ht : 0 < t) (hk : 0 < k)
    (hp : p.val * ((t:ℝ)+1) = k) (hs : p.val ≤ 1/16) (hε : 0 ≤ ε)
    (ha : miLaw ε p.val a.val b.val) :
    p.avg (a.avg 1 (16 * ((k-1:ℕ):ℝ) / t + 2 * ε * t))
      (b.avg 0 (16 * (k:ℝ) / t + 2 * ε * t)) ≤ 16 * (k:ℝ) / (t+1) + 2 * ε * (t+1) := by
  have ht' : 0 < (t:ℝ) := Nat.cast_pos.mpr ht
  have hp' : p.val ≤ (k:ℝ) / t := (le_div_iff₀ ht').mpr (by linarith [p.lo])
  have hmi := mi_lower_small p.mem a.mem b.mem hs
  change mutualInfo _ _ _ ≤ ε at ha
  have hmi' : p.val * a.val ≤ 4 * p.val * b.val + 2 * ε := by linarith
  let x := 16 * ((k-1:ℕ):ℝ) / t + 2 * ε * t
  let y := 16 * (k:ℝ) / t + 2 * ε * t
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 16 * p.val ≤ y := by unfold y; rw [mul_div_assoc]; linarith [mul_nonneg hε ht'.le]
  have hgain : 4 * p.val * b.val ≤ (1-p.val) * b.val * y := by
    have h₁ := mul_le_mul_of_nonneg_left hy (mul_nonneg (sub_nonneg.mpr p.hi) b.lo)
    have h₂ := mul_le_mul_of_nonneg_right hs (mul_nonneg p.lo b.lo)
    linarith [mul_nonneg p.lo b.lo]
  have hid : p.avg x y + 2 * ε = 16 * (k:ℝ) / (t+1) + 2 * ε * (t+1) := by
    unfold Coin.avg x y
    rw [Nat.cast_sub hk, Nat.cast_one]
    field_simp
    rw [← hp]; ring
  rw [← hid]
  change p.avg (a.avg 1 x) (b.avg 0 y) ≤ _
  unfold Coin.avg
  linarith [mul_nonneg (mul_nonneg p.lo a.lo) hx]

theorem information_uniform (hε : 0 ≤ ε) (hk : k ≤ T) (u : Attack T)
    (hu : Legal (fun _ => miLaw ε) (schedule .no T k) u) :
    risk α 0 (schedule .no T k) u ≤ 16 * (k:ℝ) / T + 2 * ε * T := by
  induction T generalizing k with
  | zero => cases u; simp [risk,play,schedule]
  | succ t ih =>
    let p := draw .no (t+1) k
    have hp : p.val * ((t:ℝ)+1) = k := by simpa [p] using draw_mul (ρ:=.no) hk (Nat.succ_pos t)
    by_cases hs : p.val ≤ 1/16
    · have hkt : k ≤ t := by
        by_contra hn
        have : p.val = 1 := by unfold p; rw [show k = t+1 by omega, draw_last _ (by omega)]
        linarith
      cases u with
      | step a b u v w =>
        rw [schedule,Legal] at hu
        rw [schedule,risk_step]
        have hx := ih (k:=k-1) (by omega) u hu.2.1
        have hy := ih hkt v hu.2.2.1
        have hz := ih hkt w hu.2.2.2
        refine (p.mono (a.mono le_rfl hx) (b.mono le_rfl ((α.mono hz hy).trans_eq (α.avg_self _)))).trans ?_
        rcases Nat.eq_zero_or_pos k with rfl|hk0
        · have h : p.val = 0 := draw_zero .no _
          simp only [Coin.avg,h,zero_mul,sub_zero,one_mul,zero_add,Nat.cast_zero,mul_zero,zero_div,
            Nat.cast_add,Nat.cast_one]
          linarith [mul_nonneg b.lo (mul_nonneg hε (Nat.cast_nonneg (α:=ℝ) t))]
        simpa only [Nat.cast_add,Nat.cast_one] using information_step p a b (by omega) hk0 hp hs hε hu.1
    · have h0 : 1 ≤ 16 * (k:ℝ) / ((t+1:ℕ):ℝ) := by
        rw [le_div_iff₀ (by positivity),Nat.cast_add,Nat.cast_one,← hp]
        linarith [mul_le_mul_of_nonneg_right (le_of_not_ge hs) (show 0 ≤ (t:ℝ)+1 by positivity)]
      exact (risk_mem ⟨le_rfl,zero_le_one⟩ _ _).2.trans (h0.trans (le_add_of_nonneg_right (by positivity)))

/-- Prepend fully audited jobs. This lets a long deployment use the optimal
active horizon. On the zero-miss game an early strike pays zero. -/
theorem extend_zero {L : Law} {d : ℝ} (hK : Blind L) (hd : 0 ≤ d) (ht : t ≤ T)
    (hw : Works (fun _ => L) α 0 t k d) : Works (fun _ => L) α 0 T k d := by
  induction T,ht using Nat.le_induction with
  | base => exact hw
  | succ n _ ih =>
    obtain ⟨x,hx,hs⟩ := ih
    refine ⟨.step .no x x x,⟨fun h => (lt_irrefl _ h).elim, fun _ _ => hx,fun _ _ => hx⟩,viable (fun _ => hK) _,?_⟩
    intro u hu
    cases u with
    | step a b u v w =>
      rw [Legal] at hu
      rw [risk_step,Coin.avg_no]
      exact (b.mono hd ((α.mono (hs.2 w hu.2.2.2) (hs.2 v hu.2.2.1)).trans_eq (α.avg_self _))).trans_eq (b.avg_self _)

/-- Match both constraints by choosing an active horizon after seeing the
required quota and soundness profile, before any history is drawn. -/
theorem mi_achievable (hd : δ < 1) (hε : 0 ≤ ε) (hk : 0 < k)
    (ht : 32 * (k:ℝ) ≤ room δ β.val * T) (hi : 132 * ε * k ≤ room δ β.val ^ 2) :
    Works (fun _ => miLaw ε) α β.val T k δ := by
  let q := room δ β.val
  have hkr := Nat.cast_pos (α:=ℝ) |>.mpr hk
  have hq : 0 < q := pos_of_mul_pos_left (lt_of_lt_of_le (by positivity) ht) (by positivity)
  have hq1 : q ≤ 1 := (room_mem hd β.hi).2
  let n := ⌈32 * (k:ℝ) / q⌉₊
  have hnT : n ≤ T := Nat.ceil_le.mpr ((div_le_iff₀ hq).mpr (by unfold q; linarith))
  have hkn : 32 * (k:ℝ) ≤ n * q := (div_le_iff₀ hq).mp (Nat.le_ceil _)
  have hkn' : k ≤ n := by
    apply Nat.cast_le (α:=ℝ) |>.mp
    linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) n) hq1]
  have hn : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hkn'
  have hsize : (n:ℝ) * q ≤ 33 * k := by
    have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
      (by positivity : 0 ≤ 32 * (k:ℝ) / q)).le hq.le
    rw [add_mul, div_mul_cancel₀ _ hq.ne'] at h
    change (n:ℝ) * q ≤ _ at h
    linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
  have hinf : 2 * ε * n ≤ q/2 := by
    apply le_of_mul_le_mul_right _ hq
    change 132 * ε * k ≤ q^2 at hi
    linarith [mul_le_mul_of_nonneg_left hsize hε]
  have hcnt : 16 * (k:ℝ) / n ≤ q/2 := (div_le_iff₀ hn).mpr (by linarith)
  have hz : Works (fun _ => miLaw ε) α 0 n k q := by
    exact ⟨_,schedule_hard .no α hkn',viable (fun _ => mi_blind hε) _,fun u hu => (information_uniform hε hkn' u hu).trans (by linarith)⟩
  obtain ⟨x,hx,hs⟩ := extend_zero (mi_blind hε) hq.le hnT hz
  exact ⟨x,hx,hs.1, fun u hu => (risk_le_tilt β.lo _ _).trans
    ((tilt_mono β.hi (hs.2 u hu)).trans ((tilt_budget hd β.hi hq).mpr le_rfl))⟩

/-- At a small prior, a feasible pair pays exactly the outstanding linear
potential plus a nonnegative increment. The false alert rate tracks the prior. -/
private theorem mi_move (p : Coin) (hs : 0 < s) (hs1 : s ≤ 1)
    (hg : 0 < γ) (hw : 0 < w) (hp : p.val < w) (hw1 : w ≤ 1-s)
    (hi : 8 * γ * w ≤ ε * s^2) (he : 0 ≤ ε) :
    ∃ a b : Coin, miLaw ε p.val a.val b.val ∧ w ≤ p.avg (a.avg 1 (w-γ)) (b.avg 0 w) := by
  let x := γ / (γ+s/2)
  have hx : 0 < x := by unfold x; positivity
  have hx1 : x ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
  let a : Coin := ⟨x,hx.le,hx1⟩
  have ha : 0 < a.val := hx
  have haeq : a.val * (γ + s/2) = γ := div_mul_cancel₀ _ (by positivity)
  let y := p.val * (a.val * s/2) / w
  have hy : 0 ≤ y := div_nonneg (mul_nonneg p.lo (by positivity)) hw.le
  have hy' : y ≤ a.val / 2 := by
    rw [show y = p.val * (a.val*s/2)/w from rfl,div_le_iff₀ hw]
    linarith [mul_le_mul_of_nonneg_right (mul_le_of_le_one_right p.lo hs1) ha.le,
      mul_le_mul_of_nonneg_right hp.le ha.le]
  let b : Coin := ⟨y,hy,by linarith [a.hi]⟩
  have hbeq : b.val * w = p.val * (a.val * s/2) := div_mul_cancel₀ _ hw.ne'
  have hb : b.val ≤ a.val/2 := hy'
  refine ⟨a,b,?_,?_⟩
  · rcases p.lo.eq_or_lt with h0 | h0
    · simp [miLaw,mutualInfo,← h0,he]
    have hb0 : 0 < b.val := div_pos (mul_pos h0 (by positivity)) hw
    refine (mi_upper p.mem a.mem ⟨hb0,by linarith [a.hi]⟩).trans ?_
    rw [div_le_iff₀ (mul_pos hb0 (by linarith [a.hi] : 0 < 1 - b.val))]
    have hb2 : b.val/2 ≤ b.val * (1-b.val) := by
      linarith [mul_le_mul_of_nonneg_left (show b.val ≤ 1/2 by linarith [a.hi]) hb0.le]
    have h₁ : p.val * (a.val-b.val)^2 ≤ p.val * a.val^2 := by
      apply mul_le_mul_of_nonneg_left _ p.lo
      exact (sq_le_sq₀ (by linarith) ha.le).mpr (sub_le_self _ b.lo)
    have h₂ : 4 * a.val * w ≤ ε * s := by
      apply le_of_mul_le_mul_right _ hs
      linarith [mul_le_mul_of_nonneg_right (show a.val*s/2 ≤ γ by linarith [mul_nonneg ha.le hg.le]) hw.le]
    refine h₁.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hb2 he))
    apply le_of_mul_le_mul_right _ hw
    linarith [congrArg (fun z => ε*z) hbeq, mul_le_mul_of_nonneg_left h₂ (mul_nonneg p.lo ha.le)]
  · unfold Coin.avg
    linarith [mul_le_mul_of_nonneg_left hw1 (mul_nonneg p.lo ha.le),
      congrArg (fun z => p.val*z) haeq, mul_nonneg p.lo (mul_nonneg b.lo hw.le)]


private theorem mi_attack (hs : 0 < s) (hs1 : s ≤ 1) (hg : 0 < γ) (he : 0 ≤ ε)
    {x : Policy T} (h : Hard α x k) (hw : γ * k ≤ 1-s)
    (hi : 8 * γ * (γ * k) ≤ ε * s^2) :
    ∃ u, Legal (fun _ => miLaw ε) x u ∧ γ * k ≤ risk α 0 x u := by
  induction x generalizing k with
  | done => exact ⟨.done,trivial,by rw [show k = 0 from h,Nat.cast_zero,mul_zero]; exact le_rfl⟩
  | @step t p x y z ix iy iz =>
    have hl := mi_blind he
    by_cases hp : γ * k ≤ p.val
    · refine ⟨_,legal_blind (K:=fun _ => miLaw ε) (fun _ => hl) .yes _,?_⟩
      simpa [repeatTest,risk_step,Coin.avg] using hp
    have hp' := lt_of_not_ge hp
    have hp1 : p.val < 1 := by linarith
    have hw0 := p.lo.trans_lt hp'
    have hk : 1 ≤ k := Nat.cast_pos (α:=ℝ) |>.mp (pos_of_mul_pos_right hw0 hg.le)
    obtain ⟨a,b,hab,hm⟩ := mi_move p hs hs1 hg hw0 hp' hw hi he
    rw [Hard] at h
    obtain ⟨u,hu,hx⟩ : ∃ u, Legal (fun _ => miLaw ε) x u ∧
        (0 < p.val → γ*k-γ ≤ risk α 0 x u) := by
      by_cases h₀ : 0 < p.val
      · have hle := mul_le_mul_of_nonneg_left (show (↑(k-1):ℝ) ≤ k by exact_mod_cast Nat.sub_le k 1) hg.le
        obtain ⟨u,hu,hr⟩ := ix (h.1 h₀) (hle.trans hw)
          ((mul_le_mul_of_nonneg_left hle (by positivity : 0 ≤ 8*γ)).trans hi)
        rw [Nat.cast_sub hk,Nat.cast_one] at hr
        exact ⟨u,hu,fun _ => by linarith⟩
      exact ⟨_,legal_blind (K:=fun _ => miLaw ε) (fun _ => hl) .no _,fun h => (h₀ h).elim⟩
    obtain ⟨v,hv,hy⟩ : ∃ v, Legal (fun _ => miLaw ε) y v ∧
        (α.val < 1 → γ*k ≤ risk α 0 y v) := by
      by_cases h₀ : α.val < 1
      · obtain ⟨v,hv,hr⟩ := iy (h.2.1 hp1 h₀) hw hi
        exact ⟨v,hv,fun _ => hr⟩
      exact ⟨_,legal_blind (K:=fun _ => miLaw ε) (fun _ => hl) .no _,fun h => (h₀ h).elim⟩
    obtain ⟨w,hw',hz⟩ : ∃ w, Legal (fun _ => miLaw ε) z w ∧
        (0 < α.val → γ*k ≤ risk α 0 z w) := by
      by_cases h₀ : 0 < α.val
      · obtain ⟨w,hl',hr⟩ := iz (h.2.2 hp1 h₀) hw hi
        exact ⟨w,hl',fun _ => hr⟩
      exact ⟨_,legal_blind (K:=fun _ => miLaw ε) (fun _ => hl) .no _,fun h => (h₀ h).elim⟩
    refine ⟨.step a b u v w,⟨hab,hu,hv,hw'⟩,?_⟩
    rw [risk_step]
    exact hm.trans (p.avg_le (fun h₀ => a.mono le_rfl (hx h₀))
      (fun _ => b.mono le_rfl (by simpa using α.avg_le hz hy)))

/-- Safe positive deployments must survive both a blind stop and a strategy
repriced at the current public prior. -/
theorem mi_necessary (hd0 : 0 ≤ δ) (hd : δ < 1) (hε : 0 ≤ ε)
    {x : Policy T} (h : Hard α x k) (hs : Safe (fun _ => miLaw ε) α β.val x δ) :
    (k:ℝ) ≤ room δ β.val * T ∧ ε * margin δ ^ 2 * k ≤ 8 * room δ β.val ^ 2 := by
  let q := room δ β.val
  have hq : 0 ≤ q := (room_mem hd β.hi).1
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp only [Nat.cast_zero, mul_zero]; exact ⟨mul_nonneg hq (by positivity),by positivity⟩
  have ht := hk.trans_le (hard_le h)
  have hK : ∀ _ : History, Blind (miLaw ε) := fun _ => mi_blind hε
  have hbound : ∀ u, Legal (fun _ => miLaw ε) x u → risk α 0 x u ≤ q := by
    intro u hu
    have hf := (tilt_le_finish (α:=α) β.hi ht x u).trans (hs.2 _ (legal_finish hK hu))
    rcases (risk_mem (α:=α) ⟨le_rfl,zero_le_one⟩ x u).1.eq_or_lt with h'|h'
    · exact h'.ge.trans hq
    exact (tilt_budget hd β.hi h').mp hf
  constructor
  · obtain ⟨u,hu,hr⟩ := schedule_converse (K:=fun _ => miLaw ε) (ρ:=.no) hK
      (fun l p hp => hK l p hp 0 Coin.no.mem) h
    rw [mass_no,mass_no] at hr
    exact hr.trans (mul_le_mul_of_nonneg_right (hbound u hu) (by positivity))
  · by_contra! hh
    let s := margin δ
    have hs0 : 0 < s := by unfold s margin; linarith
    have hs1 : s ≤ 1 := by unfold s margin; linarith
    have hq' : q < 1-s := by unfold q s margin; linarith [room_le hd0 hd β]
    let w := min (1-s) (Real.sqrt (ε*s^2*k/8))
    have hw : q < w := lt_min hq' ((Real.lt_sqrt hq).mpr (by unfold q s; linarith))
    have hkr := Nat.cast_pos (α:=ℝ) |>.mpr hk
    have hw0 := hq.trans_lt hw
    have hw2 := (sq_le_sq₀ hw0.le (Real.sqrt_nonneg _)).mpr (show w ≤ Real.sqrt (ε*s^2*k/8) from min_le_right _ _)
    rw [Real.sq_sqrt (by positivity)] at hw2
    let γ := w / k
    have hg : 0 < γ := div_pos hw0 hkr
    have hid : γ * k = w := div_mul_cancel₀ _ hkr.ne'
    have hi : 8 * γ * (γ * k) ≤ ε * s^2 := by
      apply le_of_mul_le_mul_right _ hkr
      rw [show 8 * γ * (γ * k) * k = 8 * (γ * k)^2 by ring, hid]
      linarith
    obtain ⟨u,hu,hr⟩ := mi_attack hs0 hs1 hg hε h (hid.le.trans (min_le_left _ _)) hi
    exact hw.not_ge (hid.ge.trans (hr.trans (hbound u hu)))

/-- Uniform joint order, including the lattice transition to zero. `ε=0`
leaves the second constraint vacuous. -/
theorem mi_sandwich (hd0 : 0 ≤ δ) (hd : δ < 1) (hε : 0 ≤ ε) (α β : Coin) (T : ℕ) :
    let M := quota (fun _ => miLaw ε) α β.val T δ
    let q := room δ β.val
    ((M:ℝ) ≤ q*T ∧ ε * margin δ ^ 2 * M ≤ 8*q^2) ∧
    (q*T < 32*((M:ℝ)+1) ∨ q^2 < 132*ε*((M:ℝ)+1)) := by
  intro M q
  constructor
  · rcases Nat.eq_zero_or_pos M with h|h
    · simp only [h,Nat.cast_zero,mul_zero]
      exact ⟨mul_nonneg (room_mem hd β.hi).1 (by positivity),by positivity⟩
    obtain ⟨x,hx,hs⟩ := quota_works h
    exact mi_necessary hd0 hd hε hx hs
  · by_contra! h
    have hw := mi_achievable (α:=α) (β:=β) hd hε (Nat.succ_pos M)
      (by simpa [q] using h.1) (by simpa [q] using h.2)
    exact Nat.not_succ_le_self M (works_le_quota hw)

end Oversight
