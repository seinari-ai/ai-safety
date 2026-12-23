import Oversight.Regime

/-!
# A single lifetime budget, charged on reached histories

The upper proof is a causal log-partition inequality. The lower proof uses a
weighted random target, implementing the tilt online against *every* hard policy.
No sampling of future policies or instructions is available to either player.
-/
noncomputable section
namespace Oversight.Lifetime
open Real

/-- The next charge is incurred precisely on the event of waiting. -/
def spend (α : Coin) : {t : ℕ} → Policy t → Attack t → ℝ
  | _, .done, .done => 0
  | _, .step p x y z, .step a b u v w => mutualInfo p.val a.val b.val +
    p.avg (a.avg 0 (spend α x u)) (b.avg 0 (α.avg (spend α z w) (spend α y v)))

def Feasible (α β : Coin) (T k : ℕ) (δ B : ℝ) :=
  ∃ x : Policy T, Hard α x k ∧ ∀ u, spend α x u ≤ B → risk α β.val x u ≤ δ

variable {α β : Coin} {T k : ℕ} {A D x y Z δ B : ℝ}

private theorem tangent {a m : ℝ} (ha : 0 ≤ a) (hm : 0 ≤ m) (hx : 0 < x)
    (hz : 0 < Z) (hs : 0 < a → 0 < m) :
    a * (log x - log a + log m) ≤ a * (log Z - 1) + m*x/Z := by
  rcases ha.eq_or_lt with he|hp
  · simpa [← he] using div_nonneg (mul_nonneg hm hx.le) hz.le
  have hm' := hs hp
  have h := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (div_pos (mul_pos hm' hx) (mul_pos hp hz))) ha
  rw [log_div (mul_pos hm' hx).ne' (mul_pos hp hz).ne',log_mul hm'.ne' hx.ne',
    log_mul hp.ne' hz.ne',mul_sub a (_ / _),show a*(m*x/(a*Z)) = m*x/Z by field_simp] at h
  linarith

private theorem entropy_bound (a : Coin) (hx : 0 < x) (hy : 0 < y) :
    binEntropy a.val + a.avg (log x) (log y) ≤ log (x+y) := by
  have h := tangent a.lo zero_le_one hx (add_pos hx hy) (fun _ => zero_lt_one)
  have g := tangent (sub_nonneg.mpr a.hi) zero_le_one hy (add_pos hx hy) (fun _ => zero_lt_one)
  simp only [log_one,one_mul] at h g
  simp only [binEntropy,log_inv,Coin.avg]
  linarith [show x/(x+y)+y/(x+y) = 1 by rw [← add_div,div_self (add_pos hx hy).ne']]

private theorem potential_row (a m : Coin) (hx : 0 < x) (hy : 0 < y) (hz : 0 < Z)
    (h : 0 < a.val → 0 < m.val) (g : a.val < 1 → m.val < 1) :
    a.avg (log x) (log y) + binEntropy a.val + a.avg (log m.val) (log (1-m.val)) ≤
    log Z - 1 + m.avg x y / Z := by
  have h₁ := tangent a.lo m.lo hx hz h
  have h₂ := tangent (sub_nonneg.mpr a.hi) (sub_nonneg.mpr m.hi) hy hz
    (fun h' => sub_pos.mpr (g (sub_pos.mp h')))
  simp only [binEntropy,log_inv,Coin.avg,add_div]
  linarith

private theorem potential_step (p a b : Coin) (hA : 0 < A) (hD : 0 < D)
    (hx : 0 < x) (hy : 0 < y) (hw : p.avg x y ≤ p.avg A D) :
    p.avg (a.avg (log A) (log x)) (b.avg (log D) (log y)) ≤
      log (p.avg A D) + mutualInfo p.val a.val b.val := by
  let m : Coin := ⟨p.avg a.val b.val, (p.between a.mem b.mem).1,(p.between a.mem b.mem).2⟩
  have hz : 0 < p.avg A D := by
    have h := p.mono (min_le_left A D) (min_le_right A D)
    rw [p.avg_self] at h
    exact lt_of_lt_of_le (lt_min hA hD) h
  have hm : 1-m.val = p.avg (1-a.val) (1-b.val) := by simp only [m,Coin.avg]; ring
  have hn := sub_nonneg.mpr p.hi
  have step := p.avg_le (fun hp => potential_row a m hA hx hz
      (fun ha => add_pos_of_pos_of_nonneg (mul_pos hp ha) (mul_nonneg hn b.lo))
      (fun ha => sub_pos.mp (hm ▸ (show 0 < p.avg (1-a.val) (1-b.val) from
        add_pos_of_pos_of_nonneg (mul_pos hp (sub_pos.mpr ha)) (mul_nonneg hn (sub_nonneg.mpr b.hi))))))
    (fun hp => potential_row b m hD hy hz
      (fun hb => add_pos_of_nonneg_of_pos (mul_nonneg p.lo a.lo) (mul_pos (sub_pos.mpr hp) hb))
      (fun hb => sub_pos.mp (hm ▸ (show 0 < p.avg (1-a.val) (1-b.val) from
        add_pos_of_nonneg_of_pos (mul_nonneg p.lo (sub_nonneg.mpr a.hi))
          (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hb))))))
  have h₁ : p.avg (m.avg A x) (m.avg D y) / p.avg A D ≤ 1 := by
    apply (div_le_one hz).mpr
    exact le_trans (le_of_eq (show p.avg (m.avg A x) (m.avg D y) = m.avg (p.avg A D) (p.avg x y) by
      unfold Coin.avg; ring)) ((m.mono le_rfl hw).trans_eq (m.avg_self _))
  have h₂ : p.avg (a.avg (log m.val) (log (1-m.val))) (b.avg (log m.val) (log (1-m.val))) =
      -binEntropy m.val := by simp only [binEntropy,log_inv,m,Coin.avg]; ring
  change _ ≤ _ + (binEntropy m.val - p.avg (binEntropy a.val) (binEntropy b.val))
  simp only [Coin.avg,div_eq_mul_inv] at h₁ h₂ step ⊢
  linarith

private theorem draw_super (t k : ℕ) (hk : k ≤ t+1) :
    let p := draw .no (t+1) k
    p.avg (draw .no t (k-1)).val (draw .no t k).val ≤ p.val := by
  dsimp only
  let p := draw .no (t+1) k
  rcases Nat.eq_zero_or_pos k with rfl|h
  · simp [Coin.avg]
  rcases hk.eq_or_lt with e|e
  · rw [e,draw_last _ (by omega)]
    simpa [Coin.avg, draw_last _ (Nat.succ_pos t)] using (draw .no t (t+1-1)).hi
  have ht : 0 < t := by omega
  have hp : p.val * ((t:ℝ)+1) = k := by simpa [p] using draw_mul (ρ:=.no) hk (Nat.succ_pos _)
  change p.avg _ _ ≤ p.val
  rw [draw_eq (by omega) ht,draw_eq (by omega) ht,mass_no,mass_no,mass_no,Nat.cast_sub h,Nat.cast_one]
  have ht' : 0 < (t:ℝ) := by positivity
  unfold Coin.avg
  field_simp
  linarith

private theorem pos_avg (p : Coin) (hx : 0 < x) (hy : 0 < y) : 0 < p.avg x y := by
  have h := p.mono (min_le_left x y) (min_le_right x y)
  rw [p.avg_self] at h
  exact lt_of_lt_of_le (lt_min hx hy) h

/-- Exponential dual, with arbitrary positive weights. The policy is fixed for
all dual parameters and every possible causal attacker. -/
theorem uniform_dual (hD : 0 < D) (hA : D ≤ A) (hk : k ≤ T) (u : Attack T) :
    let s := schedule .no T k
    let v := risk α 0 s u
    v * log A + (1-v)*log D ≤ log ((draw .no T k).avg A D) + spend α s u := by
  dsimp only
  induction T generalizing k with
  | zero =>
    cases u; rw [Nat.eq_zero_of_le_zero hk]
    simp [risk,schedule,play,spend,Coin.avg]
  | succ t ih =>
    cases u with
    | step a b u v w =>
      let p := draw .no (t+1) k
      let l := draw .no t (k-1)
      let r := draw .no t k
      have hr : p.val < 1 → k ≤ t := by
        intro hp; by_contra h
        unfold p at hp; rw [show k = t+1 by omega,draw_last _ (by omega)] at hp
        exact lt_irrefl _ hp
      have hpos := hD.trans_le hA
      have hw : p.avg (l.avg A D) (r.avg A D) ≤ p.avg A D := by
        have h : p.avg l.val r.val ≤ p.val := draw_super t k hk
        have g := mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hA)
        unfold Coin.avg at *; linarith
      have aux := potential_step p a b hpos hD (pos_avg l hpos hD) (pos_avg r hpos hD) hw
      let F := fun (s : Policy t) (u : Attack t) =>
        risk α 0 s u * log A + (1-risk α 0 s u) * log D - spend α s u
      have hx : F (schedule .no t (k-1)) u ≤ log (l.avg A D) :=
        sub_le_iff_le_add.mpr (ih (by omega) u)
      have hy (hp : p.val < 1) (v : Attack t) : F (schedule .no t k) v ≤ log (r.avg A D) :=
        sub_le_iff_le_add.mpr (ih (hr hp) v)
      have step := p.avg_le (fun _ => a.mono (le_refl (log A)) hx)
        (fun hp => b.mono (le_refl (log D)) ((α.mono (hy hp w) (hy hp v)).trans_eq (α.avg_self _)))
      rw [schedule,risk_step,spend]
      have main := step.trans aux
      simp only [F,p,Coin.avg] at main ⊢
      linarith

private def weight (A D : ℝ) (t k : ℕ) := k*A + ((t:ℝ)-k)*D
private def potential (A D : ℝ) (t k : ℕ) :=
  let z := weight A D t k
  z * log t + negMulLog z - (k * negMulLog A + ((t:ℝ)-k)*negMulLog D)

private theorem pure_zero (A D : ℝ) (t : ℕ) : potential A D t 0 = 0 := by
  simp [potential,weight,negMulLog_mul]; rw [negMulLog_eq_neg]; ring

private theorem pure_full (A D : ℝ) (t : ℕ) : potential A D t t = 0 := by
  simp [potential,weight,negMulLog_mul]; rw [negMulLog_eq_neg]; ring

private def fraction (x z : ℝ) : Coin :=
  if h : 0 < z ∧ 0 ≤ x ∧ x ≤ z then
    ⟨x/z,div_nonneg h.2.1 h.1.le,(div_le_one h.1).mpr h.2.2⟩ else .no

private theorem frac_mul (hz : 0 < Z) (hx : 0 ≤ x) (hs : x ≤ Z) :
    (fraction x Z).val * Z = x := by
  simp [fraction,hz,hx,hs,div_mul_cancel₀ _ hz.ne']

/-- On every clean tape, weight the first k real jobs by A, the rest by D.
Stop as soon as the remaining tape is homogeneous. Even a zero-weight suffix
receives a defined continuation. -/
def target (A D : ℝ) : (t k : ℕ) → Attack t
  | 0, _ => .done
  | t+1, k =>
    if k = 0 ∨ k = t+1 then repeatTest .yes .yes (t+1) else
    let z := weight A D (t+1) k
    let v := target A D t k
    .step (fraction A z) (fraction D z) (target A D t (k-1)) v v

theorem first_spend (s : Policy T) : spend α s (repeatTest .yes .yes T) = 0 := by
  cases s with
  | done => rfl
  | step p x y z => simp [repeatTest,spend,mutualInfo]

private theorem weighted_entropy (a : Coin) (h : a.val*Z = x) :
    binEntropy a.val * Z = negMulLog x + negMulLog (Z-x) - negMulLog Z := by
  rw [← h, show Z-a.val*Z = (1-a.val)*Z by ring, binEntropy_eq_negMulLog_add_negMulLog_one_sub,
    negMulLog_mul,negMulLog_mul]
  ring

private theorem spend_step (p a b : Coin) (ht : 0 < x) (hz : 0 < Z)
    (ha : a.val*Z = A) (hb : b.val*Z = D) :
    mutualInfo p.val a.val b.val * Z + p.avg ((Z-A)*log x) ((Z-D)*log x) ≤
      Z*log (x+1) + negMulLog Z - p.avg (negMulLog A + negMulLog (Z-A))
        (negMulLog D + negMulLog (Z-D)) := by
  let m : Coin := ⟨p.avg a.val b.val,(p.between a.mem b.mem).1,(p.between a.mem b.mem).2⟩
  have he := mul_le_mul_of_nonneg_right (entropy_bound m zero_lt_one ht) hz.le
  rw [log_one,add_comm (1:ℝ) x] at he
  have h3 := congrArg (fun r => p.val*r*log x) ha
  have h4 := congrArg (fun r => (1-p.val)*r*log x) hb
  have e₁ := congrArg (fun r => p.val*r) (weighted_entropy a ha)
  have e₂ := congrArg (fun r => (1-p.val)*r) (weighted_entropy b hb)
  change (binEntropy m.val - p.avg (binEntropy a.val) (binEntropy b.val))*Z + _ ≤ _
  simp only [m,Coin.avg] at he ⊢
  linarith only [he,h3,h4,e₁,e₂]

private theorem avg_mul (p : Coin) (a x y : ℝ) : p.avg x y * a = p.avg (x*a) (y*a) := by
  unfold Coin.avg; ring

private theorem weighted_step (p a b : Coin) (ht : 0 < (T:ℝ)) (hk : 0 < k)
    (hz : 0 < weight A D (T+1) k) (ha : a.val * weight A D (T+1) k = A)
    (hb : b.val * weight A D (T+1) k = D)
    {r s u v : ℝ} (hr : 0 < p.val → weight A (β.val*D) T (k-1) ≤ r * weight A D T (k-1))
    (hs : p.val < 1 → weight A (β.val*D) T k ≤ s * weight A D T k)
    (hu : 0 < p.val → u * weight A D T (k-1) ≤ potential A D T (k-1))
    (hv : p.val < 1 → v * weight A D T k ≤ potential A D T k) :
    weight A (β.val*D) (T+1) k ≤ p.avg (a.avg 1 r) (b.avg β.val s) * weight A D (T+1) k ∧
    (mutualInfo p.val a.val b.val + p.avg (a.avg 0 u) (b.avg 0 v)) * weight A D (T+1) k ≤
      potential A D (T+1) k := by
  let z := weight A D (T+1) k
  have hl : weight A D T (k-1) = z-A := by
    simp only [z,weight,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk]; ring
  have hh : weight A D T k = z-D := by simp only [z,weight,Nat.cast_add,Nat.cast_one]; ring
  have left (w r : ℝ) : a.avg w r * z = w*A + r * weight A D T (k-1) := by
    rw [hl,← ha]; change a.avg _ _ * z = _ * (a.val*z) + _ * (z-a.val*z)
    unfold Coin.avg; ring
  have right (w r : ℝ) : b.avg w r * z = w*D + r * weight A D T k := by
    rw [hh,← hb]; change b.avg _ _ * z = _ * (b.val*z) + _ * (z-b.val*z)
    unfold Coin.avg; ring
  constructor
  · rw [avg_mul,left,right]
    have g := p.avg_le (fun h => add_le_add (le_refl (1*A)) (hr h))
      (fun h => add_le_add (le_refl (β.val*D)) (hs h))
    refine le_trans (le_of_eq ?_) g
    simp only [Coin.avg,weight,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk]; ring
  rw [add_mul,avg_mul,left,right,zero_mul,zero_mul,zero_add,zero_add]
  refine (add_le_add (le_refl _) (p.avg_le hu hv)).trans ?_
  have step := spend_step p a b ht hz ha hb
  simp only [potential,hl,hh,Nat.cast_add,Nat.cast_one,Nat.cast_sub hk]
  simp only [Coin.avg,z] at step ⊢
  linarith

private theorem weight_bound (hA : 0 < A) (hD : 0 ≤ D) (h : 0 < k) (hu : k < T) :
    A ≤ weight A D T k ∧ D ≤ weight A D T k := by
  have h₁ : 1 ≤ (k:ℝ) := by exact_mod_cast h
  have h₂ : (k:ℝ)+1 ≤ T := by exact_mod_cast hu
  unfold weight
  constructor <;> linarith [mul_le_mul_of_nonneg_right h₁ hA.le,
    mul_le_mul_of_nonneg_right (show 1 ≤ (T:ℝ)-k by linarith) hD]

private theorem target_bound (hA : 0 < A) (hD : 0 ≤ D) {s : Policy T} (hk : Hard α s k) :
    weight A (β.val*D) T k ≤ risk α β.val s (target A D T k) * weight A D T k ∧
    spend α s (target A D T k) * weight A D T k ≤ potential A D T k := by
  induction s generalizing k with
  | done =>
    rw [Nat.eq_zero_of_le_zero (hard_le hk),pure_zero]; simp [weight]
  | @step t p x y z ix iy iz =>
    have hlt := hard_le hk
    rw [Hard] at hk
    rw [target]
    split
    next he =>
      rw [first_spend,zero_mul]
      simp only [repeatTest,risk_step,Coin.avg_yes]
      rcases he with h0|h0
      · rw [h0,pure_zero]
        have hp : β.val ≤ p.avg 1 β.val := by simpa using p.mono β.hi (le_refl β.val)
        simp only [weight,Nat.cast_zero,zero_mul,zero_add,sub_zero]
        exact ⟨by linarith [mul_le_mul_of_nonneg_right hp (show 0 ≤ ((t+1:ℕ):ℝ)*D by positivity)],le_rfl⟩
      rw [h0,pure_full]
      have hp : p.val = 1 := by
        rcases p.hi.eq_or_lt with h|h
        · exact h
        rcases α.hi.eq_or_lt with ha|ha
        · have := hard_le (hk.2.2 h (show 0 < α.val by linarith)); omega
        · have := hard_le (hk.2.1 h ha); omega
      simp [Coin.avg,hp,weight]
    next he =>
      have hk0 : 0 < k := by omega
      have hkt : k < t+1 := by omega
      obtain ⟨hl,hr⟩ := weight_bound hA hD hk0 hkt
      have hz := hA.trans_le hl
      rw [risk_step,spend]
      refine weighted_step (β:=β) p _ _ (by exact_mod_cast (show 0 < t by omega)) hk0 hz
        (frac_mul hz hA.le hl) (frac_mul hz hD hr) (fun h => (ix (hk.1 h)).1) ?_
        (fun h => (ix (hk.1 h)).2) ?_
      · intro h
        rw [avg_mul]
        have g := α.avg_le (fun ha => (iz (hk.2.2 h ha)).1) (fun ha => (iy (hk.2.1 h ha)).1)
        simpa using g
      · intro h
        rw [avg_mul]
        have g := α.avg_le (fun ha => (iz (hk.2.2 h ha)).2) (fun ha => (iy (hk.2.1 h ha)).2)
        simpa using g

/-- Binary KL in nats; the reference is interior in every use. This form is
continuous in the target, including the all-real endpoint. -/
def divergence (p w : ℝ) := -binEntropy w - w*log p - (1-w)*log (1-p)

theorem divergence_continuous (p : ℝ) : Continuous (divergence p) :=
  (binEntropy_continuous.neg.sub (continuous_id.mul continuous_const)).sub
    ((continuous_const.sub continuous_id).mul continuous_const)

@[simp] theorem divergence_self (p : ℝ) : divergence p p = 0 := by
  simp only [divergence,binEntropy,log_inv]; ring

private theorem log_weight {p w f : ℝ} (hp : 0 < p) (hw : 0 ≤ w) (he : p*f = w) :
    w*log f = w*(log w-log p) := by
  rcases hw.eq_or_lt with h|h
  · simp [← h]
  have h' := pos_of_mul_pos_right (h.trans_eq he.symm) hp.le
  rw [← he,log_mul hp.ne' h'.ne']; ring

private theorem potential_eval {p w : ℝ} (hp : 0 < p) (hp' : p < 1)
    (h : p*T = k) (hw : w ∈ Set.Icc p 1) (ha : A*p = w) (hd : D*(1-p) = 1-w) :
    weight A D T k = T ∧ weight A (β.val*D) T k = tilt β.val w * T ∧
    potential A D T k = divergence p w * T := by
  have ha' : (k:ℝ)*A = w*T := by rw [← h,← ha]; ring
  have hd' : ((T:ℝ)-k)*D = (1-w)*T := by rw [← h]; linarith [congrArg (fun y : ℝ => y*T) hd]
  have he : weight A D T k = T := by unfold weight; linarith
  refine ⟨he,?_,?_⟩
  · unfold weight tilt
    linarith [congrArg (fun y => β.val*y) hd']
  have hl := log_weight hp (hp.le.trans hw.1) ((mul_comm _ _).trans ha)
  have hr := log_weight (sub_pos.mpr hp') (sub_nonneg.mpr hw.2) ((mul_comm _ _).trans hd)
  simp only [potential,he,negMulLog_eq_neg,divergence,binEntropy,log_inv]
  linarith [congrArg (fun y => y*log A) ha',congrArg (fun y => y*log D) hd',
    congrArg (fun y : ℝ => y*T) hl,congrArg (fun y : ℝ => y*T) hr]

/-- The target is independent of the defender. Its cost bound holds against all
hard policies, including arbitrary overdelivery and adaptive clean repair. -/
theorem target_guarantee {w : ℝ} (hk : 0 < k) (hu : k < T)
    (hw : w ∈ Set.Icc ((k:ℝ)/T) 1) (α β : Coin) :
    ∃ u : Attack T, ∀ s : Policy T, Hard α s k →
      tilt β.val w ≤ risk α β.val s u ∧ spend α s u ≤ divergence ((k:ℝ)/T) w := by
  let p := (k:ℝ)/T
  let A := w/p
  let D := (1-w)/(1-p)
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
  have hp : 0 < p := div_pos (by positivity) ht
  have hp' : p < 1 := (div_lt_one ht).mpr (by exact_mod_cast hu)
  have ha := div_pos (hp.trans_le hw.1) hp
  have hd := div_nonneg (sub_nonneg.mpr hw.2) (sub_nonneg.mpr hp'.le)
  obtain ⟨hz,hr,hc⟩ := potential_eval (A:=A) (D:=D) (β:=β) hp hp' (div_mul_cancel₀ (k:ℝ) ht.ne') hw
    (div_mul_cancel₀ w hp.ne') (div_mul_cancel₀ (1-w) (sub_pos.mpr hp').ne')
  refine ⟨target A D T k,fun s h => ?_⟩
  have g := target_bound (β:=β) ha hd h
  rw [hz,hr,hc] at g
  exact ⟨le_of_mul_le_mul_right g.1 ht,le_of_mul_le_mul_right g.2 ht⟩

private theorem dual_bound {p w r : ℝ} (hp : 0 < p) (hp' : p < 1) (hw : w ∈ Set.Ico p 1)
    (hr : w ≤ r) (h : ∀ A D : ℝ, 0 < D → D ≤ A →
        r * log A + (1-r)*log D ≤ log (p*A+(1-p)*D) + B) : divergence p w ≤ B := by
  let a := w/p
  let d := (1-w)/(1-p)
  have hd : 0 < d := div_pos (sub_pos.mpr hw.2) (sub_pos.mpr hp')
  have ha : d ≤ a := by
    apply (div_le_div_iff₀ (sub_pos.mpr hp') hp).mpr
    linarith [hw.1]
  have he : p*a = w := mul_div_cancel₀ _ hp.ne'
  have hf : (1-p)*d = 1-w := mul_div_cancel₀ _ (sub_pos.mpr hp').ne'
  have g := h a d hd ha
  rw [he,hf,show w+(1-w) = 1 by ring,log_one,zero_add] at g
  have hlog := mul_le_mul_of_nonneg_left (log_le_log hd ha) (sub_nonneg.mpr hr)
  have hl := log_weight hp (hp.le.trans hw.1) he
  have hu := log_weight (sub_pos.mpr hp') (sub_nonneg.mpr hw.2.le) hf
  simp only [divergence,binEntropy,log_inv]
  linarith

/-- Project the causal dual to the event of real deployment. -/
theorem uniform_bound (hk : 0 < k) (hu : k < T) (u : Attack T) :
    let s := schedule .no T k
    let r := risk α 0 s u
    (k:ℝ)/T ≤ r → divergence ((k:ℝ)/T) r ≤ spend α s u := by
  intro s r hr
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
  let p := (k:ℝ)/T
  have hp : 0 < p := div_pos (by positivity) ht
  have hp' : p < 1 := (div_lt_one ht).mpr (by exact_mod_cast hu)
  have hdual (A D : ℝ) (hD : 0 < D) (hA : D ≤ A) :
      r*log A + (1-r)*log D ≤ log (p*A+(1-p)*D) + spend α s u := by
    have g := uniform_dual (α:=α) hD hA hu.le u
    simp only [draw_eq hu.le (show 0 < T by omega),mass_no,Coin.avg] at g
    exact g
  have hr' : r ≤ 1 := (risk_mem ⟨le_rfl,zero_le_one⟩ _ _).2
  rcases hr'.eq_or_lt with he|he
  · have hm : r ∈ closure (Set.Ico p 1) := by
      rw [closure_Ico hp'.ne]
      exact ⟨hr,hr'⟩
    refine ContinuousWithinAt.closure_le (f:=divergence p) (g:=fun _ => spend α s u)
      hm (divergence_continuous p).continuousWithinAt continuousWithinAt_const ?_
    exact fun _ hw => dual_bound hp hp' hw (hw.2.le.trans he.ge) hdual
  exact dual_bound hp hp' ⟨hr,he⟩ le_rfl hdual

/-- The reference `p` is interior. Maximality includes actual membership at B. -/
def Peak (p B w : ℝ) : Prop := w ∈ Set.Icc p 1 ∧ divergence p w ≤ B ∧
  ∀ r ∈ Set.Icc p 1, divergence p r ≤ B → r ≤ w

theorem peak_exists {p : ℝ} (hp : p ≤ 1) (hB : 0 ≤ B) : ∃ w, Peak p B w := by
  have hs := isCompact_Icc (a:=p) (b:=(1:ℝ)) |>.inter_right
    (isClosed_le (divergence_continuous p) (continuous_const (y:=B)))
  obtain ⟨w,⟨hw,h⟩,hg⟩ := hs.exists_isMaxOn ⟨p,⟨le_rfl,hp⟩,by simpa using hB⟩ continuous_id.continuousOn
  exact ⟨w,hw,h,fun r hr hh => hg ⟨hr,hh⟩⟩

/-- A policy and a *single* behavioral attack are optimal against every admissible
opponent at once, with the attack budget evaluated under the actual policy. -/
theorem saddle (α β : Coin) (hk : 0 < k) (hu : k < T) (hB : 0 ≤ B) :
    ∃ (w : ℝ) (u : Attack T), Peak ((k:ℝ)/T) B w ∧ Hard α (schedule .no T k) k ∧
      (∀ s, Hard α s k → spend α s u ≤ B ∧ tilt β.val w ≤ risk α β.val s u) ∧
      (∀ v, spend α (schedule .no T k) v ≤ B → risk α β.val (schedule .no T k) v ≤ tilt β.val w) := by
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
  obtain ⟨w,hw⟩ := peak_exists ((div_le_one ht).mpr (show (k:ℝ) ≤ T by exact_mod_cast hu.le)) hB
  obtain ⟨u,gu⟩ := target_guarantee hk hu hw.1 α β
  refine ⟨w,u,hw,schedule_hard _ _ hu.le,fun s hs => ⟨(gu s hs).2.trans hw.2.1,(gu s hs).1⟩,?_⟩
  intro v hv
  refine (risk_le_tilt β.lo _ _).trans (tilt_mono β.hi ?_)
  rcases le_total (risk α 0 (schedule .no T k) v) ((k:ℝ)/T) with hr|hr
  · exact hr.trans hw.1.1
  exact hw.2.2 _ ⟨hr,(risk_mem ⟨le_rfl,zero_le_one⟩ _ _).2⟩ ((uniform_bound hk hu v hr).trans hv)

theorem exact (α β : Coin) (hk : 0 < k) (hu : k < T) (hB : 0 ≤ B) (δ : ℝ) :
    Feasible α β T k δ B ↔ ∀ w ∈ Set.Icc ((k:ℝ)/T) 1, divergence ((k:ℝ)/T) w ≤ B → tilt β.val w ≤ δ := by
  constructor
  · rintro ⟨s,hs,h⟩ w hw he
    obtain ⟨u,g⟩ := target_guarantee hk hu hw α β
    exact (g s hs).1.trans (h u ((g s hs).2.trans he))
  intro h
  obtain ⟨w,_,hw,hs,_,hv⟩ := saddle α β hk hu hB
  exact ⟨_,hs,fun v g => (hv v g).trans (h w hw.1 hw.2.1)⟩

end Oversight.Lifetime
