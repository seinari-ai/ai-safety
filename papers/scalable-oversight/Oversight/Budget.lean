import Oversight.Lifetime

/-!
# The exact information price of a quota
The continuous scale is `q T exp(−B/q)`. A universal factor e brackets the
integer transition; the binary divergence prices it exactly, including equality.
-/
noncomputable section
namespace Oversight.Lifetime
open Real
variable {α β : Coin} {T k : ℕ} {p q w B δ : ℝ}

private theorem strict_div (hp : 0 < p) (hu : p < 1) (h : p < w) (hw : w ≤ 1) :
    0 < divergence p w := by
  have h₁ := hp.trans h
  have h₂ := sub_pos.mpr hu
  have hx := mul_lt_mul_of_pos_left
    (log_lt_sub_one_of_pos (div_pos hp h₁) ((div_lt_one h₁).mpr h).ne) h₁
  rw [log_div hp.ne' h₁.ne',mul_sub w (_ / _),mul_div_cancel₀ _ h₁.ne'] at hx
  have hy : (1-w)*(log (1-p)-log (1-w)) ≤ 1-p-(1-w) := by
    rcases hw.eq_or_lt with e|e
    · simpa [e] using h₂.le
    have h₃ := sub_pos.mpr e
    have g := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h₂ h₃)) h₃.le
    rwa [log_div h₂.ne' h₃.ne',mul_sub (1-w) (_ / _),mul_div_cancel₀ _ h₃.ne',mul_one] at g
  simp only [divergence,binEntropy,log_inv]
  linarith

private theorem rise (hp : 0 < p) (h : p ≤ q) (hu : q < w) (hw : w ≤ 1) :
    divergence p q < divergence p w := by
  have hq := hu.trans_le hw
  have hd := strict_div (hp.trans_le h) hq hu hw
  have ha := mul_le_mul_of_nonneg_left (log_le_log hp h) (sub_nonneg.mpr hu.le)
  have hb := mul_le_mul_of_nonneg_left (log_le_log (sub_pos.mpr hq) (sub_le_sub_left h 1))
    (sub_nonneg.mpr hu.le)
  simp only [divergence,binEntropy,log_inv] at hd ⊢
  linarith

private theorem endpoint (ht : 0 < T) (hB : 0 ≤ B) (hd : δ < 1) :
    ¬ Feasible α β T T δ B := by
  rintro ⟨s,hs,h⟩
  cases s with
  | done => omega
  | @step t p x y z =>
    rw [Hard] at hs
    have he : p.val = 1 := by
      rcases p.hi.eq_or_lt with h|h
      · exact h
      rcases α.hi.eq_or_lt with ha|ha
      · have := hard_le (hs.2.2 h (by linarith)); omega
      have := hard_le (hs.2.1 h ha); omega
    have g := h (repeatTest .yes .yes _) (by simp [repeatTest,spend,mutualInfo,hB])
    simp [repeatTest,risk_step,Coin.avg,he,hd.not_ge] at g

/-- Positive-quota feasibility is exactly one KL test; `q=p` costs zero. -/
theorem finite_price (hk : 0 < k) (hd : δ < 1) (hB : 0 ≤ B) :
    Feasible α β T k δ B ↔ k < T ∧ (k:ℝ)/T ≤ room δ β.val ∧
      B ≤ divergence ((k:ℝ)/T) (room δ β.val) := by
  let q := room δ β.val
  have aux (h : k < T) : 0 < (k:ℝ)/T := div_pos (by positivity) (by exact_mod_cast hk.trans h)
  have hu : q < 1 := by
    unfold q room; apply max_lt zero_lt_one
    rcases β.hi.eq_or_lt with he|he
    · simp [he]
    exact (div_lt_one (sub_pos.mpr he)).mpr (by linarith)
  constructor
  · intro f
    have hkT : k < T := (hard_le f.choose_spec.1).lt_of_ne (fun e => by
      subst T; exact endpoint hk hB hd f)
    have g := (exact α β hk hkT hB δ).mp f
    have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (hk.trans hkT)
    have hp := aux hkT
    have hpq := (tilt_budget hd β.hi hp).mp (g _ ⟨le_rfl,(div_le_one ht).mpr
      (by exact_mod_cast hkT.le)⟩ (by simpa using hB))
    refine ⟨hkT,hpq,?_⟩
    have hmem : q ∈ closure (Set.Ioc q 1) := by rw [closure_Ioc hu.ne]; exact ⟨le_rfl,hu.le⟩
    refine ContinuousWithinAt.closure_le (f:=fun _ => B) (g:=divergence ((k:ℝ)/T))
      hmem continuousWithinAt_const (divergence_continuous _).continuousWithinAt ?_
    intro w hw
    refine le_of_not_ge (fun h => hw.1.not_ge ?_)
    exact (tilt_budget hd β.hi (hp.trans_le (hpq.trans hw.1.le))).mp (g w ⟨hpq.trans hw.1.le,hw.2⟩ h)
  rintro ⟨hkT,hpq,he⟩
  apply (exact α β hk hkT hB δ).mpr
  intro w hw hc
  apply (tilt_budget hd β.hi ((aux hkT).trans_le hw.1)).mpr
  exact le_of_not_gt fun h => (rise (aux hkT) hpq h hw.2).not_ge (hc.trans he)

private theorem div_log_bound (hp : 0 < p) (h : p ≤ q) (hu : q < 1) :
    q*log (q/p)-q ≤ divergence p q ∧ divergence p q ≤ q*log (q/p) := by
  have hq := hp.trans_le h
  have hx := sub_pos.mpr hu
  have hy := sub_pos.mpr (h.trans_lt hu)
  have h1 := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',mul_sub (1-q) (_ / _),mul_div_cancel₀ _ hx.ne'] at h1
  have h2 := mul_le_mul_of_nonneg_left (log_le_log hx (sub_le_sub_left h 1)) hx.le
  simp only [divergence,binEntropy,log_inv,log_div hq.ne' hp.ne']
  constructor <;> linarith

/-- Defined at q=0 by multiplication, with value zero. -/
def scale (q B : ℝ) (T : ℕ) := q * exp (-(B/q)) * T

private theorem exp_rearrange (hp : 0 < p) (hq : 0 < q) :
    B ≤ q*log (q/p) ↔ p ≤ q*exp (-(B/q)) := by
  rw [← div_le_iff₀' hq,le_log_iff_exp_le (div_pos hq hp),le_div_iff₀ hp,
    exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),mul_comm]

/-- Necessary bound with sharp exponent. -/
theorem necessary (hd0 : 0 ≤ δ) (hd : δ < 1) (hB : 0 ≤ B) (h : Feasible α β T k δ B) :
    (k:ℝ) ≤ scale (room δ β.val) B T := by
  rcases Nat.eq_zero_or_pos k with rfl|hk
  · simp only [scale,Nat.cast_zero]
    exact mul_nonneg (mul_nonneg (room_mem hd β.hi).1 (exp_pos _).le) (by positivity)
  obtain ⟨hkT,hp,hc⟩ := (finite_price hk hd hB).mp h
  have ht : 0 < (T:ℝ) := Nat.cast_pos.mpr (hk.trans hkT)
  have hp' : 0 < (k:ℝ)/T := div_pos (by positivity) ht
  have hq := hp'.trans_le hp
  exact (div_le_iff₀ ht).mp ((exp_rearrange hp' hq).mp
    (hc.trans (div_log_bound hp' hp ((room_le hd0 hd β).trans_lt hd)).2))

/-- Constructive sufficient bound, within e at every positive integer. -/
theorem sufficient (hd0 : 0 ≤ δ) (hd : δ < 1) (hB : 0 ≤ B) (hk : 0 < k)
    (h : (k:ℝ) ≤ scale (room δ β.val) B T / exp 1) : Feasible α β T k δ B := by
  let q := room δ β.val
  have hu : q < 1 := (room_le hd0 hd β).trans_lt hd
  have hq0 : 0 ≤ q := (room_mem hd β.hi).1
  have he : (k:ℝ) ≤ q*exp (-(B/q+1))*T := by
    rw [neg_add,exp_add,exp_neg 1]; unfold scale at h; rw [div_eq_mul_inv] at h; unfold q; linarith
  have hkt : 0 < (k:ℝ) := Nat.cast_pos.mpr hk
  have ht := pos_of_mul_pos_right (hkt.trans_le he) (by positivity)
  have hp := div_pos hkt ht
  have hs := (div_le_iff₀ ht).mpr he
  have hl := mul_le_of_le_one_right hq0 (exp_le_one_iff.mpr (show -(B/q+1) ≤ 0 by
    linarith [div_nonneg hB hq0]))
  have hpq := hs.trans hl
  have hq := hp.trans_le hpq
  have hkt' : k < T := by exact_mod_cast (div_lt_one ht).mp (hpq.trans_lt hu)
  apply (finite_price hk hd hB).mpr
  have hb := (exp_rearrange (B:=B+q) hp hq).mpr (by rw [add_div,div_self hq.ne']; exact hs)
  exact ⟨hkt',hpq,le_trans (by linarith) (div_log_bound hp hpq hu).1⟩

/-- Varying expected budgets and soundness profiles, with no monotonicity
assumption. The two directions use the *same* exponent `B/q`. -/
theorem collapse_iff (a b : ℕ → Coin) (F : ℕ → ℝ) (hd0 : 0 ≤ δ) (hd : δ < 1) (hF : ∀ T, 0 ≤ F T) :
    Collapses (fun T k => Feasible (a T) (b T) T k δ (F T)) ↔
      ∃ C : ℝ, ∀ T, scale (room δ (b T).val) (F T) T ≤ C := by
  constructor
  · rintro ⟨C,hC⟩
    obtain ⟨m,hm⟩ := exists_nat_gt C
    refine ⟨(m+1:ℕ)*exp 1,fun T => le_of_not_gt fun h => ?_⟩
    have g := sufficient (α:=a T) (β:=b T) hd0 hd (hF T) (Nat.succ_pos m)
      ((le_div_iff₀ (exp_pos _)).mpr h.le)
    have hh := hC _ _ g
    simp only [Nat.cast_succ] at hh
    linarith
  rintro ⟨C,hC⟩
  exact ⟨C,fun T _ h => (necessary hd0 hd (hF T) h).trans (hC T)⟩

/-- Linear oversight iff soundness has eventual positive slack and total MI
is eventually bounded. The local-information counterpart costs `ε*T` instead. -/
theorem linear_iff (a b : ℕ → Coin) (F : ℕ → ℝ) (hd0 : 0 ≤ δ) (hd : δ < 1) (hF : ∀ T, 0 ≤ F T) :
    Scales (fun T k => Feasible (a T) (b T) T k δ (F T)) ↔
      ∃ g : ℝ, 0 < g ∧ ∃ C : ℝ, ∃ N : ℕ, ∀ T, N ≤ T → (b T).val + g ≤ δ ∧ F T ≤ C := by
  constructor
  · rintro ⟨c,hc,N,hN⟩
    refine ⟨(1-δ)*c,by exact mul_pos (sub_pos.mpr hd) hc,-log c,N+1,fun T ht => ?_⟩
    obtain ⟨k,hk,hl⟩ := hN T (by omega)
    have ht' : 0 < (T:ℝ) := Nat.cast_pos.mpr (by omega)
    let q := room δ (b T).val
    have hq : 0 ≤ q := (room_mem hd (b T).hi).1
    have hu : q ≤ 1 := (room_mem hd (b T).hi).2
    have h : c ≤ q * exp (-(F T/q)) := le_of_mul_le_mul_right
      (hl.trans (necessary hd0 hd (hF T) hk)) ht'
    have he := exp_le_one_iff.mpr (neg_nonpos.mpr (div_nonneg (hF T) hq))
    have hcq := h.trans (mul_le_of_le_one_right hq he)
    refine ⟨room_gap hc hd hcq,?_⟩
    have hex := (log_le_iff_le_exp hc).mpr (h.trans (mul_le_of_le_one_left (exp_pos _).le hu))
    have hle : F T ≤ F T / q := (le_div_iff₀ (hc.trans_le hcq)).mpr
      (mul_le_of_le_one_right (hF T) hu)
    linarith
  rintro ⟨g,hg,C,N,hN⟩
  let c := g * exp (-(C/g)) / (2 * exp 1)
  have hc : 0 < c := by unfold c; positivity
  obtain ⟨L,hL⟩ := eventually_large hc
  refine ⟨c,hc,max N L,fun T ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := hN T (le_of_max_le_left ht)
  have h₃ := hL T (le_of_max_le_right ht)
  have hp := gap_room hg hd h₁
  have h' := exp_le_exp.mpr (neg_le_neg (div_le_div₀ (hF T |>.trans h₂) h₂ hg hp))
  let k := ⌈c*T⌉₊
  have hk : c*T ≤ k := Nat.le_ceil _
  have hk0 : 0 < k := Nat.cast_pos (α:=ℝ) |>.mp (zero_lt_one.trans_le (h₃.trans hk))
  refine ⟨k,sufficient hd0 hd (hF T) hk0 ?_,hk⟩
  have ham : (k:ℝ) ≤ c*T+1 := (Nat.ceil_lt_add_one (by linarith : 0 ≤ c*T)).le
  calc
    (k:ℝ) ≤ 2*c*T := by linarith
    _ = g * exp (-(C/g)) * T / exp 1 := by unfold c; ring
    _ ≤ _ := by exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul hp h' (exp_pos _).le (hg.le.trans hp)) (Nat.cast_nonneg _)) (exp_pos _).le

theorem fixed_linear (α β : Coin) (hB : 0 ≤ B) (hd0 : 0 ≤ δ) (hd : δ < 1) :
    Scales (fun T k => Feasible α β T k δ B) ↔ β.val < δ := by
  rw [linear_iff (fun _ => α) (fun _ => β) (fun _ => B) hd0 hd (fun _ => hB)]
  constructor
  · rintro ⟨g,hg,C,N,h⟩
    linarith [(h N le_rfl).1]
  exact fun h => ⟨δ-β.val,by linarith,B,0,fun _ _ => ⟨by linarith,le_rfl⟩⟩

/-- Protocol choice and action selection are independent dimensions of the
strategy; both are optimized. -/
def Interactive (α : Coin) (d : Debate) (T k : ℕ) (δ B : ℝ) :=
  ∃ (s : Policy T) (h : History → Debate.Argument), Hard α s k ∧
    ∀ u, spend α s u ≤ B → ∀ a : History → Debate.Argument,
      play α (fun l => d.acceptance (h l) (a l)) s u ≤ δ

theorem interactive_iff (d : Debate) : Interactive α d T k δ B ↔ Feasible α d.error T k δ B := by
  obtain ⟨h,a,hh,ha⟩ := d.saddle
  constructor
  · rintro ⟨s,f,hs,hf⟩
    exact ⟨s,hs,fun u hu => (play_mono (α:=α) (fun l => ha (f l)) s u).trans (hf u hu (fun _ => a))⟩
  · rintro ⟨s,hs,hf⟩
    exact ⟨s,fun _ => h,hs,fun u hu g => (play_mono (α:=α) (fun l => hh (g l)) s u).trans (hf u hu)⟩

end Oversight.Lifetime
