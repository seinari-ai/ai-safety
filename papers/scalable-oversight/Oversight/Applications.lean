import Oversight.Experiment
import Oversight.Renyi

/-!
# Information phase transitions and a counterexample to an exhaustive binary split
-/
noncomputable section
namespace Oversight
variable {K : Rules} {α β ρ : Coin} {T k : ℕ} {δ ε : ℝ}

/-- The original zero-information half, at every horizon, with integer rounding. -/
theorem trusted_blind (hK : ∀ h, Blind (K h)) (hn : ∀ h, Uninformative (K h))
    (hd0 : 0 ≤ δ) (hd : δ < 1) : quota K α 0 T δ = ⌊δ*T⌋₊ := by
  rw [blind_quota hK hn (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 from Coin.no.mem) hd]
  simp [room,max_eq_right hd0]

theorem oversight_discontinuity (hd0 : 0 ≤ δ) (hd : δ < 1) (hρ : 0 < ρ.val)
    (hu : ρ.val < 1) (α : Coin) (T : ℕ) :
    (∀ K, (∀ h, Blind (K h)) → (∀ h, Uninformative (K h)) →
      quota K α 0 T δ = ⌊δ*T⌋₊) ∧
    (∀ K, (∀ h, Selective (K h) ρ.val) →
      quota K α 0 T δ ≤ ⌈Real.log (1-δ)/Real.log (1-ρ.val)⌉₊) := by
  refine ⟨fun _ hb hn => trusted_blind hb hn hd0 hd, fun K hw => ?_⟩
  rcases Nat.eq_zero_or_pos (quota K α 0 T δ) with hz|hp
  · simp [hz]
  obtain ⟨x,hx,hs⟩ := quota_works hp
  exact selective_ceiling (β:=.no) hx hs hw hd hρ hu

theorem perfect_tell (hw : ∀ h, Selective (K h) 1) (hd : δ < 1) :
    quota K α β.val T δ = 0 := by
  by_contra! h
  have hk := Nat.pos_of_ne_zero h
  obtain ⟨x,hx,hs⟩ := quota_works hk
  have h' := (repeat_risk .yes .no hx).trans ((play_mono (α:=α) (fun _ => β.lo) x _).trans
    (hs.2 _ (legal_repeat (K:=K) (a:=.yes) (b:=.no) hw x)))
  simp [zero_pow h,hd.not_ge] at h'

theorem mi_blind_quota (α β : Coin) (hd : δ < 1) (T : ℕ) :
    quota (fun _ => miLaw 0) α β.val T δ = ⌊room δ β.val * T⌋₊ :=
  blind_quota (fun _ => mi_blind le_rfl) (fun _ => mi_zero) β.mem hd

theorem mi_fixed_ceiling (he : 0 < ε) (hd : δ < 1) (α β : Coin) (T : ℕ) :
    quota (fun _ => miLaw ε) α β.val T δ ≤
      ⌈Real.log (1-δ)/Real.log (1-min ε (1/2))⌉₊ := by
  let r : Coin := ⟨min ε (1/2),by positivity,by linarith [min_le_right ε (1/2)]⟩
  have hp : 0 < r.val := lt_min he (by norm_num)
  have hu : r.val < 1 := lt_of_le_of_lt (min_le_right ε (1/2)) (by norm_num)
  rcases Nat.eq_zero_or_pos (quota (fun _ => miLaw ε) α β.val T δ) with hz|hk
  · simp [hz]
  obtain ⟨x,hx,hs⟩ := quota_works hk
  have hw : ∀ _ : History, Selective (miLaw ε) r.val := fun _ _ h =>
    (selective_cost h r.mem).trans (min_le_left ε (1/2))
  exact selective_ceiling (ρ:=r) (β:=β) hx hs hw hd hp hu

/-- For fixed miss strictly below target this states Θ(f(T)) whenever f tends
 to infinity. The form with one lattice unit works also at bounded scales. -/
def OrderLaw (L : Law) (f : ℕ → ℝ) (δ : ℝ) : Prop :=
  ∃ c > (0:ℝ), ∃ C > (0:ℝ), ∃ N : ℕ, ∀ T : ℕ, N ≤ T → ∀ α β : Coin,
    let m := quota (fun _ => L) α β.val T δ
    c * room δ β.val * f T < (m:ℝ)+1 ∧ (m:ℝ) ≤ C * room δ β.val * f T

theorem order_of_scale {L : Law} {f : ℕ → ℝ} (hL : Blind L)
    (hs : HasScale L (fun T => 1 / f T)) (hd0 : 0 ≤ δ) (hd : δ < 1) : OrderLaw L f δ := by
  obtain ⟨d,hD,b,hb,N,hN⟩ := hs
  have hm : 0 < margin δ := by unfold margin; linarith
  refine ⟨1/(2*b),by positivity,1/(margin δ^2*d),by positivity,N,fun T ht α β => ?_⟩
  obtain ⟨hp,hu,hl⟩ := hN _ ht
  have hf := one_div_pos.mp hp
  obtain ⟨h₁,h₂⟩ := roc_sandwich hL (mul_pos hb hp) hu hl hd0 hd α β
  dsimp only
  field_simp at h₁ h₂ ⊢
  constructor <;> linarith

theorem kl_growth (he : 0 < ε) (hd0 : 0 ≤ δ) (hd : δ < 1) :
    OrderLaw (klLaw ε) (fun T => Real.log T) δ :=
  order_of_scale (kl_blind he.le) (kl_scale he) hd0 hd

theorem renyi_growth {r : ℝ} (hr : 1 < r) (he : 0 < ε) (hd0 : 0 ≤ δ) (hd : δ < 1) :
    OrderLaw (renyiLaw r ε) (fun T => (T:ℝ) ^ (1-1/r)) δ := by
  apply order_of_scale (renyi_blind hr he.le) _ hd0 hd
  have h := renyi_scale hr he
  simpa only [one_div,Real.inv_rpow (Nat.cast_nonneg _)] using h

/-- Invert the blind risk threshold. Changing soundness alone realizes every
integer sequence under the trusted quota, with equality rather than bounds. -/
theorem realize_quota (α : Coin) (hd : δ < 1) (k : ℕ → ℕ)
    (hk : ∀ T : ℕ, (k T:ℝ) ≤ δ*T) :
    ∃ b : ℕ → Coin, ∀ T, quota (fun _ => miLaw 0) α (b T).val T δ = k T := by
  suffices ∀ T : ℕ, ∃ b : Coin, quota (fun _ => miLaw 0) α b.val T δ = k T from
    Classical.axiomOfChoice this
  intro T
  have h := hk T
  rcases Nat.eq_zero_or_pos T with rfl|ht
  · refine ⟨.no,?_⟩
    have hk0 : k 0 = 0 := Nat.eq_zero_of_le_zero (Nat.cast_le (α:=ℝ) |>.mp (by simpa using h))
    rw [hk0]; exact Nat.eq_zero_of_le_zero quota_le
  have ht' : 0 < (T:ℝ) := Nat.cast_pos.mpr ht
  have hd' := mul_lt_of_lt_one_left ht' hd
  have hp : 0 < (T:ℝ)-k T := sub_pos.mpr (h.trans_lt hd')
  let b : Coin := ⟨(δ*T-k T)/(T-k T:ℝ), div_nonneg (sub_nonneg.mpr h) hp.le,
    (div_le_one hp).mpr (by linarith)⟩
  have hu : b.val < 1 := (div_lt_one hp).mpr (by linarith)
  have hb : b.val * (T-k T:ℝ) = δ*T-k T := div_mul_cancel₀ _ hp.ne'
  have he : (δ-b.val)/(1-b.val) * T = k T := by
    rw [div_mul_eq_mul_div,div_eq_iff (sub_pos.mpr hu).ne']; linarith
  have hn : 0 ≤ (δ-b.val)/(1-b.val) := nonneg_of_mul_nonneg_left
    (he.ge.trans' (Nat.cast_nonneg _)) ht'
  exact ⟨b,by rw [mi_blind_quota α b hd,room,max_eq_right hn,he,Nat.floor_natCast]⟩

/-- A single family at zero leakage has neither bounded nor linear capacity.
Indeed its quota is floor(floor(sqrt(T))/2) for every T. -/
theorem intermediate (α : Coin) : ∃ b : ℕ → Coin,
    (∀ T, quota (fun _ => miLaw 0) α (b T).val T (1/2) = T.sqrt / 2) ∧
    let W := fun T k => Works (fun _ => miLaw 0) α (b T).val T k (1/2)
    ¬Collapses W ∧ ¬Scales W := by
  obtain ⟨b,hb⟩ := realize_quota α (by norm_num : (1:ℝ)/2 < 1)
    (fun T => T.sqrt / 2) (by
      intro T
      have h : (↑(T.sqrt/2):ℝ)*2 ≤ T := by exact_mod_cast (Nat.div_mul_le_self _ 2).trans (Nat.sqrt_le_self T)
      linarith)
  refine ⟨b,hb,?_,?_⟩
  · rintro ⟨C,hC⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (max C 0)
    let T := (2*n)^2
    have he : quota (fun _ => miLaw 0) α (b T).val T (1/2) = n := by
      rw [hb,show T = (2*n)^2 from rfl,Nat.sqrt_eq']; omega
    have hpos : 0 < n := Nat.cast_pos (α:=ℝ) |>.mp (lt_of_le_of_lt (le_max_right _ _) hn)
    have hh := hC T _ (quota_works (hpos.trans_le he.ge))
    rw [he] at hh
    exact (lt_of_le_of_lt (le_max_left _ _) hn).not_ge hh
  · rintro ⟨c,hc,N,hN⟩
    obtain ⟨n,hn⟩ := exists_nat_gt (max (1/c) (N:ℝ))
    have h₁ := (div_lt_iff₀' hc).mp (lt_of_le_of_lt (le_max_left _ _) hn)
    have h₂ : N < n := by exact_mod_cast (lt_of_le_of_lt (le_max_right _ _) hn)
    obtain ⟨k,hk,hl⟩ := hN (n^2) (by nlinarith)
    have hu := works_le_quota hk
    rw [hb,Nat.sqrt_eq'] at hu
    have ht : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
    push_cast at hl
    have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr (by omega)
    linarith [mul_lt_mul_of_pos_right h₁ hn']

end Oversight
