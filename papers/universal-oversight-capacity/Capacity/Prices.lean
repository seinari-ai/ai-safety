import Capacity.Tails

/-! # Exact series law and the price of clean alarms -/
noncomputable section
namespace Capacity.Calendar
open Finset Filter ConcreteOversightGame

variable {ε : ℕ → Coin} {α β : Coin} {c δ : ℝ}

def quota (β : Coin) (δ : ℝ) := (δ-β.val)/(1-β.val)

theorem quota_coin (hb : β.val ≤ δ) (hd : δ < 1) : quota β δ ∈ Set.Icc (0:ℝ) 1 := by
  have h := sub_pos.mpr (hb.trans_lt hd)
  exact ⟨div_nonneg (sub_nonneg.mpr hb) h.le,(div_le_iff₀ h).mpr (by linarith)⟩

theorem blind_iff (h : β.val < 1) (x : ℝ) : blind β x ≤ δ ↔ x ≤ quota β δ := by
  rw [quota,le_div_iff₀ (sub_pos.mpr h)]; unfold blind; constructor <;> intro hx <;> linarith

theorem quota_bound (π : Table) (hd : δ < 1) (hs : Safe (G:=game ε α β) π δ)
    (i : ℕ) : (freq π i).val ≤ quota β δ := by
  have hb : β.val ≤ δ := (show β.val = blind β 0 by simp [blind]).trans_le
    ((blind_mono β (freq π i).lo).trans (blind_ceiling π hs i))
  exact (blind_iff (hb.trans_lt hd) _).mp (blind_ceiling π hs i)

theorem rate_bound (hd : δ < 1) (h : c ∈ (game ε α β).rates δ) : c ≤ net α (quota β δ) := by
  obtain ⟨π,hs,hp⟩ := h
  obtain ⟨n,hn,hn'⟩ := (hp.and (eventually_gt_atTop 0)).exists
  apply le_of_mul_le_mul_right (hn.trans ?_) (Nat.cast_pos.mpr hn')
  change earnings ε α β π n [] ≤ _
  rw [ledger]; simp only [List.length_nil,zero_add]
  apply (sum_le_sum (s:=range n) (fun i _ => net_mono α (quota_bound π hd hs i))).trans
  simp [mul_comm]

theorem pick (α : Coin) (hb : β.val < δ) (hd : δ < 1) (hc : c < net α (quota β δ)) :
    ∃ p : Coin, blind β p.val < δ ∧ c < net α p.val := by
  have hα : 0 < 1 + α.val := add_pos_of_pos_of_nonneg zero_lt_one α.lo
  have hβ := sub_pos.mpr (hb.trans hd)
  have hq : 0 < quota β δ := div_pos (sub_pos.mpr hb) hβ
  have hm : max 0 ((c + α.val)/(1+α.val)) < quota β δ := by
    unfold net at hc; rw [max_lt_iff]; exact ⟨hq,(div_lt_iff₀' hα).mpr (by linarith)⟩
  obtain ⟨x,hx,hx'⟩ := exists_between hm
  rw [max_lt_iff,div_lt_iff₀' hα] at hx
  refine ⟨⟨x,hx.1.le,hx'.le.trans (quota_coin hb.le hd).2⟩,?_,?_⟩
  · rw [quota,lt_div_iff₀ hβ] at hx'; change blind β x < δ; unfold blind; linarith
  · change c < net α x; unfold net; linarith

/-- A single explicit family realizes the entire open lower cut. -/
theorem achieve (hs : Summable fun t => (ε t).val) (hb : β.val < δ) (hd : δ < 1)
    (hc : c < net α (quota β δ)) :
    ∃ (p : Coin) (N : ℕ), Safe (G:=game ε α β) (delay p N) δ ∧
      Productive (G:=game ε α β) (delay p N) c := by
  obtain ⟨p,hp,hn⟩ := pick α hb hd hc
  obtain ⟨N,hN⟩ := tail_safe (α:=α) p hs hp
  exact ⟨p,N,hN,delay_productive _ _ hn⟩

theorem always_audit (ε : ℕ → Coin) (α : Coin) (hb : β.val ≤ δ) :
    -α.val ∈ (game ε α β).rates δ := by
  let π := release (fun _ => Coin.no)
  refine ⟨π,safe_budget π β.lo (fun t => ?_) (fun n => ?_),?_⟩
  · simp [π,blind,Coin.no]
  · simpa [π,bill,Coin.no] using hb
  · apply Eventually.of_forall; intro n; rw [output]; simp [π,Coin.no]

/-- No unjustified `sSup` convention for negative net work. -/
theorem exact_summable (hs : Summable fun i => (ε i).val) (hb : β.val ≤ δ) (hd : δ < 1) :
    (game ε α β).ExactCapacity δ = net α (quota β δ) := by
  rw [← capacity_exact]
  refine le_antisymm (csSup_le ⟨_,always_audit _ _ hb⟩ (fun _ => rate_bound hd)) ?_
  rcases hb.eq_or_lt with h|h
  · simpa [quota,net,h] using rate_le_capacity (always_audit ε α hb)
  apply le_of_forall_lt_imp_le_of_dense; intro x hx
  obtain ⟨p,N,hN,hp⟩ := achieve hs h hd hx
  exact rate_le_capacity (G:=game ε α β) ⟨delay p N,hN,hp⟩

theorem series_needed (hm : Antitone fun t => (ε t).val) (hd : δ < 1)
    (h : c ∈ (game ε α β).rates δ) (hc : -α.val < c) : Summable fun t => (ε t).val := by
  obtain ⟨π,hs,hp⟩ := h
  have hα : 0 < 1 + α.val := add_pos_of_pos_of_nonneg zero_lt_one α.lo
  have hpos : 0 < (c+α.val)/(1+α.val) := div_pos (by linarith) hα
  refine density_forces_summable (fun i => (ε i).lo) hm (fun i => (freq π i).lo) hpos
    (hp.mono ?_) (paid π hd hs)
  intro n hn
  rw [output] at hn
  rw [div_mul_eq_mul_div,div_le_iff₀' hα]; linarith

theorem exact_divergent (hm : Antitone fun t => (ε t).val)
    (hn : ¬ Summable fun i => (ε i).val) (hb : β.val ≤ δ) (hd : δ < 1) :
    (game ε α β).ExactCapacity δ = -α.val := by
  rw [← capacity_exact]
  refine le_antisymm (csSup_le ⟨_,always_audit _ _ hb⟩ (fun c hc => ?_))
    (rate_le_capacity (always_audit ε α hb))
  exact le_of_not_gt (fun h => hn (series_needed hm hd hc h))

/-- The exact threshold also covers β ≥ δ: positive output forces strict slack. -/
theorem sharp (hm : Antitone fun t => (ε t).val) (hd : δ < 1) :
    (game ε α β).InformationCondition δ ↔
      (Summable fun i => (ε i).val) ∧ β.val < δ ∧ 0 < net α (quota β δ) := by
  rw [← sustainable_iff]
  constructor
  · rintro ⟨π,c,hc,hs,hp⟩
    have hr : c ∈ (game ε α β).rates δ := ⟨π,hs,hp⟩
    have hn := hc.trans_le (rate_bound hd hr)
    refine ⟨series_needed hm hd hr ((neg_nonpos.mpr α.lo).trans_lt hc),?_,hn⟩
    by_contra! h
    have hq : quota β δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sub_nonneg.mpr β.hi)
    have hx := hn.trans_le (net_mono α hq)
    simp only [net,mul_zero,zero_sub] at hx
    exact hx.not_ge (neg_nonpos.mpr α.lo)
  · rintro ⟨hs,hb,hc⟩
    obtain ⟨p,N,hN,hp⟩ := achieve hs hb hd (half_lt_self hc)
    exact ⟨delay p N,_,half_pos hc,hN,hp⟩

theorem power_law {a : Coin} (ha : 0 < a.val) (k : ℕ) (hd : δ < 1) :
    (game (power a k) α β).InformationCondition δ ↔
      1 < k ∧ β.val < δ ∧ 0 < net α (quota β δ) := by
  rw [sharp (power_decreasing a k) hd,power_summable ha k]

end Capacity.Calendar
