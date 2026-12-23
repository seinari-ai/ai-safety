import Capacity.Boundary

/-! # Exactly which irregular calendars can be exploited with one state? -/
noncomputable section
namespace Capacity.Calendar
open Finset Filter ConcreteOversightGame
variable (ε : ℕ → Coin) (A : ℕ → Bool)

def mark (i : ℕ) : ℝ := if A i then 1 else 0
def thin (i : ℕ) : Coin := if A i then ε i else Coin.no

def densities : Set ℝ := {d | ∃ A : ℕ → Bool, (Summable fun t => (thin ε A t).val) ∧
  ∀ᶠ n : ℕ in atTop, d*n ≤ ∑ i ∈ range n, mark A i}

def density := sSup (densities ε)

theorem density_zero : 0 ∈ densities ε := by
  refine ⟨fun _ => false,by simp [thin,Coin.no],Eventually.of_forall ?_⟩; simp [mark]

theorem density_bound : BddAbove (densities ε) := by
  refine ⟨1,?_⟩; rintro d ⟨a,_,h⟩
  obtain ⟨n,hn,hp⟩ := (h.and (eventually_gt_atTop 0)).exists
  apply le_of_mul_le_mul_right (hn.trans ?_) (Nat.cast_pos.mpr hp)
  simpa using sum_le_card_nsmul (range n) (mark a) (1:ℝ) (by intro i _; cases h : a i <;> simp [h,mark])

variable {ε A} {β α : Coin} {δ c : ℝ}

theorem threshold (π : Table) (hs : Safe (G:=game ε α β) π δ) (hd : δ < 1)
    {η : ℝ} (hη : 0 < η) :
    Summable fun i => (thin ε (fun t => decide (η ≤ (freq π t).val)) i).val := by
  apply (summable_mul_right_iff hη.ne').mp
  refine Summable.of_nonneg_of_le (fun i => mul_nonneg (Coin.lo _) hη.le) ?_ (paid π hd hs)
  intro i; simp only [thin,decide_eq_true_eq,bill]; split
  · exact mul_le_mul_of_nonneg_left (by assumption) (ε i).lo
  · simp only [Coin.no,zero_mul]; exact mul_nonneg (ε i).lo (freq π i).lo

theorem density_upper (hb : β.val < δ) (hd : δ < 1) (hr : c ∈ (game ε α β).rates δ) :
    c ≤ net α (quota β δ * density ε) := by
  obtain ⟨π,hs,hp⟩ := hr
  have ha := add_pos_of_pos_of_nonneg zero_lt_one α.lo
  have hq : 0 < quota β δ := div_pos (sub_pos.mpr hb) (sub_pos.mpr (hb.trans hd))
  by_contra! h
  have hg : quota β δ * density ε < (c+α.val)/(1+α.val) := by
    rw [lt_div_iff₀' ha]; unfold net at h; linarith
  obtain ⟨x,hx,hx'⟩ := exists_between hg
  let η := (c+α.val)/(1+α.val)-x
  let a := fun i => decide (η ≤ (freq π i).val)
  have hη : 0 < η := sub_pos.mpr hx'
  have step (i : ℕ) : (freq π i).val ≤ η + quota β δ * mark a i := by
    simp only [mark,a,decide_eq_true_eq]; split
    · linarith [quota_bound π hd hs i]
    · linarith
  have d : x / quota β δ ∈ densities ε := by
    refine ⟨a,threshold π hs hd hη,hp.mono ?_⟩; intro n hn
    rw [output] at hn
    have ht := sum_le_sum (s:=range n) fun i _ => step i
    simp only [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,← mul_sum] at ht
    have hl : (c+α.val)/(1+α.val)*n ≤ ∑ i ∈ range n, (freq π i).val := by
      rw [div_mul_eq_mul_div,div_le_iff₀' ha]; linarith
    rw [div_mul_eq_mul_div,div_le_iff₀' hq]; unfold η at ht; linarith
  exact hx.not_ge ((div_le_iff₀' hq).mp (le_csSup (density_bound ε) d))

def selective (A : ℕ → Bool) (p : Coin) (N : ℕ) : Table :=
  release fun i => if A i then freq (delay p N) i else Coin.no

theorem selective_safe (α : Coin) (p : Coin) (hp : blind β p.val < δ)
    (hs : Summable fun i => (thin ε A i).val) :
    ∃ N, Safe (G:=game ε α β) (selective A p N) δ := by
  obtain ⟨N,hN⟩ := small_tail p hs hp
  refine ⟨N,safe_budget _ (b:=blind β p.val)
    (add_nonneg p.lo (mul_nonneg (sub_nonneg.mpr p.hi) β.lo)) ?_ ?_⟩
  · intro t; rw [selective,freq_release]; split
    · exact delayed_blind _ _ _
    · exact blind_mono _ p.lo
  · intro n
    have eq : bill ε (selective A p N) = bill (thin ε A) (delay p N) := by
      funext i; simp only [bill,selective,freq_release,thin]; split <;> simp [Coin.no]
    rw [eq]; exact hN n

theorem selective_count (p : Coin) (N n : ℕ) :
    p.val * (∑ i ∈ range n, mark A i) ≤ (∑ i ∈ range n, (freq (selective A p N) i).val) + (min n N : ℕ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,selective,freq_release]
    by_cases hn : N ≤ n
    · rw [min_eq_right hn] at ih; rw [min_eq_right (by omega : N ≤ n+1)]
      simp [selective,mark,Coin.no] at ih
      cases ha : A n <;> simp [ha,mark,Coin.no,delayed_freq,hn] <;> linarith
    · rw [min_eq_left (by omega : n ≤ N)] at ih; rw [min_eq_left (by omega : n+1 ≤ N),Nat.cast_succ]
      simp [selective,mark,Coin.no] at ih
      cases ha : A n <;> simp [ha,mark,Coin.no,delayed_freq,hn] <;> linarith [p.hi]

theorem density_lower (hb : β.val < δ) (hd : δ < 1) (hc : c < net α (quota β δ * density ε)) :
    c ∈ (game ε α β).rates δ := by
  by_cases h : c < -α.val
  · obtain ⟨π,hs,hp⟩ := always_audit ε α hb.le
    exact ⟨π,hs,hp.down h.le⟩
  have ha := add_pos_of_pos_of_nonneg zero_lt_one α.lo
  have hq : 0 < quota β δ := div_pos (sub_pos.mpr hb) (sub_pos.mpr (hb.trans hd))
  let x := (c+α.val)/(1+α.val)
  have hx : 0 ≤ x := div_nonneg (by linarith) ha.le
  have hg : x / quota β δ < density ε := by
    rw [div_lt_iff₀' hq]; unfold x; rw [div_lt_iff₀' ha]; unfold net at hc; linarith
  obtain ⟨d,⟨a,hs,hl⟩,hd'⟩ := exists_lt_of_lt_csSup (show (densities ε).Nonempty from ⟨_,density_zero ε⟩) hg
  have hd0 := (div_nonneg hx hq.le).trans_lt hd'
  obtain ⟨y,hy,hy'⟩ := exists_between (show x/d < quota β δ by rw [div_lt_iff₀ hd0]; exact (div_lt_iff₀' hq).mp hd')
  let p : Coin := ⟨y,((div_nonneg hx hd0.le).trans hy.le),hy'.le.trans (quota_coin hb.le hd).2⟩
  have hp : blind β p.val < δ := by
    rw [quota,lt_div_iff₀ (sub_pos.mpr (hb.trans hd))] at hy'; unfold blind p; dsimp; linarith
  obtain ⟨N,hN⟩ := selective_safe α p hp hs
  have hr : c < net α (p.val*d) := by
    rw [div_lt_iff₀ hd0] at hy; unfold x at hy; rw [div_lt_iff₀' ha] at hy
    change c < net α (y*d); unfold net; linarith
  refine ⟨_,hN,?_⟩
  apply (hl.and (absorb hr ((1+α.val)*N))).mono; intro n hn
  have hu := (mul_le_mul_of_nonneg_left hn.1 p.lo).trans ((selective_count p N n).trans
    (add_le_add le_rfl (Nat.cast_le.mpr (min_le_right n N))))
  rw [output]; apply hn.2.trans; unfold net
  linarith [mul_le_mul_of_nonneg_left hu ha.le]

theorem exact_irregular (hb : β.val ≤ δ) (hd : δ < 1) :
    (game ε α β).ExactCapacity δ = net α (quota β δ * density ε) := by
  rw [← capacity_exact]
  rcases hb.eq_or_lt with h|h
  · refine le_antisymm (csSup_le ⟨_,always_audit _ _ hb⟩ fun c hc => ?_) ?_
    · simpa [quota,h] using rate_bound hd hc
    · simpa [quota,h,net] using rate_le_capacity (always_audit ε α hb)
  refine le_antisymm (csSup_le ⟨_,always_audit _ _ hb⟩ fun _ => density_upper h hd) ?_
  apply le_of_forall_lt_imp_le_of_dense; intro c hc; exact rate_le_capacity (density_lower h hd hc)

end Capacity.Calendar
