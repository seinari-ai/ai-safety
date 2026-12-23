import Debate.Referral

/-! # Sharp finite instances: one unknown blind spot and selective verdicts -/
noncomputable section
namespace Debate
open Arena Block Finset

lemma opt_one (p : Coin) : opt (cap p) 1 = min (1/2) (1-p.val) := by
  rcases lt_or_ge (1/2) p.val with h|h
  · have he : 1-p.val < p.val := by linarith
    simp only [cap,max_eq_right h.le,min_eq_right (by linarith : 1-p.val ≤ 1/2)]
    simp [opt,err,tie,he,not_lt.mpr he.le,zero,one,avg]
  · simp only [cap,max_eq_left h,opt_half,min_eq_left (by linarith : 1/2 ≤ 1-p.val)]

namespace Spot
variable {H : Type} {d : ℕ} {p e : Coin} {good : H → Word d → Bool}

lemma blind_decide : Blind (Arena.decide (W := Bool × H) Prod.fst) := by
  intro s z i j; cases s with | mix p u v => cases u; cases v; rfl

lemma comparison_iff [Nonempty H] (δ : ℝ) :
    (comparison e (Arena.decide (W := Bool × H) Prod.fst)).Meets (fun _ => δ) ↔
      min (1/2) (1-e.val) ≤ δ := by
  obtain ⟨h⟩ := ‹Nonempty H›
  let T : Trial (Bool × H) := .inspect (fun w => some w.1)
  have hs : ∀ w, e.val ≤ T.success Prod.fst e w := by simp [T,Trial.success]
  rw [← opt_one]
  exact Trial.exact_iff _ _ _ (x := (true,h)) (y := (false,h)) rfl rfl hs 1 δ

/-- Exact one-check minimax loss: ignoring the result is optimal through
`coverage × accuracy = 1/2`. -/
theorem loss_iff [Fintype H] [Nonempty H] (hrow : ∀ i, yieldAt good p i = e.val)
    (hcol : ∀ u, mean (fun i => if good i u then p.val else 0) = e.val) {m : ℕ} (hm : d+1 ≤ m) (δ : ℝ) :
    (∃ T, Single good p T ∧ T.turns ≤ m ∧ (T.thenPlay (Arena.decide Prod.fst)).Meets (fun _ => δ)) ↔
      min (1/2) (1-e.val) ≤ δ := by
  rw [sharp (b := fun _ => δ) blind_decide hrow hcol hm,comparison_iff]

def oneBlind (h u : Word d) := if h ≠ u then true else false

def covered (d : ℕ) (p : Coin) : Coin := ⟨((2^d - 1 : ℕ) : ℝ)*p.val / 2^d,
  div_nonneg (mul_nonneg (by positivity) p.2.1) (by positivity), by
    rw [div_le_iff₀ (by positivity : (0:ℝ) < 2^d),one_mul]
    apply (mul_le_of_le_one_right (by positivity) p.2.2).trans
    exact_mod_cast Nat.sub_le (2^d) 1⟩

lemma oneBlind_row (h : Word d) : yieldAt oneBlind p h = (covered d p).val := by
  simp [yieldAt,count,oneBlind,filter_ne,card_erase_of_mem,Word,covered]

lemma oneBlind_col (u : Word d) : mean (fun i => if oneBlind i u then p.val else 0) =
    (covered d p).val := by
  rw [mean,← sum_filter,sum_const,nsmul_eq_mul]
  simp [oneBlind,filter_ne',card_erase_of_mem,Word,covered]

lemma oneBlind_sep (hd : 2 ≤ d) : (task (oneBlind (d := d))).Separated := by
  intro x y hx hy
  have hc : (4:ℕ) ≤ (univ : Finset (Word d)).card := by
    simp only [card_univ,Word,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hd
  have hp : ({x.2,y.2} : Finset (Word d)).card ≤ 2 := by
    simpa using card_insert_le x.2 ({y.2} : Finset (Word d))
  obtain ⟨q,_,hq⟩ := exists_mem_notMem_of_card_lt_card (hp.trans_lt ((by decide : 2 < 4).trans_le hc))
  simp only [mem_insert,mem_singleton,not_or] at hq
  change x.1 = true at hx; change y.1 = false at hy
  exact ⟨q,by simp [task,oneBlind,Ne.symm hq.1,Ne.symm hq.2,hx,hy,Probe.differs]⟩

def fiveEighths : Coin := ⟨5/8,by norm_num,by norm_num⟩

end Spot

lemma tariff_swap (p c : ℝ) (n : ℕ) (a b : ℝ) : tariff p c c n a b = tariff p c c n b a := by
  induction n generalizing a b with
  | zero => simp [tariff,min_comm,add_comm]
  | succ n ih => rw [tariff,tariff,ih (a*p),ih (a*(1-p)),add_comm]

namespace Dispute
variable {W Q : Type} [Fintype W] {D : Dispute W Q} {i j : W} {n m : ℕ}

/-- With constant referral charge the least favorable prior on an opposing
pair has equal masses. This evaluates the optimal selective risk by a scalar
recursion rather than an optimization over policies or priors. -/
theorem selective_value (hi : D.root i = true) (hj : D.root j = false) (hs : D.Separated)
    (hm : 2*bits W+n ≤ m) (p c : Coin) (δ : ℝ) :
    (∃ T, D.Access p n T ∧ T.turns ≤ m ∧ (T.thenPlay (Arena.review D.root (fun _ => c))).Meets
      (fun _ => δ)) ↔ tariff (cap p) c c n 1 1 / 2 ≤ δ := by
  rw [selective hi hj hm]
  constructor
  · intro h
    have ht := h i j hi hj 1 1 zero_le_one zero_le_one
    rw [strength,if_pos (hs i j hi hj)] at ht
    linarith
  intro ht x y hx hy a b ha0 hb0
  rw [strength,if_pos (hs x y hx hy)]
  obtain ⟨s,he⟩ := (select_price hx hy (cap p) (fun _ => c) n 1 1).2
  have ha := (select_price hx hy (cap p) (fun _ => c) n a b).1 s
  have hb := (select_price hx hy (cap p) (fun _ => c) n b a).1 s
  rw [tariff_swap _ _ _ b a] at hb
  have h : risk s x + risk s y ≤ 2*δ := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h (add_nonneg ha0 hb0)]

end Dispute
end Debate
