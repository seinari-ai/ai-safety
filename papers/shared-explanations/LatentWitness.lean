import Mathlib.Algebra.Order.Monoid.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# MAIS issue 18: zero stochastic cost and strictly positive deterministic infimum

One column is the joint mass at one auxiliary label, in units of 1/1536,
in word order 000, 011, 101, 110, 111. Every finite coupling is a nonnegative
matrix with the prescribed row sums. Both optimizations use all such matrices.
The key compactness argument uses a *single column*, regardless of label count.
-/

open Real Finset
noncomputable section
namespace LatentWitness

/-- A fibre of size s contributes k s x for a label occurring x times. -/
def k (s x : ℝ) := x * log s - x * log x

lemma k_nonneg {s x : ℝ} (hx : 0 ≤ x) (hs : x ≤ s) : 0 ≤ k s x := by
  rcases hx.eq_or_lt with rfl | h
  · simp [k]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (log_le_log h hs) hx)

lemma endpoints {s x : ℝ} (hx : 0 ≤ x) (hs : x ≤ s) (hz : k s x = 0) :
    x = 0 ∨ x = s := by
  rcases hx.eq_or_lt with rfl | h
  · exact Or.inl rfl
  rcases hs.eq_or_lt with rfl | l
  · exact Or.inr rfl
  exact False.elim ((sub_pos.mpr (mul_lt_mul_of_pos_left (log_lt_log h l) h)).ne' hz)

private lemma tangent {s x r : ℝ} (hs : 0 < s) (hx : 0 ≤ x) (hr : 0 < r) :
    k s x ≤ x * log r + s / r - x := by
  rcases hx.eq_or_lt with rfl | h
  · simpa [k] using (div_pos hs hr).le
  have t := mul_le_mul_of_nonneg_left
    (log_le_sub_one_of_pos (show 0 < s / (x*r) by positivity)) hx
  rw [log_div hs.ne' (by positivity), log_mul h.ne' hr.ne', mul_sub x _ 1,
    show x * (s / (x*r)) = s / r by field_simp] at t
  unfold k
  linarith

lemma merge {s t x y : ℝ} (hs : 0 < s) (ht : 0 < t) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    k s x + k t y ≤ k (s+t) (x+y) := by
  rcases (add_nonneg hx hy).eq_or_lt with h | h
  · have : x = 0 := by linarith
    have : y = 0 := by linarith
    subst x y
    simp [k]
  have st := add_pos hs ht
  have r := div_pos st h
  have a := add_le_add (tangent hs hx r) (tangent ht hy r)
  rw [log_div st.ne' h.ne'] at a
  have e : s / ((s+t)/(x+y)) + t / ((s+t)/(x+y)) = x+y := by
    rw [← add_div]; field_simp
  unfold k at a ⊢
  linarith

/-- Unnormalized binary entropy. -/
def bin (x y : ℝ) := k (x+y) x + k (x+y) y

lemma bin_merge {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    bin a b + bin c d ≤ bin (a+c) (b+d) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · have : a = 0 := by linarith
    have : b = 0 := by linarith
    subst a b; simp [bin, k]
  rcases (add_nonneg hc hd).eq_or_lt with l | l
  · have : c = 0 := by linarith
    have : d = 0 := by linarith
    subst c d; simp [bin, k]
  unfold bin
  rw [show a+c+(b+d) = a+b+(c+d) by ring]
  linarith [merge h l ha hc, merge h l hb hd]

abbrev Col := ℝ × ℝ × ℝ × ℝ × ℝ
def law : Col := (768,128,128,128,384)

/-- Sum of the three bit entropies minus the joint entropy, weighted by the label mass. -/
def tc (v : Col) : ℝ :=
  let (a,b,c,d,e) := v
  let m := a+b+c+d+e
  bin (a+b) (c+d+e) + bin (a+c) (b+d+e) + bin (a+d) (b+c+e) -
    (k m a + k m b + k m c + k m d + k m e)

/-- Split the joint entropy first by bit 1, cancelling its entropy. -/
lemma tc_chain (a b c d e : ℝ) : tc (a,b,c,d,e) =
    bin (a+c) (b+(d+e)) + bin (a+d) (b+c+e) - (bin a b + bin c (d+e) + bin d e) := by
  simp only [tc, bin, k]
  ring_nf

lemma tc_nonneg (v : Col) (hv : 0 ≤ v) : 0 ≤ tc v := by
  obtain ⟨a,b,c,d,e⟩ := v
  obtain ⟨ha,hb,hc,hd,he⟩ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e := hv
  have g : 0 ≤ bin a (b+c) := add_nonneg (k_nonneg ha (by linarith))
    (k_nonneg (add_nonneg hb hc) (by linarith))
  rw [tc_chain]
  linarith [bin_merge ha hb hc (add_nonneg hd he), bin_merge ha (add_nonneg hb hc) hd he]

/-- Each surviving pair merges 111 with one neighbour; all other fibres are singletons. -/
def view (a b c d e : ℝ) := k 768 a + k 512 (b+e) + k 128 c + k 128 d
def v₁ (v : Col) := let (a,b,c,d,e) := v; view a b c d e
def v₂ (v : Col) := let (a,b,c,d,e) := v; view a c b d e
def v₃ (v : Col) := let (a,b,c,d,e) := v; view a d b c e
def full (v : Col) := let (a,b,c,d,e) := v; k 768 a + k 128 b + k 128 c + k 128 d + k 384 e

structure Joint where
  n : ℕ
  w : Fin n → Col
  nonneg : ∀ z, 0 ≤ w z
  marginal : ∑ z, w z = law

variable (J : Joint)
def total (f : Col → ℝ) := ∑ z, f (J.w z)
def sep := total J tc / 1536
def peak := max (total J v₁) (max (total J v₂) (total J v₃))
/-- Maximum conditional label entropy over the three surviving pairs. -/
def hard := peak J / 1536
/-- Subtract H(label | full word) to obtain maximum conditional mutual information. -/
def soft := (peak J - total J full) / 1536
def rate (cost : Joint → ℝ) (ε : ℝ) := sInf {r | ∃ W : Joint, sep W ≤ ε ∧ cost W = r}

lemma soft_nonneg : 0 ≤ soft J := by
  apply div_nonneg _ (by norm_num)
  apply sub_nonneg.mpr
  refine le_trans ?_ (le_max_left _ _)
  apply sum_le_sum
  intro z _
  have h := J.nonneg z
  generalize J.w z = v at *
  obtain ⟨a,b,c,d,e⟩ := v
  obtain ⟨_,hb,_,_,he⟩ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e := h
  have m := merge (s := 128) (t := 384) (by norm_num) (by norm_num) hb he
  norm_num at m
  simp only [full, v₁, view]
  linarith

/-- Channel: 000 goes to the second component's label with probability 3/768. -/
def witness : Joint where
  n := 2
  w i := if i = 0 then (765,0,0,0,0) else (3,128,128,128,384)
  nonneg i := by
    split <;> norm_num [Prod.le_def]
  marginal := by
    norm_num [Fin.sum_univ_two, law, Prod.mk_add_mk]

lemma witness_total (f : Col → ℝ) : total witness f = f (765,0,0,0,0) + f (3,128,128,128,384) := by
  change (∑ i : Fin 2, f (if i = 0 then (765,0,0,0,0) else (3,128,128,128,384))) = _
  norm_num [Fin.sum_univ_two]

lemma witness_soft : soft witness = 0 := by
  norm_num [soft, peak, witness_total, full, v₁, v₂, v₃, view, k]

-- Clear the logarithms by exponentiating. Both comparisons use exact integer powers.
private lemma split_gap : tc (3,128,128,128,384) < tc (0,128,128,128,384) := by
  have h := Real.log_lt_log (x := 771^514 * 128^128 * 3) (y := 768^512 * 131^131)
    (by positivity) (by exact_mod_cast (show (771:ℕ)^514 * 128^128 * 3 < 768^512 * 131^131 by decide +kernel))
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
      log_mul (by positivity) (by positivity)] at h
  simp only [Real.log_pow, Nat.cast_ofNat] at h
  norm_num [tc, bin, k]
  linarith

private lemma const_gap : tc (0,128,128,128,384) < tc law := by
  have h := Real.log_lt_log (x := 768^2 * 896^7) (y := 1536^8 * 128)
    (by positivity) (by exact_mod_cast (show (768:ℕ)^2 * 896^7 < 1536^8 * 128 by decide +kernel))
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at h
  simp only [Real.log_pow, Nat.cast_ofNat] at h
  norm_num [tc, law, bin, k]
  linarith

lemma budget : total witness tc = tc (3,128,128,128,384) := by
  have h : tc (765,0,0,0,0) = 0 := by norm_num [tc, bin, k]
  norm_num [witness_total, h]

/-- A label's contribution summed over views. -/
def charge (v : Col) := v₁ v + v₂ v + v₃ v
abbrev last (v : Col) := v.2.2.2.2

private lemma charge_lb {a b c d e : ℝ} (hn : (0 : Col) ≤ (a,b,c,d,e))
    (hu : (a,b,c,d,e) ≤ law) :
    k 768 a + k 512 (b+e) + k 512 (c+e) + k 512 (d+e) ≤ charge (a,b,c,d,e) := by
  obtain ⟨ha,hb,hc,hd,_⟩ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e := hn
  obtain ⟨ua,ub,uc,ud,_⟩ : a ≤ 768 ∧ b ≤ 128 ∧ c ≤ 128 ∧ d ≤ 128 ∧ e ≤ 384 := hu
  simp only [charge, v₁, v₂, v₃, view]
  linarith [k_nonneg ha ua, k_nonneg hb ub, k_nonneg hc uc, k_nonneg hd ud]

/-- A zero-charge column with positive 111 mass must contain every neighbour in full.
It is then either the component column or the whole law. Both overspend the budget. -/
private lemma heavy_pos (v : Col) (hn : 0 ≤ v) (hu : v ≤ law) (he : 192 ≤ last v)
    (ht : tc v ≤ total witness tc) : 0 < charge v := by
  obtain ⟨a,b,c,d,e⟩ := v
  have g := charge_lb hn hu
  obtain ⟨ha,hb,hc,hd,_⟩ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e := hn
  obtain ⟨ua,ub,uc,ud,ue⟩ : a ≤ 768 ∧ b ≤ 128 ∧ c ≤ 128 ∧ d ≤ 128 ∧ e ≤ 384 := hu
  change 192 ≤ e at he
  by_contra! h
  have ka := k_nonneg ha ua
  have kb := k_nonneg (x := b+e) (s := 512) (by linarith) (by linarith)
  have kc := k_nonneg (x := c+e) (s := 512) (by linarith) (by linarith)
  have kd := k_nonneg (x := d+e) (s := 512) (by linarith) (by linarith)
  have force (x : ℝ) (hx : 0 ≤ x) (ux : x ≤ 128) (z : k 512 (x+e) = 0) :
      x = 128 ∧ e = 384 := by
    rcases endpoints (by linarith) (by linarith) z with l|l <;> constructor <;> linarith
  obtain ⟨rfl, rfl⟩ := force b hb ub (by linarith)
  obtain ⟨rfl, _⟩ := force c hc uc (by linarith)
  obtain ⟨rfl, _⟩ := force d hd ud (by linarith)
  rw [budget] at ht
  rcases endpoints ha ua (by linarith) with rfl|rfl
  · exact split_gap.not_ge ht
  · exact (split_gap.trans const_gap).not_ge ht

@[fun_prop] private lemma cont_k {f : Col → ℝ} (s : ℝ) (hf : Continuous f) :
    Continuous fun x => k s (f x) := (hf.mul continuous_const).sub hf.mul_log

@[fun_prop] private lemma cont_bin {f g : Col → ℝ} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun x => bin (f x) (g x) := by
  unfold bin k
  have h := (hf.add hg).mul_log
  convert (h.sub hf.mul_log).sub hg.mul_log using 1
  ext x
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

private lemma heavy_min : ∃ u : ℝ, 0 < u ∧ ∀ v : Col, 0 ≤ v → v ≤ law → 192 ≤ last v →
    tc v ≤ total witness tc → u ≤ charge v := by
  have ht : Continuous tc := by
    rw [show tc = fun v : Col => tc (v.1,v.2.1,v.2.2.1,v.2.2.2.1,last v) from rfl]
    simp only [tc_chain, last]
    fun_prop
  have hc : Continuous charge := by unfold charge v₁ v₂ v₃ view; dsimp only; fun_prop
  have hl : Continuous last := by unfold last; fun_prop
  have h := (isCompact_Icc (a := (0 : Col)) (b := law)).inter_right
    ((isClosed_le (continuous_const (y := (192 : ℝ))) hl).inter
     (isClosed_le ht (continuous_const (y := total witness tc))))
  obtain ⟨v, ⟨⟨hn,hu⟩,he,hb⟩, hm⟩ := h.exists_isMinOn (by
    refine ⟨(3,128,128,128,384), ⟨?_,?_⟩, ?_, ?_⟩
    · norm_num [Prod.le_def]
    · norm_num [Prod.le_def, law]
    · change (192:ℝ) ≤ 384; norm_num
    · exact budget.symm.le) hc.continuousOn
  exact ⟨_, heavy_pos v hn hu he hb, fun _ a b c d => hm ⟨⟨a,b⟩,c,d⟩⟩

/-- If the column contains at most half of 111, its share of the {011,111} fibre
is at most 320/512. The entropy of this one fibre pays for the column's 111 mass. -/
private lemma light_lb (v : Col) (hn : 0 ≤ v) (hu : v ≤ law) (he : last v ≤ 192) :
    last v / 4 ≤ charge v := by
  obtain ⟨a,b,c,d,e⟩ := v
  have g := charge_lb hn hu
  obtain ⟨ha,hb,hc,hd,h₀⟩ : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ 0 ≤ e := hn
  obtain ⟨ua,ub,uc,ud,ue⟩ : a ≤ 768 ∧ b ≤ 128 ∧ c ≤ 128 ∧ d ≤ 128 ∧ e ≤ 384 := hu
  change e ≤ 192 at he
  change e / 4 ≤ _
  have l : e / 4 ≤ k 512 (b+e) := by
    rcases (add_nonneg hb h₀).eq_or_lt with h | h
    · rw [← h]; simp [k]; linarith
    have q := one_sub_inv_le_log_of_pos (show 0 < 512 / (b+e) by positivity)
    rw [inv_div, log_div (by norm_num) h.ne'] at q
    unfold k
    linarith [mul_le_mul_of_nonneg_left (show 1 / 4 ≤ log 512 - log (b+e) by linarith) h.le]
  linarith [k_nonneg ha ua, k_nonneg (x := c+e) (s := 512) (by linarith) (by linarith),
    k_nonneg (x := d+e) (s := 512) (by linarith) (by linarith)]

/-- A single bound works even if the 111 row is split over arbitrarily many labels. -/
lemma uniform : ∃ δ : ℝ, 0 < δ ∧ ∀ W : Joint, sep W ≤ sep witness → δ ≤ hard W := by
  obtain ⟨u,hu,H⟩ := heavy_min
  let c := min (u/384) (1/4)
  have cp : 0 < c := lt_min (by positivity) (by norm_num)
  refine ⟨c / 12, by positivity, ?_⟩
  intro W hw
  have h : total W tc ≤ total witness tc := (div_le_div_iff_of_pos_right (by norm_num : (0:ℝ) < 1536)).mp hw
  have point (z : Fin W.n) : c * last (W.w z) ≤ charge (W.w z) := by
    have hn := W.nonneg z
    have hl : W.w z ≤ law := W.marginal ▸ single_le_sum (fun i _ => W.nonneg i) (mem_univ z)
    have he : 0 ≤ last (W.w z) := hn.2.2.2.2
    rcases le_total 192 (last (W.w z)) with high | low
    · have t : tc (W.w z) ≤ total W tc :=
        single_le_sum (fun i _ => tc_nonneg _ (W.nonneg i)) (mem_univ z)
      refine le_trans ?_ (H _ hn hl high (t.trans h))
      have E : last (W.w z) ≤ 384 := hl.2.2.2.2
      have f : c ≤ u / 384 := min_le_left _ _
      linarith [mul_le_mul_of_nonneg_left E cp.le]
    · refine le_trans ?_ (light_lb _ hn hl low)
      have f : c ≤ 1/4 := min_le_right _ _
      linarith [mul_le_mul_of_nonneg_right f he]
  have row (s : Finset (Fin W.n)) : ∑ z ∈ s, last (W.w z) = last (∑ z ∈ s, W.w z) := by
    induction s using Finset.induction_on with
    | empty => simp [last]
    | @insert i s hi ih => rw [sum_insert hi, sum_insert hi, ih]; rfl
  have low := sum_le_sum (s := univ) (fun z _ => point z)
  rw [← mul_sum, row, W.marginal] at low
  have e : c * 384 ≤ total W v₁ + total W v₂ + total W v₃ := by
    unfold total
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact low
  have a : total W v₁ ≤ peak W := le_max_left _ _
  have b : total W v₂ ≤ peak W := le_trans (le_max_left _ _) (le_max_right _ _)
  have d : total W v₃ ≤ peak W := le_trans (le_max_right _ _) (le_max_right _ _)
  unfold hard
  linarith

/-- Strict comparison of the two actual infima at a nonnegative budget. -/
theorem five_state : 0 ≤ sep witness ∧ rate soft (sep witness) = 0 ∧
    0 < rate hard (sep witness) := by
  refine ⟨div_nonneg (sum_nonneg (fun i _ => tc_nonneg _ (witness.nonneg i))) (by norm_num),
    le_antisymm ?_ ?_, ?_⟩
  · refine csInf_le ⟨0, ?_⟩ ⟨witness, le_rfl, witness_soft⟩
    rintro _ ⟨W, _, rfl⟩
    exact soft_nonneg W
  · refine le_csInf ⟨_, witness, le_rfl, rfl⟩ ?_
    rintro _ ⟨W, _, rfl⟩
    exact soft_nonneg W
  · obtain ⟨δ, hd, h⟩ := uniform
    refine lt_of_lt_of_le hd (le_csInf ⟨_, witness, le_rfl, rfl⟩ ?_)
    rintro _ ⟨W, hw, rfl⟩
    exact h W hw

/-- Even a law-dependent price fails for n=3 and m=1. -/
theorem refute (C : ℝ) : ¬ ∀ ε : ℝ, 0 ≤ ε →
    rate hard (ε + C * rate soft ε) ≤ C * rate soft ε := by
  obtain ⟨he,hs,hd⟩ := five_state
  intro conjecture
  have h := conjecture _ he
  rw [hs, mul_zero, add_zero] at h
  exact hd.not_ge h

end LatentWitness
