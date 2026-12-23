import ConvexReports.Rewards
import ConvexReports.Reject

/-!
# The sharp price of saving one class coordinate

With 2m classes, m ≥ 2, every linear report into fewer than 2m−1 dimensions
identifies two laws with distinct winners and top gaps at least 1/(m+2).
The 2m−2 within-group contrasts of two equal groups suffice for all gaps
strictly above 1/(m+2). Both statements concern exact conditional means.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Empirical.Margin

variable {Y E : Type*} [Fintype Y] [AddCommGroup E] [Module ℝ E]

/-- A weak lower bound on the gap to every other class. -/
def HasGap (p : Probe.Law Y) (i : Y) (g : ℝ) := ∀ k, k ≠ i → g ≤ p.p i - p.p k

private theorem round_up {a m : ℕ} :
    (0 : ℝ) ≤ ((a : ℝ) - m)^2 + (a - (m : ℝ)) := by
  by_cases h : m ≤ a
  · exact add_nonneg (sq_nonneg _) (sub_nonneg.mpr (Nat.cast_le.mpr h))
  have ha : (a : ℝ) + 1 ≤ m := by exact_mod_cast (show a + 1 ≤ m by omega)
  nlinarith [mul_nonneg (sub_nonneg.mpr ha) (show 0 ≤ (m : ℝ) - a by linarith)]

/-- A raw law consists of the positive or negative part of the kernel
vector, plus a pair of peak bonuses shared by both laws so they cancel in the difference. -/
private def boost (i j : Y) (u : Vector Y) (a b : ℝ) : Vector Y :=
  fun k => u k + (if k = i then a else 0) + (if k = j then b else 0)

omit [Fintype Y] in
private theorem boost_gap {i j : Y} {u : Vector Y} {a b g : ℝ} (hne : i ≠ j)
    (hu : ∀ k, u k ≤ u i) (hj : u j = 0) (ha : g ≤ a)
    (hb : g ≤ u i + a - b) (k : Y) (hk : k ≠ i) :
    g ≤ boost i j u a b i - boost i j u a b k := by
  simp only [boost, if_true, if_neg hne, if_neg hk]
  split
  · next h => subst k; linarith
  · linarith [hu k]

private theorem peak {s : Finset Y} {u : Vector Y}
    (hz : ∀ k, k ∉ s → u k = 0) (h : 0 < ∑ k, u k) {i : Y} (hi : ∀ k, u k ≤ u i) :
    0 < #s ∧ ∑ k, u k ≤ (#s : ℝ) * u i := by
  have he : ∑ k, u k = ∑ k ∈ s, u k :=
    (sum_subset (subset_univ s) (fun k _ hk => hz k hk)).symm
  have hb := s.sum_le_card_nsmul u (u i) (fun k _ => hi k)
  rw [nsmul_eq_mul, ← he] at hb
  refine ⟨?_, hb⟩
  by_contra! h0
  rw [Nat.eq_zero_of_le_zero h0, Nat.cast_zero, zero_mul] at hb
  exact h.not_ge hb

/-- Normalize a nonnegative vector with total m(m+2). -/
private def normalize (v : Vector Y) {D : ℝ} (hd : 0 < D) (hv : ∀ k, 0 ≤ v k)
    (hs : ∑ k, v k = D) : Probe.Law Y where
  p := D⁻¹ • v
  pos k := mul_nonneg (inv_nonneg.mpr hd.le) (hv k)
  total := by simp [← mul_sum, hs, hd.ne']

/-- A proof by counting the two sign classes, including zeros in the second. -/
theorem kernel_pair {m : ℕ} (hm : 2 ≤ m) (hk : Fintype.card Y = 2*m)
    (L : Vector Y →ₗ[ℝ] E) {x : Vector Y} (hx : x ≠ 0) (hs : ∑ k, x k = 0) (hl : L x = 0) :
    ∃ (p q : Probe.Law Y) (i j : Y), i ≠ j ∧ L p.p = L q.p ∧
      HasGap p i (1/((m : ℝ)+2)) ∧ HasGap q j (1/((m : ℝ)+2)) := by
  obtain ⟨i₀, hi₀⟩ := Bands.upward hx hs
  let : Nonempty Y := ⟨i₀⟩
  let u (k : Y) := max (x k) 0
  let v (k : Y) := max (-x k) 0
  have hu (k) : 0 ≤ u k := le_max_right _ _
  have hv (k) : 0 ≤ v k := le_max_right _ _
  have huv : u - v = x := by
    funext k; change max (x k) 0 - max (-x k) 0 = x k
    rcases le_total 0 (x k) with h|h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have eq : ∑ k, v k = ∑ k, u k := by
    rw [← huv] at hs
    simp only [Pi.sub_apply, sum_sub_distrib, sub_eq_zero] at hs
    exact hs.symm
  let s := ∑ k, u k
  have hp : 0 < s := sum_pos' (fun k _ => hu k) ⟨i₀, mem_univ _, hi₀.trans_le (le_max_left _ _)⟩
  obtain ⟨i, _, hi'⟩ := univ.exists_max_image u univ_nonempty
  obtain ⟨j, _, hj'⟩ := univ.exists_max_image v univ_nonempty
  have hi k := hi' k (mem_univ _)
  have hj k := hj' k (mem_univ _)
  have hxi : 0 < x i := by
    have h := hi₀.trans_le ((le_max_left _ _).trans (hi i₀))
    exact (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have hxj : 0 < -x j := by
    obtain ⟨k, hk'⟩ := Bands.upward (neg_ne_zero.mpr hx) (by simp [hs])
    have h := hk'.trans_le ((le_max_left _ _).trans (hj k))
    exact (lt_max_iff.mp h).resolve_right (lt_irrefl _)
  have hij : i ≠ j := by intro h; subst j; linarith
  let a := #(univ.filter fun k => 0 < x k)
  let b := #(univ.filter fun k => ¬ 0 < x k)
  have hab : a + b = 2*m := (card_filter_add_card_filter_not (s := univ) (fun k => 0 < x k)).trans hk
  have ht : (a : ℝ) + b = 2*(m : ℝ) := by exact_mod_cast hab
  obtain ⟨ha, hua⟩ := peak (s := univ.filter fun k => 0 < x k) (by
    intro k h; simp at h; exact max_eq_right h) hp hi
  obtain ⟨hb, hvb⟩ := peak (s := univ.filter fun k => ¬ 0 < x k) (by
    intro k h; simp at h; exact max_eq_right (by linarith)) (eq.symm ▸ hp) hj
  change 0 < a at ha
  change 0 < b at hb
  change s ≤ (a : ℝ) * u i at hua
  rw [eq] at hvb
  change s ≤ (b : ℝ) * v j at hvb
  let c : ℝ := a * (b : ℝ) / s
  have hc : 0 < c := by unfold c; positivity
  have hcs : c * s = (a : ℝ) * b := div_mul_cancel₀ _ hp.ne'
  have hui : (b : ℝ) ≤ c * u i := by
    apply le_of_mul_le_mul_left _ (show 0 < (a : ℝ) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hua hc.le]
  have hvj : (a : ℝ) ≤ c * v j := by
    apply le_of_mul_le_mul_left _ (show 0 < (b : ℝ) by positivity)
    nlinarith [mul_le_mul_of_nonneg_left hvb hc.le]
  let bonus (k : ℕ) := (m : ℝ) + (((k : ℝ)-m)^2 + (k-(m : ℝ)))/2
  have hbonus k : (m : ℝ) ≤ bonus k := by unfold bonus; linarith [round_up (a := k) (m := m)]
  have hsum : c * s + bonus a + bonus b = (m : ℝ) * (m+2) := by
    rw [hcs, show (b : ℝ) = 2*m - a by linarith]; unfold bonus
    rw [show (b : ℝ) = 2*m - a by linarith]; ring
  have hdif : bonus a - bonus b = (a : ℝ) - m := by
    unfold bonus; rw [show (b : ℝ) = 2*m - a by linarith]; ring
  have hpos : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  let D := (m : ℝ) * (m+2)
  have hd : 0 < D := by unfold D; positivity
  have law (f : Vector Y) (j k : Y) (l r : ℕ) (hf : ∀ y, 0 ≤ f y) (hf' : ∑ y, f y = s)
      (hz : c * s + bonus l + bonus r = D) :
      (∀ y, 0 ≤ boost j k (c • f) (bonus l) (bonus r) y) ∧
      ∑ y, boost j k (c • f) (bonus l) (bonus r) y = D := by
    constructor
    · intro y
      exact add_nonneg (add_nonneg (mul_nonneg hc.le (hf y))
        (ite_nonneg (hpos.le.trans (hbonus _)) le_rfl)) (ite_nonneg (hpos.le.trans (hbonus _)) le_rfl)
    · simpa [boost, sum_add_distrib, ← mul_sum, hf'] using hz
  obtain ⟨p₁,p₂⟩ := law u i j a b hu rfl hsum
  obtain ⟨q₁,q₂⟩ := law v j i b a hv eq (by unfold D; linarith)
  let p := normalize _ hd p₁ p₂
  let q := normalize _ hd q₁ q₂
  have gap (f : Vector Y) (j k : Y) (l r : ℕ) (hjk : j ≠ k) (hf : ∀ y, f y ≤ f j)
      (hfk : f k = 0) (hcross : (m : ℝ) ≤ c * f j + bonus l - bonus r)
      (hn hn') : HasGap (normalize (boost j k (c • f) (bonus l) (bonus r)) hd hn hn') j (1/((m : ℝ)+2)) := by
    intro y hy
    have h := boost_gap (u := c • f) hjk (fun z => mul_le_mul_of_nonneg_left (hf z) hc.le)
      (by simp [hfk]) (hbonus l) hcross y hy
    simp only [normalize, Pi.smul_apply, smul_eq_mul, ← mul_sub]
    rw [← div_eq_inv_mul]
    exact (div_le_div_iff₀ (by positivity : 0 < (m : ℝ)+2) hd).mpr (by
      unfold D; nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ (m : ℝ)+2)])
  refine ⟨p,q,i,j,hij,?_,gap u i j a b hij hi (max_eq_right (by linarith)) (by linarith) p₁ p₂,
    gap v j i b a hij.symm hj (max_eq_right (by linarith)) (by linarith) q₁ q₂⟩
  have he : boost i j (c • u) (bonus a) (bonus b) - boost j i (c • v) (bonus b) (bonus a) = c • x := by
    rw [← huv, smul_sub]
    funext k; simp only [Pi.sub_apply, boost]; ring
  simpa only [p, q, normalize, map_smul, ← mul_smul, sub_eq_zero] using
    congrArg (fun z => D⁻¹ • z) (show L (boost i j (c • u) (bonus a) (bonus b)) =
        L (boost j i (c • v) (bonus b) (bonus a)) by rw [← sub_eq_zero, ← map_sub, he, map_smul, hl, smul_zero])

/-- The lower bound applies to every decoder, including discontinuous links. -/
theorem lower [FiniteDimensional ℝ E] {m : ℕ} (hm : 2 ≤ m) (hk : Fintype.card Y = 2*m)
    (L : Vector Y →ₗ[ℝ] E) (hd : finrank ℝ E < Fintype.card Y - 1) :
    ∃ (p q : Probe.Law Y) (i j : Y), i ≠ j ∧ L p.p = L q.p ∧
      HasGap p i (1/((m : ℝ)+2)) ∧ HasGap q j (1/((m : ℝ)+2)) := by
  let : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  let M := L.comp (Bands.total Y).ker.subtype
  have hn : M.ker ≠ ⊥ := by
    intro h
    have hdim := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    rw [Bands.dim] at hdim
    exact hd.not_ge hdim
  obtain ⟨x, hx, h0⟩ := M.ker.ne_bot_iff.mp hn
  exact kernel_pair hm hk L (x := x.val) (fun h => h0 (Subtype.ext h))
    ((Bands.total_apply _).symm.trans x.property) hx

variable {J : Type*} [Fintype J]

/-- Center each group of m probabilities and multiply by m. -/
def score (p : Vector (Bool × J)) (a : Bool × J) :=
  Fintype.card J * p a - ∑ k, p (a.1,k)

/-- Sharp recovery above the threshold. -/
theorem recover (p : Probe.Law (Bool × J)) (hm : 2 ≤ Fintype.card J) (i j : Bool × J)
    (h : ∀ k, k ≠ i → 1 / ((Fintype.card J : ℝ)+2) < p.p i - p.p k) (hne : j ≠ i) :
    score p.p j < score p.p i := by
  let m := (Fintype.card J : ℝ)
  let g := 1 / (m + 2)
  have hm' : 1 < m := by unfold m; exact_mod_cast (show 1 < Fintype.card J by omega)
  have hm0 : 0 < m := by linarith
  have hg : 0 < g := by unfold g; positivity
  have eq : g * (m+2) = 1 := div_mul_cancel₀ _ (by positivity : 0 < m+2).ne'
  have gap : g < p.p i - p.p j := h j hne
  by_cases hsame : j.1 = i.1
  · unfold score; rw [hsame]
    have hlt := mul_lt_mul_of_pos_left (show p.p j < p.p i by linarith) hm0
    unfold m at hlt; linarith
  let S (b : Bool) := ∑ k, p.p (b,k)
  have total : S i.1 + S j.1 = 1 := by
    have ht := p.total
    rw [Fintype.sum_prod_type, Fintype.sum_bool] at ht
    change S true + S false = 1 at ht
    cases ei : i.1 <;> cases ej : j.1 <;> simp [ei, ej] at hsame ⊢ <;> linarith
  have other : p.p j ≤ S j.1 := single_le_sum (f := fun k => p.p (j.1,k))
    (fun k _ => p.pos _) (mem_univ j.2)
  have cap (k : J) : p.p (i.1,k) ≤ p.p i - g + (if k = i.2 then g else 0) := by
    by_cases he : k = i.2
    · simp [he]
    rw [if_neg he]
    have lt : g < p.p i - p.p (i.1,k) := h _ (fun e => he (congrArg Prod.snd e))
    linarith
  have mass : S i.1 ≤ m * (p.p i - g) + g := by
    simpa [S, m, sum_add_distrib, mul_sub] using sum_le_sum (s := univ) (fun k _ => cap k)
  change m * p.p j - S j.1 < m * p.p i - S i.1
  by_contra! bad
  have hb : g ≤ p.p j := by
    by_contra! hj
    nlinarith [mul_pos (sub_pos.mpr hm') (sub_pos.mpr hj)]
  nlinarith [mul_lt_mul_of_pos_left gap hm0]

/-- Drop one reference coordinate from each group. -/
def measure (a : J) (k : Bool × Others a) : Vector (Bool × J) →ₗ[ℝ] ℝ :=
  (LinearMap.proj (k.1,k.2.val) : Vector (Bool × J) →ₗ[ℝ] ℝ) -
    (LinearMap.proj (k.1,a) : Vector (Bool × J) →ₗ[ℝ] ℝ)

def expand (a : J) (x : Vector (Bool × Others a)) (k : Bool × J) : ℝ :=
  if h : k.2 ≠ a then x (k.1,⟨k.2,h⟩) else 0

theorem size (a : J) (hm : 2 ≤ Fintype.card J) :
    finrank ℝ (Vector (Bool × Others a)) = Fintype.card (Bool × J) - 2 := by
  have h := others_dim a
  rw [finrank_pi] at h
  rw [finrank_pi, Fintype.card_prod, Fintype.card_prod, Fintype.card_bool, h]; omega

theorem decode (a : J) (p : Vector (Bool × J)) :
    score (expand a (fun k => measure a k p)) = score p := by
  have he (k : Bool × J) : expand a (fun b => measure a b p) k = p k - p (k.1,a) := by
    obtain ⟨b,j⟩ := k
    by_cases h : j = a <;> simp [expand,measure,h]
  funext i
  simp only [score, he, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul]; ring

/-- The upper direction is a calibrated convex squared loss, also attaining the
correct decision at every minimum. -/
theorem upper {I : Type*} {P : I → Probe.Law (Bool × J)} {w : I → Bool × J}
    (a : J) (hm : 2 ≤ Fintype.card J)
    (gap : ∀ i k, k ≠ w i → 1 / ((Fintype.card J : ℝ)+2) < (P i).p (w i) - (P i).p k) :
    BothVia (fun i => (P i).p) (fun i => {w i}) (Vector (Bool × Others a)) := by
  let : Nonempty J := ⟨a⟩
  have hc (i : Bool × J) : Continuous (fun x => expand a x i) := by
    by_cases h : i.2 ≠ a
    · simp only [expand, dif_pos h]; exact continuous_apply _
    · simp only [expand, dif_neg h]; exact continuous_const
  apply reward_upper one_pos (fun i => (P i).total) (measure a) (fun x => score (expand a x))
  · intro i
    exact (continuous_const.mul (hc i)).sub (continuous_finsetSum _ (fun k _ => hc (i.1,k)))
  intro i
  rw [decode, strict_winners (recover (P i) hm (w i) · (gap i) ·)]

end ConvexReports.Empirical.Margin
#print axioms ConvexReports.Empirical.Margin.lower
#print axioms ConvexReports.Empirical.Margin.recover
#print axioms ConvexReports.Empirical.Margin.size
#print axioms ConvexReports.Empirical.Margin.decode
#print axioms ConvexReports.Empirical.Margin.upper
