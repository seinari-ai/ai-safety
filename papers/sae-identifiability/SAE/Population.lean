import SAE.Geometry

/-! Singleton separation: the planted loss budget forces a bijection between
anchors and latents. This is a conclusion about competitors, not a restriction
on the parameter space. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE
variable {I E : Type*} [Fintype I] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem decode_empty (D : I → E) {t : I → ℝ} (h : (support t).card = 0) : decode D t = 0 := by
  rw [decode, ← sum_support t _ (by intro i hi; simp [hi]), card_eq_zero.mp h, sum_empty]

theorem decode_single (D : I → E) {t : I → ℝ} {j : I} (h : support t = {j}) :
    decode D t = t j • D j := by
  rw [decode, ← sum_support t _ (by intro i hi; simp [hi]), h, sum_singleton]

namespace Plant
variable (P : Plant I E)

/-- A sufficient singleton-separation window. Its interior allows both signs
of the phase polynomial. No condition below is placed on trained weights. -/
structure Window (q l : ℝ) : Prop where
  qp : 0 < q
  lp : 0 < l
  lu : l < 1
  multi : q * (P.s - 1) < 1
  blank : q * (P.s - 1) * l < 1 - l
  clash : q * (P.s - 1) * l < 1 - P.μ

def planted (q l : ℝ) := Fintype.card I * l + q * (P.s * l)

omit [Fintype I] in
private theorem pair_energy (x y : E) (a b : ℝ) :
    (a^2 + b^2) * (energy x + energy y) =
      energy (b • x - a • y) + energy (a • x + b • y) := by
  simp only [energy, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right]; ring

/- Price of fitting two distinct unit anchors with one learned direction. -/
omit [Fintype I] in
theorem collision {i j : I} (hne : i ≠ j) (u : E) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    1 - P.μ ≤ energy (P.D i - a • u) + energy (P.D j - b • u) := by
  apply (mul_le_mul_iff_right₀ (show 0 < a^2 + b^2 by positivity)).mp
  rw [pair_energy, show b • (P.D i - a • u) - a • (P.D j - b • u) =
    b • P.D i - a • P.D j by module]
  apply le_add_of_le_of_nonneg _ (energy_nn _)
  rw [energy_sub, energy_smul, energy_smul, P.unit, P.unit, real_inner_smul_left, real_inner_smul_right]
  have hm := mul_nonneg (P.rho_nn.trans P.rho_le) (sq_nonneg (a - b))
  linarith only [hm, mul_le_mul_of_nonneg_left (P.hi i j hne) (mul_pos ha hb).le]

end Plant

namespace Fit
variable (F : Fit I E) (P : Plant I E) {q l : ℝ}

def errors := ∑ i, energy (P.D i - decode F.atom (F.anchor i))

theorem errors_nn : 0 ≤ F.errors P := sum_nonneg fun _ _ => energy_nn _

def excess (l : ℝ) (i : I) := l0Loss F.atom (P.D i) (F.anchor i) l - l

/-- Zero-firing and multi-firing rows cost at least 1−λ and λ respectively. -/
theorem excess_nn (hl : 0 ≤ l) (hu : l ≤ 1) (i : I) : 0 ≤ F.excess P l i := by
  unfold excess l0Loss
  by_cases h : (support (F.anchor i)).card = 0
  · rw [decode_empty F.atom h, h, sub_zero, P.unit]; simp; linarith
  · have hc : (1 : ℝ) ≤ (support (F.anchor i)).card := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    linarith [mul_le_mul_of_nonneg_left hc hl, energy_nn (P.D i - decode F.atom (F.anchor i))]

theorem decomposition (q l : ℝ) : F.loss P q l = Fintype.card I * l +
    (∑ i, F.excess P l i) + q * (energy (P.y - decode F.atom F.joint) + l * (support F.joint).card) := by
  simp only [loss, excess, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, l0Loss]; ring

variable [DecidableEq I]

def Merges : Prop := ∃ i j u, i ≠ j ∧ support (F.anchor i) = {u} ∧ support (F.anchor j) = {u}

theorem assignment (h : ∀ i, (support (F.anchor i)).card = 1) :
    Nonempty F.Frame ∨ (F.Merges ∧ 1 - P.μ ≤ F.errors P) := by
  choose p hp using fun i => card_eq_one.mp (h i)
  have pos (i : I) : 0 < F.anchor i (p i) := (F.anchor_nn i (p i)).lt_of_ne
    (Ne.symm (mem_support.mp (by rw [hp]; exact mem_singleton_self _)))
  by_cases hinj : Function.Injective p
  case neg =>
    unfold Function.Injective at hinj
    push Not at hinj
    obtain ⟨i, j, he, hij⟩ := hinj
    have lo := P.collision hij (F.atom (p i)) (pos i) (pos j)
    have hpair : energy (P.D i - decode F.atom (F.anchor i)) +
        energy (P.D j - decode F.atom (F.anchor j)) ≤ F.errors P := by
      have hsub := sum_le_sum_of_subset_of_nonneg (f := fun k => energy (P.D k - decode F.atom (F.anchor k)))
        (subset_univ ({i,j} : Finset I)) (fun _ _ _ => energy_nn _)
      rw [sum_pair hij] at hsub; exact hsub
    rw [decode_single _ (hp i), decode_single _ (hp j), ← he] at hpair
    rw [← he] at lo
    exact .inr ⟨⟨i, j, p i, hij, hp i, by rw [hp, he]⟩, lo.trans hpair⟩
  left
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card p).mpr ⟨hinj, rfl⟩)
  refine ⟨⟨e, fun i => F.anchor i (p i), pos, ?_⟩⟩
  intro i j
  change F.anchor i (p j) = _
  by_cases he : i = j
  · subst j; simp
  · rw [if_neg he]; by_contra hn
    have hm := mem_support.mpr hn
    rw [hp, mem_singleton] at hm; exact he (hinj hm.symm)

/-- All fits in the planted sublevel set enter the singleton chart. -/
theorem localization (W : P.Window q l) (h : F.loss P q l ≤ P.planted q l) :
    Nonempty F.Frame ∧ 0 < (support F.joint).card ∧ (support F.joint).card ≤ P.S.card := by
  rw [F.decomposition, Plant.planted] at h
  have nn := F.excess_nn P W.lp.le W.lu.le
  have hn := sum_nonneg (s := univ) (fun i _ => nn i)
  have hr := mul_nonneg W.qp.le (energy_nn (P.y - decode F.atom F.joint))
  have hp : 0 < (support F.joint).card := by
    by_contra! hnz
    have hz := Nat.eq_zero_of_le_zero hnz
    rw [decode_empty _ hz, hz, sub_zero, P.energy_y, Nat.cast_zero, mul_zero, add_zero] at h
    have he := mul_lt_mul_of_pos_left (show l < P.A from W.lu.trans_le P.A_ge)
      (show 0 < q * P.s from mul_pos W.qp (by linarith [P.s_ge]))
    linarith only [hn, h, he]
  have hs : ((support F.joint).card : ℝ) ≤ P.s := by
    apply (mul_le_mul_iff_right₀ (mul_pos W.qp W.lp)).mp
    linarith only [h, hr, hn]
  have hc : (1 : ℝ) ≤ (support F.joint).card := by exact_mod_cast hp
  have hem : ∑ i, F.excess P l i ≤ q * (P.s - 1) * l := by
    linarith only [h, hr, mul_le_mul_of_nonneg_left hc (mul_pos W.qp W.lp).le]
  have one (i : I) : (support (F.anchor i)).card = 1 := by
    have hu := (single_le_sum (s := univ) (fun j _ => nn j) (mem_univ i)).trans hem
    unfold excess l0Loss at hu
    by_cases hz : (support (F.anchor i)).card = 0
    · rw [decode_empty _ hz, hz, sub_zero, P.unit, Nat.cast_zero] at hu
      linarith only [hu, W.blank]
    by_contra hne
    have two : (2 : ℝ) ≤ (support (F.anchor i)).card := by
      exact_mod_cast (show 2 ≤ (support (F.anchor i)).card by omega)
    linarith only [hu,
      mul_le_mul_of_nonneg_left two W.lp.le, energy_nn (P.D i - decode F.atom (F.anchor i)),
      mul_lt_mul_of_pos_right W.multi W.lp]
  have he : F.errors P = ∑ i, F.excess P l i := by
    unfold errors excess l0Loss; simp [one]
  unfold Plant.s at hs
  have hj := (F.assignment P one).resolve_right (fun hc =>
    (he.trans_lt (hem.trans_lt W.clash)).not_ge hc.2)
  exact ⟨hj, hp, by exact_mod_cast hs⟩

namespace Frame
variable {F} (H : F.Frame)

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem row_support (i : I) : support (F.anchor i) = {H.e i} := by
  ext k; obtain ⟨j, rfl⟩ := H.e.surjective k
  rw [mem_support, H.rows, mem_singleton, H.e.injective.eq_iff]
  by_cases hj : i = j
  · subst j; rw [if_pos rfl]; simp [(H.pos i).ne']
  · rw [if_neg hj]; simp [Ne.symm hj]

theorem row_decode (i : I) : decode F.atom (F.anchor i) = H.R i := by
  rw [decode_single _ (H.row_support i), H.rows, if_pos rfl]; rfl

theorem joint_decode : decode F.atom F.joint = decode H.R H.t := by
  rw [decode, ← Equiv.sum_comp H.e (fun i => F.joint i • F.atom i), decode]
  apply sum_congr rfl; intro i _; rw [t, R, smul_smul, div_mul_cancel₀ _ (H.pos i).ne']

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
theorem joint_card : (support H.t).card = (support F.joint).card := by
  have h : (support H.t).image H.e = support F.joint := by
    ext k; obtain ⟨i, rfl⟩ := H.e.surjective k
    simp [mem_image, t, (H.pos i).ne']
  rw [← h, card_image_of_injective _ H.e.injective]

end Frame
end Fit
end SAE
