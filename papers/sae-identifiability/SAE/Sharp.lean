import SAE.Witness

/-! Sharp phase diagram. The lower bounds apply even to a non-amortized
competitor. Attainment, and hence the optimality results, use affine JumpReLU. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE
variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P : Plant I E} {q k l : ℝ} {F : Fit I E}

namespace Plant.Slice
variable (L : P.Slice q k)

def cost (l : ℝ) := Fintype.card I * l + q * L.b + q * l * k

omit [DecidableEq I] in
theorem delta (l : ℝ) : L.cost l - P.planted q l = q * (L.b - (P.s - k) * l) := by
  unfold cost planted; ring

theorem attained {n : ℕ} (hn : (n : ℝ) = k) (l : ℝ) :
    ∃ G : Fit I E, G.Jump P ∧ G.loss P q l = L.cost l := by
  have hs : (n : ℝ) ≤ P.S.card := hn.trans_le L.ks
  obtain ⟨T, hT, hc⟩ := exists_subset_card_eq (show n ≤ P.S.card by exact_mod_cast hs)
  exact ⟨P.candidate q T L.z_ge, P.candidate_jump q hT _,
    L.candidate_loss hT (by rw [hc, hn]) l⟩

omit [DecidableEq I] in
theorem support_bound (W : P.Window q l) (hp : 0 ≤ P.phase q l) (hk : k ≤ P.s - 1) :
    P.planted q l ≤ L.cost l ∧
      (L.cost l = P.planted q l → P.phase q l = 0 ∧ k = P.s - 1) := by
  have ht := L.score_sign W.lu (show k < P.s by linarith)
  have ha : 0 < l * (P.ρ + q * l) := mul_pos W.lp
    (add_pos_of_nonneg_of_pos P.rho_nn (mul_pos W.qp W.lp))
  have hn := mul_nonneg (show 0 ≤ P.s - k - 1 by linarith) ha.le
  constructor
  · rw [← sub_nonneg, L.delta, mul_nonneg_iff_of_pos_left W.qp]
    by_contra! h; linarith [(ht.2.2.mp h)]
  · intro he
    have hz := L.delta l
    rw [he, sub_self, eq_comm, mul_eq_zero_iff_left W.qp.ne'] at hz
    have heq := ht.2.1.mp hz
    have e : (P.s - k - 1) * (l * (P.ρ + q * l)) = 0 := by linarith
    exact ⟨by linarith, by linarith [(mul_eq_zero.mp e).resolve_right ha.ne']⟩

/-- The dropped feature moves into each active decoder column. The inner
product uses the component orthogonal to that column's planted direction. -/
theorem transfer {T : Finset I} (hT : T ⊆ P.S) (hk : (T.card : ℝ) = k)
    {i j : I} (hi : i ∈ T) (hj : j ∈ P.S) (hm : j ∉ T) :
    0 < ⟪P.D j - P.ρ • P.D i, P.rotate q (pulse T L.z) i⟫_ℝ := by
  have hji : j ≠ i := by rintro rfl; contradiction
  have hp : ⟪P.D j - P.ρ • P.D i, P.D i⟫_ℝ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, P.block j hj i hji, P.self]; ring
  have hz : 0 < ⟪P.D j - P.ρ • P.D i, P.y - decode P.D (pulse T L.z)⟫_ℝ := by
    rw [inner_sub_left, real_inner_smul_left, inner_sub_right, inner_sub_right,
      P.hit_in hj, P.hit_in (hT hi), decode_pulse, real_inner_smul_right, real_inner_smul_right,
      P.block_sum hT, P.block_sum hT, if_pos hi, if_neg hm, hk]
    have h : 0 < P.B * (P.A - P.ρ * (k * L.z) + P.ρ * L.z) := by
      apply mul_pos P.B_pos; unfold A
      linarith [P.B_pos, mul_le_mul_of_nonneg_left L.kz_le P.rho_nn, mul_nonneg P.rho_nn L.zp.le]
    unfold B at h ⊢; linarith only [h]
  rw [rotate, inner_add_right, hp, zero_add, real_inner_smul_right, residual, real_inner_smul_right]
  have ht : pulse T L.z i = L.z := if_pos hi
  rw [ht]; exact mul_pos (mul_pos L.qp L.zp) (mul_pos (inv_pos.mpr (denom_pos L.qp _)) hz)

theorem absorption (H : F.Frame) (hR : H.R = P.rotate q H.t) (ht : support H.t ⊂ P.S)
    (hp : H.t = pulse (support H.t) L.z) (hk : ((support H.t).card : ℝ) = k) :
    F.Absorbs P := by
  have hpos : (0 : ℝ) < (support H.t).card := hk.symm ▸ L.kp
  refine ⟨H, card_pos.mp (by exact_mod_cast hpos), ht, ?_⟩
  intro i hi j hj hm
  rw [hR, hp]; exact L.transfer ht.1 hk hi hj hm

end Plant.Slice

namespace Fit

/-- A weaker condition than recovery: every trained column is a planted ray.
There is no prescribed matching and even duplicate assignments are allowed. -/
def OnRays (F : Fit I E) (P : Plant I E) : Prop :=
  ∀ j, ∃ i, ∃ a : ℝ, 0 < a ∧ F.atom j = a • P.D i

omit [Fintype I] in
theorem Recovers.onRays (h : F.Recovers P) : F.OnRays P := by
  obtain ⟨H, hr, _⟩ := h
  intro j; obtain ⟨i, rfl⟩ := H.e.surjective j
  refine ⟨i, (H.a i)⁻¹, inv_pos.mpr (H.pos i), ?_⟩
  rw [← hr, Frame.R, inv_smul_smul₀ (H.pos i).ne']

theorem Absorbs.offRays (h : F.Absorbs P) (W : P.Window q l) (he : F.loss P q l ≤ P.planted q l) :
    ¬ F.OnRays P := by
  intro hr
  obtain ⟨H, ⟨i, hi⟩, hT, hm⟩ := h
  obtain ⟨j, hj, hj'⟩ := exists_of_ssubset hT
  obtain ⟨r, a, ha, hcol⟩ := hr (H.e i)
  have hu : H.R i = (H.a i * a) • P.D r := by rw [Frame.R, hcol, smul_smul]
  have hir : i ≠ r := by
    rintro rfl
    have hji : j ≠ i := by rintro rfl; contradiction
    have hpos := hm i hi j hj hj'
    rw [hu, real_inner_smul_right, inner_sub_left, real_inner_smul_left,
      P.self, P.block j hj i hji] at hpos; linarith
  have hlo := P.collision hir (P.D r) (mul_pos (H.pos i) ha) zero_lt_one
  rw [one_smul, sub_self, energy_zero, add_zero, ← hu] at hlo
  have hsum := single_le_sum (s := univ) (f := fun u => energy (P.D u - H.R u))
    (fun _ _ => energy_nn _) (mem_univ i)
  have hp := (F.localization P W he).2.1
  rw [← H.joint_card] at hp
  have hc : (1 : ℝ) ≤ (support H.t).card := by exact_mod_cast hp
  rw [H.loss_eq, Plant.planted, Plant.risk] at he
  linarith only [he, hsum, hlo, W.clash, mul_le_mul_of_nonneg_left hc (mul_pos W.qp W.lp).le,
    mul_nonneg W.qp.le (energy_nn (P.y - decode H.R H.t))]

theorem Optimal.sublevel (h : F.Optimal P q l) (hq : 0 < q) : F.loss P q l ≤ P.planted q l := by
  obtain ⟨G, hg, _, he⟩ := P.planted_fit hq l
  exact (h.2 G hg).trans_eq he

/-- Every optimum is one of the explicit rotated fits in the canonical chart. -/
theorem Optimal.normalForm (h : F.Optimal P q l) (W : P.Window q l) :
    ∃ (H : F.Frame) (L : P.Slice q (support H.t).card),
      F.loss P q l = L.cost l ∧ H.R = P.rotate q H.t ∧
      support H.t ⊆ P.S ∧ H.t = pulse (support H.t) L.z := by
  obtain ⟨⟨H⟩, hp, hs⟩ := F.localization P W (h.sublevel W.qp)
  rw [← H.joint_card] at hp hs
  let L := P.slice W.qp (show (0 : ℝ) < (support H.t).card by exact_mod_cast hp)
    (by unfold Plant.s; exact_mod_cast hs)
  obtain ⟨G, hg, he⟩ := L.attained rfl l
  have hcost : F.loss P q l = L.cost l := le_antisymm ((h.2 G hg).trans_eq he) (H.slice_le L rfl l)
  exact ⟨H, L, hcost, H.slice_eq L rfl l hcost.symm⟩

theorem Optimal.dichotomy (h : F.Optimal P q l) (W : P.Window q l) :
    (F.Recovers P ∧ F.loss P q l = P.planted q l) ∨
    (F.Absorbs P ∧ ¬ F.OnRays P ∧ P.phase q l ≤ 0) := by
  obtain ⟨H, L, he, hr, ht, hp⟩ := h.normalForm W
  have hle := h.sublevel W.qp
  rcases eq_or_ssubset_of_subset ht with hfull | hsub
  · left
    have hs : ((support H.t).card : ℝ) = P.s := by rw [hfull]; rfl
    have hb : L.b = 0 := by
      have hz := mul_le_mul_of_nonneg_left L.z_ge (mul_pos L.kp P.A_pos).le
      linarith only [L.row, hz, L.bn, congrArg (fun x => x * P.A) hs]
    have hz : L.z = 1 := by
      have h1 := L.kz_le
      have h2 := mul_le_mul_of_nonneg_left L.z_ge L.kp.le
      apply (mul_left_cancel₀ L.kp.ne'); linarith only [hs, h1, h2]
    rw [hz, hfull] at hp; rw [hp] at hr
    refine ⟨⟨H, ?_, hp⟩, ?_⟩
    · rw [hr]; ext i; simp [Plant.rotate, Plant.residual, P.ground.2]
    · rw [he, Plant.Slice.cost, hb, hs, Plant.planted]; ring
  · right
    have hab := L.absorption H hr hsub hp rfl
    refine ⟨hab, hab.offRays W hle, ?_⟩
    by_contra! hx
    have hk : ((support H.t).card : ℝ) ≤ P.s - 1 := by
      rw [le_sub_iff_add_le, Plant.s]; exact_mod_cast card_lt_card hsub
    obtain ⟨h1, h2⟩ := L.support_bound W hx.le hk
    exact hx.ne' (h2 (le_antisymm (he.symm.trans_le hle) h1)).1

end Fit

namespace Plant
variable (P)

/-- Finite minimization over the attainable costs for 1 ≤ k ≤ s. This proves
existence for a discontinuous, noncompact optimization problem. -/
theorem optimum (W : P.Window q l) :
    ∃ F : Fit I E, F.Optimal P q l ∧ ∀ G : Fit I E, F.loss P q l ≤ G.loss P q l := by
  let mode (i : Fin P.S.card) := P.slice W.qp (show (0 : ℝ) < ↑(i.val + 1) by positivity)
    (by unfold s; exact_mod_cast i.isLt)
  let J (i : Fin P.S.card) := (mode i).cost l
  have hne : (univ : Finset (Fin P.S.card)).Nonempty :=
    ⟨⟨0, by linarith [P.many]⟩, mem_univ _⟩
  obtain ⟨i, _, hmin⟩ := exists_min_image univ J hne
  obtain ⟨F, hj, he⟩ := (mode i).attained (n := i.val + 1) rfl l
  have hlow (G : Fit I E) (hG : G.loss P q l ≤ P.planted q l) : F.loss P q l ≤ G.loss P q l := by
    obtain ⟨⟨H⟩, hp, hs⟩ := G.localization P W hG
    rw [← H.joint_card] at hp hs
    let j : Fin P.S.card := ⟨(support H.t).card - 1, by omega⟩
    have hk : (support H.t).card = j.val + 1 := by dsimp [j]; omega
    exact he.trans_le ((hmin j (mem_univ _)).trans (H.slice_le (mode j) (by rw [hk]) l))
  obtain ⟨G, _, _, hg⟩ := P.planted_fit W.qp l
  have hfree (V : Fit I E) : F.loss P q l ≤ V.loss P q l := by
    rcases le_total (V.loss P q l) (P.planted q l) with h | h
    · exact hlow V h
    · exact (hlow G hg.le).trans (hg.trans_le h)
  exact ⟨F, ⟨hj, fun V _ => hfree V⟩, hfree⟩

/-- Below or at the transition no competitor has strictly lower loss. -/
theorem planted_min (W : P.Window q l) (hp : 0 ≤ P.phase q l) (G : Fit I E) :
    P.planted q l ≤ G.loss P q l := by
  by_contra! he
  obtain ⟨⟨H⟩, hn, hs⟩ := G.localization P W he.le
  rw [← H.joint_card] at hn hs
  rcases hs.eq_or_lt with h | h
  · have ht := H.slice_le (P.full W.qp) (by rw [h]; rfl) l
    change _ + q * 0 + _ ≤ _ at ht
    unfold planted at he; linarith only [he, ht]
  · let L := P.slice W.qp (show (0 : ℝ) < (support H.t).card by exact_mod_cast hn)
      (by unfold s; exact_mod_cast hs)
    have hk : ((support H.t).card : ℝ) ≤ P.s - 1 := by
      rw [le_sub_iff_add_le, s]; exact_mod_cast h
    exact (not_lt.mpr ((L.support_bound W hp hk).1.trans (H.slice_le L rfl l))) he

/-- Every choice of the first silent feature gives an explicit counterfit. -/
theorem first_drop (W : P.Window q l) {i : I} (hi : i ∈ P.S) :
    ∃ G : Fit I E, G.Jump P ∧ G.Absorbs P ∧
      (G.loss P q l < P.planted q l ↔ P.phase q l < 0) ∧
      (G.loss P q l = P.planted q l ↔ P.phase q l = 0) := by
  let T := P.S.erase i
  have hT : T ⊂ P.S := erase_ssubset hi
  have hk : (T.card : ℝ) = P.s - 1 := by
    unfold T s; rw [card_erase_of_mem hi, Nat.cast_sub (by linarith [P.many]), Nat.cast_one]
  let L := P.slice W.qp (show 0 < P.s - 1 by linarith [P.s_ge]) (by linarith)
  let H := P.chart q T L.z_ge
  have ht : support H.t = T := by rw [show H = _ from rfl, chart_t, support_pulse T L.zp.ne']
  refine ⟨P.candidate q T L.z_ge, P.candidate_jump q hT.1 _,
    L.absorption H ?_ (by rw [ht]; exact hT) ?_ (by rw [ht, hk]), ?_⟩
  · exact (P.chart_R q T L.z_ge).trans (by rw [show H = P.chart q T L.z_ge from rfl, chart_t])
  · rw [ht]; exact P.chart_t _ _ _
  · rw [L.candidate_loss hT.1 hk]
    change (L.cost l < _ ↔ _) ∧ (L.cost l = _ ↔ _)
    have hs := L.score_sign W.lu (show P.s - 1 < P.s by linarith)
    rw [show P.s - (P.s - 1) - 1 = 0 by ring, zero_mul, zero_mul, add_zero] at hs
    rw [← sub_neg, L.delta, ← sub_eq_zero (a := L.cost l), L.delta, mul_eq_zero_iff_left W.qp.ne']
    rw [← mul_zero q, mul_lt_mul_iff_right₀ W.qp, mul_zero]
    exact ⟨hs.2.2, hs.2.1⟩

theorem recovering (W : P.Window q l) (h : 0 < P.phase q l) (F : Fit I E)
    (hf : F.Optimal P q l) : F.Recovers P ∧ F.loss P q l = P.planted q l := by
  rcases hf.dichotomy W with hrec | hab
  · exact hrec
  · exact (not_lt.mpr hab.2.2 h).elim

theorem coexistence (W : P.Window q l) (h : P.phase q l = 0) :
    (∃ F : Fit I E, F.Optimal P q l ∧ F.Recovers P) ∧
    (∃ G : Fit I E, G.Optimal P q l ∧ G.Absorbs P ∧ ¬ G.OnRays P) := by
  obtain ⟨F, hf, hr, he⟩ := P.planted_fit W.qp l
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < P.S.card by linarith [P.many])
  obtain ⟨G, hg, ha, _, ht⟩ := P.first_drop W hi
  have heq := ht.mpr h
  exact ⟨⟨F, ⟨hf, fun V _ => he.trans_le (P.planted_min W h.ge V)⟩, hr⟩,
    ⟨G, ⟨hg, fun V _ => heq.trans_le (P.planted_min W h.ge V)⟩, ha, ha.offRays W heq.le⟩⟩

theorem absorbing (W : P.Window q l) (h : P.phase q l < 0) (F : Fit I E)
    (hf : F.Optimal P q l) : F.loss P q l < P.planted q l ∧ F.Absorbs P ∧ ¬ F.OnRays P := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < P.S.card by linarith [P.many])
  obtain ⟨G, hg, _, ht, _⟩ := P.first_drop W hi
  have he := (hf.2 G hg).trans_lt (ht.mpr h)
  rcases hf.dichotomy W with hrec | hab
  · exact (he.ne hrec.2).elim
  · exact ⟨he, hab.1, hab.2.1⟩

/-- An iff in raw co-occurrence mass. The existence conjunct prevents vacuous
all-optima conclusions. Width is exactly `Fintype.card I`. -/
theorem exact_phase (W : P.Window q l) :
    (∃ F : Fit I E, F.Optimal P q l) ∧
    ((∀ F : Fit I E, F.Optimal P q l → F.Recovers P) ↔ q < P.criticalMass l) ∧
    ((∀ F : Fit I E, F.Optimal P q l → F.Absorbs P) ↔ P.criticalMass l < q) := by
  obtain ⟨F, hF, _⟩ := P.optimum W
  have hp : 0 < l * (P.s * P.A - l) := mul_pos W.lp (by nlinarith [P.s_ge, P.A_ge, W.lu])
  have hsign := P.phase_factor (q := q) W.lp W.lu
  refine ⟨⟨F, hF⟩, ?_⟩
  rcases lt_trichotomy q (P.criticalMass l) with h | h | h
  · have hpos : 0 < P.phase q l := by rw [hsign]; exact mul_pos (sub_pos.mpr h) hp
    have hall := fun G hg => (P.recovering W hpos G hg).1
    refine ⟨iff_of_true hall h, iff_of_false ?_ (not_lt.mpr h.le)⟩
    intro ha; exact (ha F hF).offRays W (hF.sublevel W.qp) (hall F hF).onRays
  · have he : P.phase q l = 0 := by rw [hsign, h, sub_self, zero_mul]
    obtain ⟨⟨G, hg, hr⟩, ⟨V, hv, _, hn⟩⟩ := P.coexistence W he
    exact ⟨iff_of_false (fun ha => hn (ha V hv).onRays) h.not_lt,
      iff_of_false (fun ha => (ha G hg).offRays W (hg.sublevel W.qp) hr.onRays) h.symm.not_lt⟩
  · have hneg : P.phase q l < 0 := by rw [hsign]; exact mul_neg_of_neg_of_pos (sub_neg.mpr h) hp
    exact ⟨iff_of_false (fun hr => (P.absorbing W hneg F hF).2.2 (hr F hF).onRays) (not_lt.mpr h.le),
      iff_of_true (fun G hg => (P.absorbing W hneg G hg).2.1) h⟩

end Plant
end SAE
