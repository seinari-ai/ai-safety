import SAE.Sharp

/-! The hard cap is a different estimator. For K = 1 there is an exact
competition between absorbing the joint observation and merging two anchors.
This result needs no upper bound on the joint mass. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE
variable {I E : Type*} [Fintype I] [DecidableEq I] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P : Plant I E} {F : Fit I E} {q : ℝ}

theorem single_top {f : I → ℝ} (i : I) {c : ℝ} (hc : 0 < c) (h : f i = c)
    (ho : ∀ j, j ≠ i → f j ≤ c) : TopK 1 f (pulse {i} c) := by
  have hi : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  refine ⟨{i}, by rw [card_singleton, min_eq_left hi], ?_, ?_⟩
  · intro a ha j hj; rw [mem_singleton] at ha; rw [ha, h]; exact ho j (by simpa using hj)
  · intro j; by_cases he : j = i
    · subst j; simp [pulse, relu, h, hc.le]
    · simp [pulse, he]

namespace Fit

def TopOptimal (F : Fit I E) (P : Plant I E) (q : ℝ) (K : ℕ) :=
  F.Capped P K ∧ ∀ G : Fit I E, G.Capped P K → F.loss P q 0 ≤ G.loss P q 0

omit [DecidableEq I] in
theorem loss_zero (F : Fit I E) (P : Plant I E) (q : ℝ) :
    F.loss P q 0 = F.errors P + q * energy (P.y - decode F.atom F.joint) := by simp [loss, errors, l0Loss]

/-- Any Top-1 fit in the two-cost sublevel set either shares a singleton
slot, paying the collision cost, or has a frame and pays the rotation cost. -/
theorem top_one_cases (L : P.Slice q 1) (hf : F.Capped P 1)
    (he : F.loss P q 0 ≤ min (q * L.b) (1 - P.μ)) :
    (F.Absorbs P ∧ F.loss P q 0 = q * L.b) ∨ (F.Merges ∧ F.loss P q 0 = 1 - P.μ) := by
  obtain ⟨W, b, ha, hj⟩ := hf
  obtain ⟨hb, hc⟩ := le_min_iff.mp he
  have herr : F.errors P ≤ F.loss P q 0 := by
    rw [loss_zero]; exact le_add_of_nonneg_right (mul_nonneg L.qp.le (energy_nn _))
  have hlt : q * L.b < q * (P.s * P.A) := mul_lt_mul_of_pos_left L.b_lt L.qp
  have hs (i : I) : (support (F.anchor i)).card = 1 := by
    have hu := (ha i).sparse.2
    by_contra hne
    have hz : (support (F.anchor i)).card = 0 := by omega
    have hi := single_le_sum (s := univ) (f := fun u => energy (P.D u - decode F.atom (F.anchor u)))
      (fun _ _ => energy_nn _) (mem_univ i)
    rw [decode_empty _ hz, sub_zero, P.unit] at hi
    have gap := L.gap
    unfold Plant.B at gap
    linarith [(hi.trans herr).trans hb, P.rho_nn]
  rcases F.assignment P hs with hF | ⟨hm, hc'⟩
  · obtain ⟨H⟩ := hF
    have hk : (support H.t).card = 1 := by
      rw [H.joint_card]
      have hu := hj.sparse.2
      by_contra hn
      have hz : (support F.joint).card = 0 := by omega
      rw [F.loss_zero, decode_empty _ hz, sub_zero, P.energy_y] at hb
      linarith only [hb, hlt, F.errors_nn P]
    have hk' : ((support H.t).card : ℝ) = 1 := by exact_mod_cast hk
    have heq : F.loss P q 0 = q * L.b := le_antisymm hb (by simpa using H.slice_le L hk' 0)
    obtain ⟨hr, ht, ht'⟩ := H.slice_eq L hk' 0 (by simp [heq])
    have hsub : support H.t ⊂ P.S := ⟨ht, by
      intro he'; have := card_le_card he'; linarith [P.many]⟩
    exact .inl ⟨L.absorption H hr hsub ht' hk', heq⟩
  · exact .inr ⟨hm, le_antisymm hc (hc'.trans herr)⟩

end Fit

namespace Plant
variable (P)

theorem top_rotate (L : P.Slice q 1) :
    ∃ F : Fit I E, F.Capped P 1 ∧ F.Absorbs P ∧ F.loss P q 0 = q * L.b := by
  obtain ⟨i, hi⟩ := card_pos.mp (show 0 < P.S.card by linarith [P.many])
  have hs : ({i} : Finset I) ⊆ P.S := singleton_subset_iff.mpr hi
  have hk : (({i} : Finset I).card : ℝ) = 1 := by simp
  let G := P.candidate q {i} L.z_ge
  let H := P.chart q {i} L.z_ge
  have ht : support H.t = {i} := by dsimp [H]; rw [chart_t, support_pulse _ L.zp.ne']
  refine ⟨G, ?_, L.absorption H ?_ ?_ ?_ ?_, ?_⟩
  · choose w b hw using P.scores hs L.z_ge
    refine ⟨w, b, ?_, ?_⟩
    · intro j
      have hc : G.anchor j = pulse {j} 1 := by ext u; simp [G, candidate, pulse, eq_comm]
      rw [hc]; exact single_top j zero_lt_one (hw j).1 (fun u hu => ((hw u).2.1 j (Ne.symm hu)).le)
    · apply single_top i L.zp
      · simpa [pulse] using (hw i).2.2
      · intro j hj; rw [(hw j).2.2]; simpa [pulse, hj] using L.zp.le
  · dsimp [H]; rw [chart_t, chart_R]
  · rw [ht]; exact ⟨hs, by
      intro h; have h' := card_le_card h; rw [card_singleton] at h'; linarith [P.many]⟩
  · rw [ht]; exact P.chart_t _ _ _
  · rw [ht, hk]
  · simpa [G] using L.candidate_loss hs hk 0

/-- Store y exactly, and replace the closest distinct pair by its midpoint. -/
def pairFit (a b : I) : Fit I E where
  atom := fun i => if i = a then (1/2 : ℝ) • (P.D a + P.D b) else
    if i = b then (2 * P.A)⁻¹ • P.y else P.D i
  anchor := fun i => pulse {if i = b then a else i} 1
  joint := pulse {b} (2 * P.A)
  anchor_nn := by intros; unfold pulse; split_ifs <;> norm_num
  joint_nn := by intro; unfold pulse; split <;> linarith [P.A_pos]

theorem pair_loss {a b : I} (hab : a ≠ b) (hμ : ⟪P.D a, P.D b⟫_ℝ = P.μ) (q : ℝ) :
    (P.pairFit a b).loss P q 0 = 1 - P.μ := by
  have hpen (i : I) : energy (P.D i - decode (P.pairFit a b).atom ((P.pairFit a b).anchor i)) =
      (if i = a then (1 - P.μ)/2 else 0) + if i = b then (1 - P.μ)/2 else 0 := by
    simp only [pairFit, decode_pulse, sum_singleton, one_smul]
    by_cases hi : i = a
    · subst i; simp only [if_neg hab, if_true]
      rw [show P.D a - (1/2 : ℝ) • (P.D a + P.D b) = (1/2 : ℝ) • (P.D a - P.D b) by module,
        energy_smul, energy_sub, P.unit, P.unit, hμ]; ring
    by_cases hj : i = b
    · subst i; simp only [if_true, if_neg hi]
      rw [show P.D b - (1/2 : ℝ) • (P.D a + P.D b) = (-1/2 : ℝ) • (P.D a - P.D b) by module,
        energy_smul, energy_sub, P.unit, P.unit, hμ]; ring
    · simp [hi, hj]
  have hy : decode (P.pairFit a b).atom (P.pairFit a b).joint = P.y := by
    simp only [pairFit, decode_pulse, sum_singleton, if_neg (Ne.symm hab), if_true]
    exact smul_inv_smul₀ (mul_pos zero_lt_two P.A_pos).ne' _
  rw [Fit.loss_zero, hy, sub_self, energy_zero, mul_zero, add_zero, Fit.errors]
  simp_rw [hpen, sum_add_distrib]; simp

/-- A single affine scoring matrix realizes the merge, including ties. -/
theorem pair_capped {a b : I} (hab : a ≠ b) (hμ : ⟪P.D a, P.D b⟫_ℝ = P.μ) :
    (P.pairFit a b).Capped P 1 := by
  let r := (2 * P.A) / (P.s * P.A - P.A)
  let v := (1 + P.μ)⁻¹ • (P.D a + P.D b)
  let W (j : I) := if j = a then v else if j = b then r • P.y else P.D j
  let B (j : I) := if j = b then -(r * P.A) else 0
  have hp : 0 < 1 + P.μ := by linarith [P.rho_nn, P.rho_le]
  have hd : 0 < P.s * P.A - P.A := by nlinarith [P.s_ge, P.A_pos]
  have hr := div_pos (mul_pos zero_lt_two P.A_pos) hd
  have hba := Ne.symm hab
  have h1 : ⟪v, P.D a⟫_ℝ = 1 := by
    unfold v; rw [real_inner_smul_left, inner_add_left, P.self, real_inner_comm (P.D a), hμ,
      inv_mul_cancel₀ hp.ne']
  have h2 : ⟪v, P.D b⟫_ℝ = 1 := by
    unfold v; rw [real_inner_smul_left, inner_add_left, P.self, hμ, add_comm P.μ, inv_mul_cancel₀ hp.ne']
  have upper (j i : I) : ⟪W j, P.D i⟫_ℝ + B j ≤ 1 := by
    unfold W B
    by_cases ha : j = a
    · subst j; rw [if_pos rfl, if_neg hab, add_zero]
      by_cases ia : i = a
      · exact ia ▸ h1.le
      by_cases ib : i = b
      · exact ib ▸ h2.le
      unfold v; rw [real_inner_smul_left, inner_add_left, inv_mul_le_iff₀ hp]
      linarith [P.hi a i (Ne.symm ia), P.hi b i (Ne.symm ib), P.mu_lt]
    rw [if_neg ha]
    by_cases hb : j = b
    · rw [if_pos hb, if_pos hb, real_inner_smul_left, real_inner_comm _ P.y]
      linarith [mul_le_mul_of_nonneg_left (P.hit_le i) hr.le]
    rw [if_neg hb, if_neg hb, add_zero]
    by_cases he : j = i
    · subst j; exact (P.self i).le
    · exact (P.hi j i he).trans P.mu_lt.le
  refine ⟨W, B, ?_, ?_⟩
  · intro i
    apply single_top _ zero_lt_one _ (fun j _ => upper j i)
    by_cases hb : i = b
    · subst i; simp only [W, B, if_true, if_neg hab, h2, add_zero]
    rw [if_neg hb]; by_cases ha : i = a
    · subst i; simp only [W, B, if_true, if_neg hab, h1, add_zero]
    · simp only [W, B, if_neg ha, if_neg hb, P.self, add_zero]
  · apply single_top b (mul_pos zero_lt_two P.A_pos)
    · simp only [W, B, if_neg hba, if_true, real_inner_smul_left]
      rw [show ⟪P.y, P.y⟫_ℝ = _ from P.energy_y]
      linarith only [show r * (P.s * P.A - P.A) = 2 * P.A from div_mul_cancel₀ _ hd.ne']
    intro j hj
    unfold W B; rw [if_neg hj, if_neg hj, add_zero]
    split
    · unfold v; rw [real_inner_smul_left, inner_add_left, inv_mul_le_iff₀ hp]
      linarith [P.hit_le a, P.hit_le b, mul_nonneg (P.rho_nn.trans P.rho_le) P.A_pos.le]
    · linarith [P.hit_le j, P.A_pos]

def topPhase (q : ℝ) := q * P.A * (P.s * P.μ - P.A) - P.μ * (1 - P.μ)

omit [Fintype I] [DecidableEq I] in
theorem top_sign (L : P.Slice q 1) :
    (q * L.b < 1 - P.μ ↔ P.topPhase q < 0) ∧
    (q * L.b = 1 - P.μ ↔ P.topPhase q = 0) ∧
    (1 - P.μ < q * L.b ↔ 0 < P.topPhase q) := by
  have hp := add_pos_of_pos_of_nonneg (mul_pos L.qp (sub_pos.mpr L.b_lt))
    (P.rho_nn.trans P.rho_le)
  have he : P.topPhase q = (q * L.b - (1 - P.μ)) * (q * (P.s * P.A - L.b) + P.μ) := by
    have hr := congrArg (fun x => q * x) L.root
    unfold topPhase; unfold B at hr; linarith only [hr]
  rw [he, ← sub_neg, ← sub_eq_zero (a := q * L.b), ← sub_pos,
    mul_eq_zero_iff_right hp.ne', mul_pos_iff_of_pos_right hp]
  have hn : ∀ x : ℝ, x * (q * (P.s * P.A - L.b) + P.μ) < 0 ↔ x < 0 := fun x => by
    constructor
    · intro h; apply (mul_lt_mul_iff_left₀ hp).mp; rwa [zero_mul]
    · exact fun h => mul_neg_of_neg_of_pos h hp
  rw [hn]; simp

/-- The minimum is the lower of the two explicit branches; all optima have
the branch's support pathology. At equality both branch witnesses attain it. -/
theorem top_one_phase {a b : I} (hab : a ≠ b) (hμ : ⟪P.D a, P.D b⟫_ℝ = P.μ)
    (L : P.Slice q 1) :
    (∃ F : Fit I E, F.TopOptimal P q 1) ∧
    (∀ F : Fit I E, F.TopOptimal P q 1 → F.loss P q 0 = min (q * L.b) (1 - P.μ) ∧
      (P.topPhase q < 0 → F.Absorbs P) ∧ (0 < P.topPhase q → F.Merges)) ∧
    (P.topPhase q = 0 → (∃ F : Fit I E, F.TopOptimal P q 1 ∧ F.Absorbs P) ∧
      ∃ G : Fit I E, G.TopOptimal P q 1 ∧ G.Merges) := by
  have lb (V : Fit I E) (hv : V.Capped P 1) : min (q * L.b) (1 - P.μ) ≤ V.loss P q 0 := by
    by_contra! he
    rcases Fit.top_one_cases L hv he.le with ⟨_, e⟩ | ⟨_, e⟩
    · exact he.not_ge (e.symm ▸ min_le_left _ _ : min (q * L.b) (1 - P.μ) ≤ V.loss P q 0)
    · exact he.not_ge (by rw [e]; exact min_le_right ..)
  obtain ⟨R, hR, ha, er⟩ := P.top_rotate L
  have hG := P.pair_capped hab hμ
  have eg := P.pair_loss hab hμ q
  have hmr : (P.pairFit a b).Merges := by
    refine ⟨a, b, a, hab, ?_, ?_⟩ <;> simp [pairFit, hab]
  have orot (hr : q * L.b ≤ 1 - P.μ) : R.TopOptimal P q 1 :=
    ⟨hR, fun V hv => er.trans_le ((min_eq_left hr).symm.trans_le (lb V hv))⟩
  have omer (hm : 1 - P.μ ≤ q * L.b) : (P.pairFit a b).TopOptimal P q 1 :=
    ⟨hG, fun V hv => eg.trans_le ((min_eq_right hm).symm.trans_le (lb V hv))⟩
  refine ⟨?_, ?_, ?_⟩
  · rcases le_total (q * L.b) (1 - P.μ) with h | h
    · exact ⟨R, orot h⟩
    · exact ⟨_, omer h⟩
  · intro V hv
    have he := le_min ((hv.2 R hR).trans_eq er) ((hv.2 _ hG).trans_eq eg)
    refine ⟨le_antisymm he (lb V hv.1), ?_⟩
    rcases Fit.top_one_cases L hv.1 he with ⟨h, e⟩ | ⟨h, e⟩
    · exact ⟨fun _ => h, fun hp => (((P.top_sign L).2.2.mpr hp).not_ge
        (e.symm.trans_le (le_min_iff.mp he).2)).elim⟩
    · exact ⟨fun hp => (((P.top_sign L).1.mpr hp).not_ge
        (e.symm.trans_le (le_min_iff.mp he).1)).elim, fun _ => h⟩
  · intro h; have hq := (P.top_sign L).2.1.mpr h
    exact ⟨⟨_, orot hq.le, ha⟩, ⟨_, omer hq.ge, hmr⟩⟩

end Plant
end SAE
