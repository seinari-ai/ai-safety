module

public import BSG.Precision

/-! At consecutive thresholds straddling the budget, the total change in
coverage is small: sum the one-sided price comparison; the regularizing
load terms cancel exactly. Removing the two perturbations gives a `Near`
profile in the original, possibly degenerate game. -/

@[expose] public section

namespace BSG
open Arxiv.«2610.08796» Groundwork Precision

variable {g : GameInput} {q r : MatrixQ} {A t s ε : ℚ} {a : ℕ}

def allocation (g : GameInput) (A t : ℚ) (q : MatrixQ) : EquilibriumOutput :=
  (List.ofFn (cov g A t q), q)

def spent (g : GameInput) (A t : ℚ) (q : MatrixQ) := ∑ j, cov g A t q j

@[fun_prop] theorem poly_allocation {α : Type} [Enc α] {G : α → GameInput} {U V : α → ℚ}
    {Q : α → MatrixQ} (hg : PolyT G) (hu : PolyT U) (hv : PolyT V) (hq : PolyT Q) :
    PolyT fun p => allocation (G p) (U p) (V p) (Q p) := by
  have h : PolyT fun p => (Profile.targets (G p)).map fun j => coverage (U p) (V p)
      (Profile.benefit (G p) j) (load (G p).numTypes (Q p) j) := by
    unfold coverage clip; fun_prop
  exact (h.prodMk hq).congr fun p => by
    simp only [Profile.targets, MenuQuery.ofFn_range, Profile.benefit_fin]; rfl

@[fun_prop] theorem poly_spent {α : Type} [Enc α] {G : α → GameInput} {U V : α → ℚ}
    {Q : α → MatrixQ} (hg : PolyT G) (hu : PolyT U) (hv : PolyT V) (hq : PolyT Q) :
    PolyT fun p => spent (G p) (U p) (V p) (Q p) :=
  (poly_allocation hg hu hv hq).fst.sumQ.congr fun p => by rw [allocation,spent]; exact List.sum_ofFn

theorem Assignment.spent_lower (b : Assignment g q) (H : Tame g A) :
    (g.1:ℚ) ≤ spent g A (-1) q := by
  have hx (j : Fin g.numTargets) : cov g A (-1) q j = 1 := by
    apply min_eq_left
    apply le_max_of_le_right
    have hd := mul_nonneg (H.gain_nonneg j) (b.mass_nonneg j)
    exact one_le_mul_of_one_le_of_one_le H.one (by linarith only [hd])
  simp only [spent,hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
  exact Nat.cast_le.mpr H.valid.2.1

theorem Assignment.spent_upper (b : Assignment g q) (H : Tame g A) :
    spent g A A q ≤ (g.1:ℚ) := by
  have hx (j : Fin g.numTargets) : cov g A A q j = 0 := by
    have hd := (mul_le_of_le_one_right (H.gain_nonneg j) (b.mass_le H.valid j)).trans (H.gain_le j)
    exact (congrArg (min (1:ℚ)) (max_eq_left (mul_nonpos_of_nonneg_of_nonpos H.pos.le
      (sub_nonpos.mpr hd)))).trans (min_eq_right zero_le_one)
  simp only [spent,hx,Finset.sum_const_zero]; exact Nat.cast_nonneg _

private theorem Assignment.price_sum (b : Assignment g q) (v : g.Valid) (A t : ℚ) :
    (∑ j, quote g A t q j) = spent g A t q + A⁻¹ := by
  unfold quote price
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, b.mass_sum v, mul_one]; rfl

theorem Assignment.spent_step (b : Assignment g q) (c : Assignment g r) (H : Tame g a)
    (ht : (a:ℚ)*(s-t) ≤ delta g a) (hb : Responds g a t q (a * delta g a))
    (hc : Responds g a s r (a * delta g a)) :
    spent g a t q ≤ spent g a s r + (a:ℚ)⁻¹ := by
  have hd := (delta_pos H.pos g).le
  have le := b.compare c H hd ht hc (fun n _ => hb.shift H
    (hd.trans (scale_ge H.one hd n)) (mul_le_mul_of_nonneg_left (scale_ge H.one hd n) H.pos.le) r s)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun j _ => le j
  rw [Finset.sum_add_distrib, b.price_sum H.valid, c.price_sum H.valid,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, delta_scale H.pos] at hsum
  have ha := H.pos
  have hm : (g.numTargets:ℚ) * (1 / (a:ℚ)^2) ≤ (a:ℚ)⁻¹ :=
    (mul_le_mul_of_nonneg_right H.count (by positivity)).trans_eq (by field_simp)
  linarith only [hsum,hm]

private theorem ask_bounds (H : Tame g A) (b : Assignment g q) (t : ℚ)
    (i : Fin g.numTypes) (j : Fin g.numTargets) :
    cost g i j (cov g A t q j) ≤ ask g A i j (quote g A t q j) ∧
    ask g A i j (quote g A t q j) ≤ cost g i j (cov g A t q j) + (diff g i j + 2)*A⁻¹ := by
  have hv := inv_pos.mpr H.pos
  have hd := H.diff_nonneg i j
  have heq : ask g A i j (quote g A t q j) = cost g i j (cov g A t q j) +
      diff g i j * (A⁻¹ * mass g q j) + A⁻¹ * quote g A t q j := by
    unfold ask cost slope diff quote price cov; ring
  rw [heq]
  constructor
  · exact (le_add_of_nonneg_right (mul_nonneg hd (mul_nonneg hv.le (b.mass_nonneg j)))).trans
      (le_add_of_nonneg_right (mul_nonneg hv.le (H.quote_nonneg b t j)))
  · have hq : quote g A t q j ≤ 2 := by linarith only [H.quote_upper b t j,H.inv_lt]
    have hm := mul_le_of_le_one_right hv.le (b.mass_le H.valid j)
    linarith only [mul_le_mul_of_nonneg_left hq hv.le, mul_le_mul_of_nonneg_left hm hd]

private theorem defender (H : Tame g A) (t : ℚ) (q : MatrixQ) (j k : Fin g.numTargets)
    (hj : 0 < cov g A t q j) (hk : cov g A t q k < 1) :
    gain g k * mass g q k ≤ gain g j * mass g q j + A⁻¹ := by
  have hj' := lt_of_lt_of_le hj (min_le_right _ _)
  rw [lt_max_iff,or_iff_right (lt_irrefl _)] at hj'
  have hk' : A * (gain g k * mass g q k - t) < 1 := by
    unfold cov coverage clip at hk
    rw [min_lt_iff,or_iff_right (lt_irrefl _)] at hk
    exact (le_max_right _ _).trans_lt hk
  apply le_of_mul_le_mul_left _ H.pos
  rw [mul_add, mul_inv_cancel₀ H.pos.ne']
  linarith only [hj',hk']

theorem Assignment.near (b : Assignment g q) (H : Accurate g a ε)
    (hb : Responds g a t q (a * delta g a))
    (hl : (g.1:ℚ) ≤ spent g a t q) (hu : spent g a t q ≤ (g.1:ℚ) + (a:ℚ)⁻¹) :
    Near g (allocation g a t q) ε := by
  have hx (j : Fin g.numTargets) : (allocation g a t q).1[j.val]?.getD 0 = cov g a t q j := by
    simp [allocation]
  have h0 := H.toTame
  have he := (inv_pos.mpr h0.pos).le.trans H.small
  simp only [Near,hx]
  refine ⟨fun _ => ⟨clip_nonneg _,clip_le _⟩,hu.trans (add_le_add_right H.small _),
    hl.trans (le_add_of_nonneg_right he),b.nonneg,b.row,?_,?_⟩
  · intro i j k hp
    have hj := (ask_bounds h0 b t i j).1
    have hk := (ask_bounds h0 b t i k).2
    change 0 < entry q i j at hp
    linarith only [hj,hk,hb i j k hp,size_error h0.one g,H.error i k]
  · intro j k hj hk
    exact (defender h0 t q j k hj hk).trans (add_le_add_right H.small _)

end BSG
