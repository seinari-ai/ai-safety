import SAE.Failure

/-! Show the firing slot actually serves the primary singleton as well. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.Graph
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : Law I E) (F : Net J E)

def Wins (i : I) (j : J) := ∀ k, k ≠ i → ⟪P.L k,F.U j⟫_ℝ < ⟪P.L i,F.U j⟫_ℝ

omit [Fintype J] in
theorem identity {i k : I} {j : J} (a : Wins P F i j) (b : Wins P F k j) : i = k := by
  by_contra h; exact (a k (Ne.symm h)).not_ge (b i h).le

theorem winner (c : ∀ i, |⟪P.L i,F.c⟫_ℝ| ≤ 27/1000) (a : Row I)
    (h : tax F (P.x a) < 12/100) :
    ∃ j, support (F.z (P.x a)) = {j} ∧ Wins P F a.1 j := by
  have s := small P F c a h le_rfl
  obtain ⟨j,hj,p,w⟩ := F.hot s.1
  refine ⟨j,hj,?_⟩
  intro k ne
  have d (i : I) : |⟪P.L i,P.x a⟫_ℝ - ⟪P.L i,F.out (P.x a)⟫_ℝ| ≤ 38/100 := by
    have v := s.2 i
    have b := abs_le.mp (c i)
    apply abs_le.mpr; constructor <;> nlinarith only [v,b]
  have r := d a.1; rw [P.main] at r
  have v : ⟪P.L k,F.out (P.x a)⟫_ℝ < ⟪P.L a.1,F.out (P.x a)⟫_ℝ := by
    linarith only [abs_le.mp r,abs_le.mp (d k),P.other _ _ ne]
  rw [w,real_inner_smul_right,real_inner_smul_right] at v
  exact lt_of_mul_lt_mul_left v p.le

theorem reuse (width : Fintype.card J ≤ Fintype.card I + 1)
    (fit : risk P F high ≤ risk P (bench P (1/10) (1/2) (by norm_num)) high + Fintype.card I / 1000) :
    ∃ S : Finset (Edge I), 67 * Fintype.card (Edge I) ≤ 100 * S.card ∧
      ∀ e ∈ S, Hits P F e ∧ support (F.z (P.y e)) = support (F.z (P.D e.1)) := by
  classical
  obtain ⟨T,t,ht⟩ := countGood P F fit
  obtain ⟨nn,c,budget'⟩ := budget P F (by linarith only [fit,rotated P])
  let A := univ.filter (fun i => tax F (P.D i) < 12/100)
  have a : 109 * Fintype.card I ≤ 120 * A.card := by
    have m (i : I) : (12/100 : ℝ) ≤ tax F (P.D i) + if i ∈ A then 12/100 else 0 := by
      have v := nn (i,none); rw [P.anchor] at v
      simp only [A, mem_filter,mem_univ,true_and]; split <;> linarith
    have s := sum_le_sum (s:=univ) (fun i _ => m i)
    rw [sum_add_distrib,← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,sum_const,
        card_univ,nsmul_eq_mul,nsmul_eq_mul] at s
    have v : 0 ≤ ∑ e : Edge I, tax F (P.y e) := sum_nonneg fun e _ => nn (e.1,some e.2)
    suffices (109:ℝ) * Fintype.card I ≤ 120 * A.card by exact_mod_cast this
    linarith only [budget',s,v]
  let B := T.filter (fun e => support (F.z (P.y e)) ≠ support (F.z (P.D e.1)))
  have ja (i : A) : ∃ j, support (F.z (P.D i.val)) = {j} ∧ Wins P F i.val j := by
    have h := (mem_filter.mp i.property).2
    simpa using winner P F c (i.val,none) (by rw [P.anchor]; exact h)
  have jb (e : B) : ∃ j, support (F.z (P.y e.val)) = {j} ∧ Wins P F e.val.1 j := by
    apply winner P F c (e.val.1,some e.val.2)
    change tax F (P.y e.val) < _
    linarith only [(ht _ (mem_filter.mp e.property).1).2]
  choose u su wu using ja
  choose v sv wv using jb
  let f : (A × R) ⊕ B → J × R := Sum.elim (fun x => (u x.1,x.2)) (fun e => (v e,e.val.2))
  have disj (i : A) (e : B) (he : u i = v e) : False := by
    have eq := identity P F (wu i) (he.symm ▸ wv e)
    apply (mem_filter.mp e.property).2
    rw [sv,← eq,su,he]
  have inj : Function.Injective f := by
    rintro (⟨i,r⟩|e) (⟨k,s⟩|d) h <;> simp only [f,Sum.elim_inl,Sum.elim_inr,Prod.mk.injEq] at h
    · have eq : i = k := Subtype.ext (identity P F (wu i) (h.1.symm ▸ wu k))
      rw [eq,h.2]
    · exact (disj i d h.1).elim
    · exact (disj k e h.1.symm).elim
    · have eq : e = d := Subtype.ext (Prod.ext (identity P F (wv e) (h.1.symm ▸ wv d)) h.2)
      rw [eq]
  have cap := Fintype.card_le_of_injective _ inj
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_coe,R,Fintype.card_fin] at cap
  have sub : B ⊆ T := filter_subset _ _
  refine ⟨T \ B,?_,?_⟩
  · simp only [Edge,Fintype.card_prod,R,Fintype.card_fin] at t ⊢
    have h := card_sdiff_add_card_eq_card sub
    have := P.size; omega
  · intro e he
    obtain ⟨inT,out⟩ := mem_sdiff.mp he
    exact ⟨(ht _ inT).1,by_contra fun h => out (mem_filter.mpr ⟨inT,h⟩)⟩

/-- Differential response for a pair decoded by projection onto one line.
The fixed-center argument in NETWORK.md supplies these hypotheses at a
matched-width optimum. Column orientation and scaling are immaterial. -/
theorem lineResponse (e : Edge I) (u : E) (unit : ‖u‖ = 1)
    (center : ‖F.c‖ ≤ 27/1000) (err : F.err (P.D e.1) ≤ 21/2000)
    (anchor : F.out (P.D e.1) = ⟪P.D e.1 - F.c,u⟫_ℝ • u)
    (joint : F.out (P.y e) = ⟪P.y e - F.c,u⟫_ℝ • u) :
    |⟪P.L (P.next e.1), (F.c + F.out (P.y e)) - (F.c + F.out (P.D e.1))⟫_ℝ| ≤
      48/1000 * P.b e.1 (some e.2) := by
  let j := P.next e.1
  let a := ⟪P.D e.1 - F.c,u⟫_ℝ
  have big : 963/1000 ≤ ‖P.D e.1 - F.c‖ := by
    have h := (abs_real_inner_le_norm (P.L e.1) (P.D e.1)).trans
      (mul_le_mul_of_nonneg_right (P.dual _) (norm_nonneg _))
    rw [P.diag, abs_one] at h
    linarith only [h,center,norm_sub_norm_le (P.D e.1) F.c]
  rw [Net.err,anchor,energy,real_inner_self_eq_norm_sq] at err
  have large : 957/1000 ≤ |a| := by
    rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,unit,mul_one,sq_abs] at err
    unfold a; nlinarith only [err, big, abs_nonneg ⟪P.D e.1 - F.c,u⟫_ℝ,
      sq_abs ⟪P.D e.1 - F.c,u⟫_ℝ]
  have q : |⟪P.L j,u⟫_ℝ| ≤ 14/100 := by
    have v : ‖P.D e.1 - a • u‖ ≤ 13/100 := by
      rw [show P.D e.1 - a • u = P.D e.1 - F.c - a • u + F.c by abel]
      apply (norm_add_le _ _).trans
      unfold a; nlinarith only [err,center]
    have h := (abs_real_inner_le_norm (P.L j) (P.D e.1 - a • u)).trans
      (mul_le_mul (P.dual j) v (norm_nonneg _) (by norm_num))
    rw [inner_sub_right,P.off _ _ (P.diff _),zero_sub,abs_neg,real_inner_smul_right,abs_mul] at h
    linarith only [h,mul_le_mul_of_nonneg_right large (abs_nonneg ⟪P.L j,u⟫_ℝ)]
  have g : |⟪P.D j,u⟫_ℝ| ≤ 341/1000 := by
    have v : ‖P.L j - P.D j‖ ≤ 201/1000 := by
      have h := norm_sub_sq_real (P.L j) (P.D j)
      rw [P.diag] at h
      nlinarith only [h,P.dual j,P.atom j,norm_nonneg (P.L j),norm_nonneg (P.D j)]
    have h := abs_real_inner_le_norm (P.L j - P.D j) u
    rw [inner_sub_left,unit,mul_one] at h
    apply abs_le.mpr; constructor <;> linarith only [abs_le.mp (h.trans v),abs_le.mp q]
  have b := (P.bound e.1 (some e.2)).1
  rw [add_sub_add_left_eq_sub,joint,anchor,← sub_smul,← inner_sub_left,sub_sub_sub_cancel_right,
    Law.y,Law.x,add_sub_cancel_left,real_inner_smul_left,real_inner_smul_right,abs_mul,abs_mul,
    abs_of_nonneg b,mul_assoc]
  have h := mul_le_mul g q (abs_nonneg _) (by norm_num)
  unfold j at h
  linarith only [mul_le_mul_of_nonneg_left h b,b]

end SAE.Graph
