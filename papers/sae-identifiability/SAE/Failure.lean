import SAE.Certificate

/-! An intervention certificate on a positive fraction of all edge events,
for arbitrary width, including redundant and unused columns. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.Graph
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : Law I E) (F : Net J E)

def share (e : Edge I) := tax F (P.y e) + tax F (P.D (P.next e.1)) / 32

def Hits (e : Edge I) : Prop :=
  let j := P.next e.1
  let x := P.y e
  let b := P.b e.1 (some e.2)
  ∃ u v, support (F.z x) = {u} ∧ support (F.z (P.D j)) = {v} ∧ F.z x v = 0 ∧
    (∀ i : I, ∀ t : ℝ, 3/100 ≤ ‖F.out x - t • P.D i‖) ∧
    3/10 * b ≤ ⟪P.L j,F.out x⟫_ℝ ∧ ⟪P.L j,F.out x⟫_ℝ ≤ 17/10 * b ∧
    |b - ⟪P.L j,F.c + F.out x⟫_ℝ| ≤ 42/100 * b

theorem small (c : ∀ i, |⟪P.L i,F.c⟫_ℝ| ≤ 27/1000) (a : Row I) {d : ℝ}
    (hd : tax F (P.x a) < d) (hu : d ≤ 12/100) : F.n (P.x a) = 1 ∧ ∀ i,
    (⟪P.L i,P.x a⟫_ℝ - ⟪P.L i,F.c⟫_ℝ - ⟪P.L i,F.out (P.x a)⟫_ℝ)^2 < (101/100)^2 * d := by
  unfold tax Net.cost high at hd
  have hn : F.n (P.x a) = 1 := by
    by_cases h : F.n (P.x a) = 0
    · have v := F.readErr P (P.x a) a.1
      rw [P.main,F.blank h,inner_zero_right,sub_zero] at v
      rw [h,Nat.cast_zero] at hd
      nlinarith only [v,hd,hu,(abs_le.mp (c a.1)).2,sq_nonneg (⟪P.L a.1,F.c⟫_ℝ - 27/1000)]
    · by_contra k
      have ht : (2:ℝ) ≤ F.n (P.x a) := by exact_mod_cast (show 2 ≤ F.n (P.x a) by omega)
      linarith [F.nonneg (P.x a)]
  rw [hn,Nat.cast_one] at hd
  exact ⟨hn,fun i => (F.readErr P _ i).trans_lt (by linarith)⟩

private theorem band {x a : ℝ} (ha : 0 ≤ a) (h : x^2 < a^2) : -a < x ∧ x < a := by
  constructor <;> nlinarith

theorem certify (c : ∀ i, |⟪P.L i,F.c⟫_ℝ| ≤ 27/1000) (e : Edge I)
    (h : tax F (P.y e) < 16/10000) (g : tax F (P.D (P.next e.1)) < 52/1000) : Hits P F e := by
  let j := P.next e.1
  let r := (e.1, some e.2)
  have k := small P F c r h (by norm_num)
  have s := small P F c (j,none) (d:=52/1000) (by rw [P.anchor]; exact g) (by norm_num)
  simp only [P.anchor] at s
  have ve (i : I) := band (a:=41/1000) (by norm_num) ((k.2 i).trans_le (by norm_num))
  have vs (i : I) := band (a:=24/100) (by norm_num) ((s.2 i).trans_le (by norm_num))
  have ce := abs_le.mp (c e.1)
  have cj := abs_le.mp (c j)
  have m := ve r.1
  rw [P.main] at m
  have n := ve (P.next r.1)
  rw [P.minor] at n
  have a := vs e.1
  rw [P.off _ _ (P.diff e.1).symm] at a
  have b := vs j
  rw [P.diag] at b
  have z := P.range e.1 e.2
  change _ ≤ P.b r.1 r.2 ∧ P.b r.1 r.2 ≤ _ at z
  have vx : ⟪P.L j,F.out (P.x r)⟫_ℝ < ⟪P.L e.1,F.out (P.x r)⟫_ℝ := by
    dsimp [j,r] at *; linarith only [m,n,ce,cj,z]
  have vy : ⟪P.L e.1,F.out (P.D j)⟫_ℝ < ⟪P.L j,F.out (P.D j)⟫_ℝ := by linarith only [a,b,ce,cj]
  obtain ⟨u,hu,pu,wu⟩ := F.hot k.1
  obtain ⟨v,hv,pv,wv⟩ := F.hot s.1
  have ne : v ≠ u := by
    intro he; subst v
    rw [wu,real_inner_smul_right,real_inner_smul_right] at vx
    rw [wv,real_inner_smul_right,real_inner_smul_right] at vy
    exact (lt_of_mul_lt_mul_left vx pu.le).not_ge (lt_of_mul_lt_mul_left vy pv.le).le
  refine ⟨u,v,hu,hv,?_,?_,?_,?_,?_⟩
  · by_contra ht
    have hmem := mem_support.mpr ht
    change v ∈ support (F.z (P.x r)) at hmem
    rw [hu,mem_singleton] at hmem; exact ne hmem
  · intro i t
    have sep (w : I) (hw : w ≠ i) (hh : 31/1000 ≤ ⟪P.L w,F.out (P.x r)⟫_ℝ) :
        3/100 ≤ ‖F.out (P.x r) - t • P.D i‖ := by
      have ht := (abs_real_inner_le_norm (P.L w) (F.out (P.x r) - t • P.D i)).trans
        (mul_le_mul_of_nonneg_right (P.dual w) (norm_nonneg _))
      rw [inner_sub_right,real_inner_smul_right,P.off _ _ hw,mul_zero,sub_zero] at ht
      linarith only [hh, (le_abs_self _).trans ht]
    by_cases he : e.1 = i
    · subst i; apply sep j (P.diff _); dsimp [j,r] at *; linarith only [n,z,cj]
    · apply sep _ he; dsimp [r] at *; linarith only [m,ce]
  · unfold Law.y; dsimp [j,r] at *; linarith only [n,cj,z]
  · unfold Law.y; dsimp [j,r] at *; linarith only [n,cj,z]
  · rw [inner_add_right]; unfold Law.y; dsimp [j,r] at *; apply abs_le.mpr
    constructor <;> linarith only [n,z]

theorem countGood (fit : risk P F high ≤ risk P (bench P (1/10) (1/2) (by norm_num)) high + Fintype.card I / 1000) :
    ∃ T : Finset (Edge I), 78 * Fintype.card (Edge I) ≤ 100 * T.card ∧ ∀ e ∈ T, Hits P F e ∧ tax F (P.y e) < 16/10000 := by
  classical
  obtain ⟨nn,c,h⟩ := budget P F (by linarith only [fit,rotated P])
  have nn1 (e : Edge I) : 0 ≤ tax F (P.y e) := nn (e.1,some e.2)
  have nn2 (e : Edge I) : 0 ≤ tax F (P.D (P.next e.1)) := by simpa using nn (P.next e.1,none)
  let T := univ.filter fun e : Edge I => share P F e < 16/10000
  refine ⟨T,?_,?_⟩
  · have u : ∑ e : Edge I, share P F e ≤ 22/1000 * Fintype.card I := by
      rw [show (∑ e : Edge I, share P F e) = (∑ e : Edge I, tax F (P.y e)) +
          (∑ e : Edge I, tax F (P.D (P.next e.1))) / 32 by simp [share, sum_add_distrib,sum_div]]
      have s : (∑ e : Edge I, tax F (P.D (P.next e.1))) = 64 * ∑ i, tax F (P.D i) := by
        rw [Fintype.sum_prod_type, ← Equiv.sum_comp P.next (fun i => tax F (P.D i)), mul_sum]
        simp [R]
      rw [s]; linarith
    have v (e : Edge I) : (16/10000 : ℝ) ≤ share P F e + (if e ∈ T then 16/10000 else 0) := by
      simp only [T, mem_filter, mem_univ, true_and]; split
      · unfold share; linarith [nn1 e,nn2 e]
      · linarith
    have w := sum_le_sum (s := univ) (fun e _ => v e)
    rw [sum_add_distrib, ← sum_filter, filter_mem_eq_inter, univ_inter] at w
    simp only [sum_const,card_univ,nsmul_eq_mul,Edge,Fintype.card_prod,R,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_ofNat] at w
    suffices (78:ℝ) * Fintype.card (Edge I) ≤ 100 * T.card by exact_mod_cast this
    simp only [Edge,Fintype.card_prod,R,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat]
    linarith only [u,w,P.m]
  · intro e he; have a := (mem_filter.mp he).2
    unfold share at a; exact ⟨certify P F c e (by linarith [nn2 e]) (by linarith [nn1 e]),by linarith [nn2 e]⟩

theorem failure (fit : risk P F high ≤ risk P (bench P (1/10) (1/2) (by norm_num)) high + Fintype.card I / 1000) :
    ∃ T : Finset (Edge I), 78 * Fintype.card (Edge I) ≤ 100 * T.card ∧ ∀ e ∈ T, Hits P F e := by
  obtain ⟨T,a,b⟩ := countGood P F fit
  exact ⟨T,a,fun e he => (b e he).1⟩
end SAE.Graph
