import SAE.Network

/-! A blank code can undercut the one-firing price near at most one primary.
The zero observation then rules out a large intercept. -/
noncomputable section
open Finset
open scoped InnerProductSpace
namespace SAE.Graph
variable {I J E : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (P : Law I E) (F : Net J E) {l : ℝ}

theorem nearPrice (hl : 0 ≤ l) (a : Row I) (h : F.cost l (P.x a) < l) (i : I) :
    (⟪P.L i,P.x a⟫_ℝ - ⟪P.L i,F.c⟫_ℝ)^2 < (101/100)^2 * l := by
  have hn : F.n (P.x a) = 0 := by
    by_contra hn
    have he : (1:ℝ) ≤ F.n (P.x a) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
    unfold Net.cost at h
    linarith [F.nonneg (P.x a), mul_le_mul_of_nonneg_left he hl]
  have hr := F.readErr P (P.x a) i
  rw [F.blank hn, inner_zero_right, sub_zero] at hr
  rw [Net.cost, hn, Nat.cast_zero, mul_zero, add_zero] at h
  exact hr.trans_lt (by gcongr)

theorem center (hl : 0 ≤ l) (hu : l ≤ high)
    (fast : risk P F l < 97 * l * Fintype.card I) :
    ∀ a : Row I, l ≤ F.cost l (P.x a) := by
  classical
  intro a; by_contra! bad
  have h := nearPrice P F hl a bad a.1
  rw [P.main] at h
  have hp : 58/100 < ⟪P.L a.1,F.c⟫_ℝ := by
    unfold high at hu; nlinarith [sq_nonneg (⟪P.L a.1,F.c⟫_ℝ - 58/100)]
  have good (b : Row I) (hb : a.1 ≠ b.1) : l ≤ F.cost l (P.x b) := by
    by_contra! u
    have g := nearPrice P F hl b u a.1
    unfold high at hu
    nlinarith [P.other b _ hb, sq_nonneg (⟪P.L a.1,P.x b⟫_ℝ - ⟪P.L a.1,F.c⟫_ℝ + 42/100)]
  have orig : l ≤ F.cost l 0 := by
    by_contra! u
    have z : F.n 0 = 0 := by
      by_contra hh
      have ht : (1:ℝ) ≤ F.n 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hh
      unfold Net.cost at u; linarith [mul_le_mul_of_nonneg_left ht hl, F.nonneg 0]
    have v := F.readErr P 0 a.1
    rw [F.blank z, inner_zero_right] at v
    rw [Net.cost, z, Nat.cast_zero, mul_zero, add_zero] at u
    unfold high at hu; nlinarith [sq_nonneg (⟪P.L a.1,F.c⟫_ℝ - 58/100)]
  have ma (i : I) : (if i = a.1 then 0 else 66*l) ≤
      (∑ r : Option R, F.cost l (P.x (i,r))) + F.cost l (P.D i) := by
    split
    · exact add_nonneg (sum_nonneg fun _ _ => F.price hl _) (F.price hl _)
    · rename_i hi
      have g := sum_le_sum (s := univ) (fun r _ => good (i,r) (Ne.symm hi))
      have s := good (i,none) (Ne.symm hi)
      rw [P.anchor] at s; simp only [sum_const,card_univ,nsmul_eq_mul,Fintype.card_option,Fintype.card_fin,R] at g; norm_num at g; rw [Fintype.sum_option, P.anchor]; linarith
  have m := sum_le_sum (s := univ) (fun i _ => ma i)
  rw [sum_add_distrib] at m
  have eq (i : I) : (if i = a.1 then (0:ℝ) else 66*l) = 66*l - if i = a.1 then 66*l else 0 := by
    split <;> simp
  simp only [eq, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, sum_ite_eq', mem_univ, if_true] at m
  have totalBound : (98 * Fintype.card I - 66) * l ≤ risk P F l := by
    rw [risk, total, Fintype.sum_prod_type]
    linarith only [m,mul_le_mul_of_nonneg_left orig (show 0 ≤ 32*(Fintype.card I : ℝ) by positivity)]
  linarith only [totalBound, fast, mul_le_mul_of_nonneg_right P.m hl, hl]


def tax (F : Net J E) (x : E) := F.cost high x - high

theorem budget (fit : risk P F high ≤ (66 * high + 22/1000) * Fintype.card I) :
    (∀ a, 0 ≤ tax F (P.x a)) ∧ (∀ i, |⟪P.L i,F.c⟫_ℝ| ≤ 27/1000) ∧
    2 * (∑ i, tax F (P.D i)) + ∑ e : Edge I, tax F (P.y e) ≤ 22/1000 * Fintype.card I := by
  have all := center P F (l:=high) (by norm_num [high]) le_rfl
    (by unfold high at *; linarith only [fit, P.m])
  have nn (a : Row I) : 0 ≤ tax F (P.x a) := sub_nonneg.mpr (all a)
  have n1 (i : I) : 0 ≤ tax F (P.D i) := by simpa using nn (i,none)
  have n2 := sum_nonneg (s := univ) (fun i _ => n1 i)
  have n3 := sum_nonneg (s := (univ : Finset (Edge I))) (fun e _ => nn (e.1,some e.2))
  change 0 ≤ ∑ e : Edge I, tax F (P.y e) at n3
  have h : 32 * Fintype.card I * F.cost high 0 + 2 * (∑ i, tax F (P.D i)) +
      ∑ e : Edge I, tax F (P.y e) ≤ 22/1000 * Fintype.card I := by
    rw [risk, expand] at fit
    simp only [tax, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, Edge,
      Fintype.card_prod, R, Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat]
    linarith only [fit]
  have ho := F.price (l:=high) (by norm_num [high]) 0
  refine ⟨nn,?_,by linarith only [h,mul_nonneg (show 0 ≤ 32 * (Fintype.card I : ℝ) by positivity) ho]⟩
  have hu : F.cost high 0 ≤ 22/32000 := by
    apply (mul_le_mul_iff_right₀ (show 0 < (Fintype.card I : ℝ) by linarith [P.m])).mp
    linarith only [h,n2,n3]
  have hz : F.n 0 = 0 := by
    by_contra he
    have hc : (1:ℝ) ≤ F.n 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr he
    unfold Net.cost high at hu; linarith [F.nonneg 0]
  rw [Net.cost, Net.err, F.blank hz, hz, Nat.cast_zero, mul_zero, add_zero, sub_zero,
    zero_sub, energy, real_inner_self_eq_norm_sq, norm_neg] at hu
  intro i; have r := P.read F.c i
  rw [energy, real_inner_self_eq_norm_sq] at r
  nlinarith only [hu,r,sq_nonneg (|⟪P.L i,F.c⟫_ℝ| - 27/1000)]

end SAE.Graph
