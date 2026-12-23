import Pure.TransportSplitScore

/-! One finite band of integer thresholds catches the effect of replacing
any single draw, even in a mixed batch of the two laws. -/
namespace TransportGame.Pool.SplitScore
open Finset Real
open scoped Classical
noncomputable section
variable {D I : Type} [Fintype D] [Fintype I] [DecidableEq I] {n : ℕ}

def band (n : ℕ) (x y : ℝ) := univ.filter (fun k : Fin n =>
  n*y - 1 - 2*√(n*(x+y)) ≤ k.val ∧ (k.val:ℝ) ≤ n*x + 2*√(n*(x+y)))

theorem band_size {x y : ℝ} (h : y ≤ x) :
    ((band n x y).card:ℝ) ≤ 2 + 4*√(n*(x+y)) + (n:ℝ)*(x-y) := by
  let S := band n x y
  by_cases z : S.Nonempty
  · have inc : S.image Fin.val ⊆ Icc (S.min' z).val (S.max' z).val := by
      intro i hi; obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact mem_Icc.mpr ⟨S.min'_le k hk,S.le_max' k hk⟩
    have c := card_le_card inc
    rw [card_image_of_injective _ Fin.val_injective,Nat.card_Icc] at c
    have l := (mem_filter.mp (S.min'_mem z)).2.1
    have u := (mem_filter.mp (S.max'_mem z)).2.2
    have a : (S.min' z).val ≤ (S.max' z).val := S.min'_le _ (S.max'_mem z)
    have b : (S.card:ℝ) + (S.min' z).val ≤ (S.max' z).val + (1:ℝ) := by exact_mod_cast (show S.card + (S.min' z).val ≤ (S.max' z).val + 1 by omega)
    change (S.card:ℝ) ≤ _; linarith only [b,l,u]
  · change (S.card:ℝ) ≤ _; rw [not_nonempty_iff_eq_empty.mp z,card_empty,Nat.cast_zero]
    have := sub_nonneg.mpr h; positivity

omit [Fintype D] [DecidableEq I] in
theorem count_nat (a : D) (u : I → D) : ∃ j : ℕ, hits u a = j ∧ j ≤ Fintype.card I := by
  simp only [hits,hit,sum_boole]; exact ⟨_,rfl,card_le_univ _⟩

theorem count_variance {P : I → D → ℝ} (v : ∀ i, P i ∈ stdSimplex ℝ D) (a : D) :
    avg (joint P) (fun u => (hits u a - ∑ i, P i a)^2) ≤ ∑ i, P i a := by
  let f := fun i d => hit a d - P i a
  have c (i : I) : avg (P i) (f i) = 0 := by
    simp [avg,f,hit,mul_sub,sum_sub_distrib,← sum_mul,(v i).2,mul_ite]
  have eq (u : I → D) : hits u a - ∑ i, P i a = ∑ i, f i (u i) := by simp [hits,f,sum_sub_distrib]
  simp_rw [eq]; rw [variance v f c]
  refine sum_le_sum fun i _ => ?_
  have zz (d : D) : P i d * (f i d)^2 = (if d = a then P i d * (1-2*P i a) else 0) + P i d * (P i a)^2 := by
    unfold f hit; split <;> ring
  simp only [avg,zz,sum_add_distrib,sum_ite_eq',mem_univ,if_true,← sum_mul,(v i).2]
  nlinarith [sq_nonneg (P i a)]

def caught (n : ℕ) (x y : ℝ) (a : D) (u : I → D) :=
  ∑ k ∈ band n x y, if hits u a = (k.val:ℝ) then (1:ℝ) else 0

theorem catch_half {P : I → D → ℝ} (v : ∀ i, P i ∈ stdSimplex ℝ D) (a : D) {x y : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hy1 : y ≤ 1) (b : ∀ i, y ≤ P i a ∧ P i a ≤ x)
    (len : Fintype.card I + 1 = n) : 1/2 ≤ avg (joint P) (caught n x y a) := by
  let m := ∑ i, P i a
  let V := (n:ℝ)*(x+y)
  have nn : (Fintype.card I:ℝ)+1 = n := by exact_mod_cast len
  have np : 0 < (n:ℝ) := by linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card I)]
  have vp : 0 < V := by unfold V; positivity
  have l : (n:ℝ)*y-1 ≤ m := by
    have z := sum_le_sum (s := univ) (fun i _ => (b i).1)
    rw [sum_const,card_univ,nsmul_eq_mul] at z
    unfold m; rw [← nn]; linarith
  have r : m ≤ (n:ℝ)*x := by
    have z := sum_le_sum (s := univ) (fun i _ => (b i).2)
    rw [sum_const,card_univ,nsmul_eq_mul] at z
    unfold m; rw [← nn]; linarith
  have h (u : I → D) : 4*V ≤ 4*V*caught n x y a u + (hits u a-m)^2 := by
    have pos : 0 ≤ caught n x y a u := sum_nonneg fun _ _ => by split <;> norm_num
    by_cases c : |hits u a-m| ≤ 2*√V
    · obtain ⟨j,hj,le⟩ := count_nat a u
      let k : Fin n := ⟨j,by omega⟩
      have mem : k ∈ band n x y := by
        rw [band,mem_filter]; refine ⟨mem_univ _,?_⟩
        change _ ≤ (j:ℝ) ∧ (j:ℝ) ≤ _
        unfold V at c; constructor <;> linarith [(abs_le.mp c).1,(abs_le.mp c).2]
      have high : 1 ≤ caught n x y a u := by
        unfold caught; apply le_trans _ (single_le_sum (f := fun k : Fin n => if hits u a = (k.val:ℝ) then (1:ℝ) else 0)
          (fun _ _ => by split <;> norm_num) mem)
        simp [k,hj]
      linarith only [mul_le_mul_of_nonneg_left high vp.le,sq_nonneg (hits u a-m)]
    · have e := pow_le_pow_left₀ (by positivity) (le_of_not_ge c) 2
      rw [mul_pow,sq_sqrt vp.le,sq_abs] at e
      linarith only [e,mul_nonneg vp.le pos]
  have z := avg_le (joint_mem v) h
  rw [avg_const (joint_mem v)] at z
  have add {A : Type} [Fintype A] (w f g : A → ℝ) : avg w (fun i => f i + g i) = avg w f + avg w g := by
    simp only [avg,mul_add,sum_add_distrib]
  rw [add,avg_scale] at z
  have u : m ≤ V := r.trans (by unfold V; gcongr; linarith)
  apply le_of_mul_le_mul_left _ vp
  have var : avg (joint P) (fun u => (hits u a-m)^2) ≤ m := count_variance v a
  linarith only [z,var,u,vp]

#print axioms catch_half
end
end TransportGame.Pool.SplitScore
