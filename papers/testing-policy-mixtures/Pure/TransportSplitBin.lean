import Pure.TransportSplitWindow

/-! Replace one coordinate at a time. Every change in mean pays into the
same band of thresholds; Cauchy–Schwarz then gives the energy price. -/
namespace TransportGame.Pool.SplitScore
open Finset Real
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] {p q : D → ℝ} {n : ℕ}

private theorem replace_one {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S)
    (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) (a : D) (ord : q a < p a) :
    let P (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then p else q
    let F (u : Fin n → D) := ∑ k ∈ band n (p a) (q a), above a k u
    (p a-q a)/2 ≤ avg (joint (P (insert i S))) F - avg (joint (P S)) F := by
  intro P F
  let J := {j : Fin n // j ≠ i}
  let R := fun j : J => P S j
  have v (j : J) : R j ∈ stdSimplex ℝ D := by unfold R P; split <;> assumption
  have m (j : J) : q a ≤ R j a ∧ R j a ≤ p a := by unfold R P; split <;> constructor <;> linarith
  have len : Fintype.card J + 1 = n := by
    unfold J; rw [Fintype.card_subtype_compl (fun j => j = i)]; simp; have := i.isLt; omega
  have lo := catch_half v a ((hq.1 a).trans_lt ord) (hq.1 a) (by
    have z := single_le_sum (f:=q) (s:=univ) (fun j _ => hq.1 j) (mem_univ a)
    exact z.trans_eq hq.2) m len
  let C := caught (I:=J) n (p a) (q a) a
  let B := fun u : J → D => ∑ k ∈ band n (p a) (q a), if (k.val:ℝ) < hits u a then (1:ℝ) else 0
  have step (u : Fin n → D) : F u = B (fun j => u j) + hit a (u i) * C (fun j => u j) := by
    unfold F B C caught; rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [above,split_hits u a i]
    obtain ⟨l,e,_⟩ := count_nat a (fun j : J => u j)
    unfold J at e; rw [e]; unfold hit; split
    · by_cases b : k.val = l
      · simp [b]
      · by_cases c : k.val < l
        · have r : (k.val:ℝ) < l := by exact_mod_cast c
          rw [if_pos (by linarith : (k.val:ℝ) < 1 + l),if_pos r,if_neg (by linarith : (l:ℝ) ≠ k.val)]; ring
        · have r : 1 + (l:ℝ) ≤ k.val := by exact_mod_cast (show 1+l ≤ k.val by omega)
          rw [if_neg (not_lt.mpr r),if_neg (by linarith : ¬ (k.val:ℝ) < l),if_neg (by linarith : (l:ℝ) ≠ k.val)]; ring
    · simp
  have eq (s : Finset (Fin n)) (same : ∀ j : J, P s j = R j) (hs : P s i ∈ stdSimplex ℝ D) :
      avg (joint (P s)) F = avg (joint R) B + P s i a * avg (joint R) C := by
    simp_rw [show F = fun u => B (fun j => u j) + hit a (u i) * C (fun j => u j) from funext step]
    rw [remove (P s) i (fun d v => B v + hit a d * C v)]
    have r : (fun j : {j // j ≠ i} => P s j) = R := funext same
    rw [r]
    have add {A : Type} [Fintype A] (w f g : A → ℝ) : avg w (fun j => f j + g j) = avg w f + avg w g := by
      simp [avg,mul_add,sum_add_distrib]
    simp_rw [add,avg_scale,avg_const hs]
    simp [avg,hit,ite_mul,mul_ite]; rfl
  have pi : P (insert i S) i = p := by simp [P]
  have qi : P S i = q := by simp [P,hi]
  rw [eq _ (fun j => by simp [P,R,j.property]) (pi.symm ▸ hp),eq S (fun _ => rfl) (qi.symm ▸ hq),pi,qi]
  change 1/2 ≤ avg (joint R) C at lo
  linarith only [mul_le_mul_of_nonneg_left lo (sub_nonneg.mpr ord.le)]

theorem band_gap (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) (a : D) (ord : q a < p a) (n : ℕ) :
    let F (u : Fin n → D) := ∑ k ∈ band n (p a) (q a), above a k u
    (n:ℝ)*(p a-q a)/2 ≤ avg (iid p n) F - avg (iid q n) F := by
  intro F
  let P (s : Finset (Fin n)) (j : Fin n) := if j ∈ s then p else q
  have h (s : Finset (Fin n)) : (s.card:ℝ)*(p a-q a)/2 ≤ avg (joint (P s)) F - avg (iid q n) F := by
    induction s using Finset.induction_on with
    | empty => simp [P,iid]
    | @insert i s hi ih =>
      have z : (p a-q a)/2 ≤ avg (joint (P (insert i s))) F - avg (joint (P s)) F := replace_one hi hp hq a ord
      rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]; linarith only [z,ih]
  have z := h univ
  simp only [P,mem_univ,if_true,card_univ,Fintype.card_fin] at z
  exact z

private theorem oriented (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) (a : D) (ord : q a < p a) (n : ℕ) :
    ((n:ℝ)*(p a-q a))^2 ≤ 32 * (1 + √((n:ℝ)*(p a+q a)) + (n:ℝ)*(p a-q a)) * energy p q a n := by
  let S := band n (p a) (q a)
  let F (u : Fin n → D) := ∑ k ∈ S, above a k u
  have z : (n:ℝ)*(p a-q a)/2 ≤ avg (iid p n) F - avg (iid q n) F := band_gap hp hq a ord n
  have sums (r : D → ℝ) : avg (iid r n) F = ∑ k ∈ S, tail r a k := by
    simp only [F,tail,avg,mul_sum]; rw [sum_comm]
  rw [sums,sums,← sum_sub_distrib] at z
  have b := pow_le_pow_left₀ (by have := sub_nonneg.mpr ord.le; positivity) z 2
  have cs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun k => tail p a k - tail q a k)
  simp only [one_pow,one_mul,sum_const, nsmul_eq_mul,mul_one] at cs
  have sub : (∑ k ∈ S, (tail p a k - tail q a k)^2) ≤ energy p q a n :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _
  have k : (S.card:ℝ) ≤ 8 * (1 + √((n:ℝ)*(p a+q a)) + (n:ℝ)*(p a-q a)) := by
    unfold S; linarith only [band_size (n:=n) ord.le,sqrt_nonneg ((n:ℝ)*(p a+q a)),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr ord.le)]
  have v := mul_le_mul k sub (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans k)
  linarith only [b,cs,v]

theorem bin_signal (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) (a : D) (n : ℕ) :
    ((n:ℝ)*|p a - q a|)^2 ≤ 32 * (1 + √((n:ℝ)*(p a+q a)) + (n:ℝ)*|p a-q a|) * energy p q a n := by
  rcases lt_trichotomy (q a) (p a) with h|h|h
  · rw [abs_of_pos (sub_pos.mpr h)]; exact oriented hp hq a h n
  · rw [h,sub_self,abs_zero,mul_zero,zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
  · rw [abs_sub_comm,abs_of_pos (sub_pos.mpr h),add_comm (p a),show energy p q a n = energy q p a n by
      unfold energy; exact sum_congr rfl fun k _ => by ring]
    exact oriented hq hp a h n

#print axioms bin_signal
end
end TransportGame.Pool.SplitScore
