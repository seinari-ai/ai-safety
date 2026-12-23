import Pure.TransportPrice
import Pure.TransportSplitBin
namespace TransportGame.Pool.SplitScore
open Finset Real Categorical
noncomputable section

theorem aggregate {D : Type} [Fintype D] {n ε : ℝ} {x r e : D → ℝ}
    (np : 0<n) (he : 0<ε) (xn : ∀ a, 0 ≤ x a) (xp : n*ε ≤ ∑ a, x a)
    (rp : ∀ a, 0 ≤ r a) (rs : ∑ a, r a ≤ n*2) (ep : ∀ a, 0 ≤ e a)
    (bins : ∀ a, (x a)^2 ≤ 32*(1+√(r a)+x a)*e a) :
    signal (Fintype.card D) ε n ≤ 512 * ∑ a, e a := by
  let d : ℝ := Fintype.card D
  let X := ∑ a, x a
  let w := fun a => 32 * (1 + √(r a) + x a)
  let E := ∑ a, e a
  let S := signal d ε n
  have : Nonempty D := by by_contra! h; simp at xp; exact (mul_pos np he).not_ge xp
  have dp : 0 < d := by unfold d; positivity
  have sp : 0 < S := by unfold S signal; positivity
  have wp (a : D) : 0 ≤ w a := by unfold w; have := xn a; positivity

  have xp' := lt_of_lt_of_le (mul_pos np he) xp
  have cs : X^2 ≤ (∑ a, w a)*E := by
    have h : X ≤ √(∑ a, w a)*√E := by
      apply le_trans _ (Real.sum_sqrt_mul_sqrt_le univ wp ep)
      apply sum_le_sum; intro a _; rw [← Real.sqrt_mul (wp a)]
      exact le_sqrt_of_sq_le (bins a)
    have h' := pow_le_pow_left₀ xp'.le h 2
    rw [mul_pow,sq_sqrt (sum_nonneg fun a _ => wp a),sq_sqrt (show 0 ≤ E from sum_nonneg fun a _ => ep a)] at h'; exact h'
  have roots : ∑ a, √(r a) ≤ 2*√n*√d := by
    have h := Real.sum_sqrt_mul_sqrt_le (g:=fun _ : D => (1:ℝ)) univ rp (fun _ => zero_le_one)
    simp only [sqrt_one,mul_one,sum_const,card_univ,nsmul_eq_mul] at h
    apply h.trans; apply mul_le_mul_of_nonneg_right _ (sqrt_nonneg d)
    exact (sqrt_le_sqrt rs).trans (by rw [sqrt_mul np.le,mul_comm]; gcongr; norm_num)
  have a : S*d ≤ X^2 := by
    apply le_trans _ (pow_le_pow_left₀ (mul_pos np he).le xp 2); rw [mul_pow]; exact (le_div_iff₀ dp).mp (min_le_left _ _)
  have b : S*√d*√n ≤ X^2 := by
    apply le_trans _ (pow_le_pow_left₀ (mul_pos np he).le xp 2)
    have h : S*√d ≤ n*√n*ε^2 := (le_div_iff₀ (sqrt_pos.mpr dp)).mp ((min_le_right _ _).trans (min_le_left _ _))
    apply (mul_le_mul_of_nonneg_right h (sqrt_nonneg _)).trans; nlinarith [congrArg (fun z : ℝ => (n:ℝ)*ε^2*z) (sq_sqrt np.le)]
  have c : S*X ≤ X^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right (((min_le_right _ _).trans (min_le_right _ _)).trans xp) xp'.le
  have wsum : ∑ a, w a = 32*(d + (∑ a, √(r a)) + X) := by simp [w,← mul_sum,sum_add_distrib,d,X]
  have bound : S*(∑ a, w a) ≤ 512*X^2 := by rw [wsum]; nlinarith [mul_le_mul_of_nonneg_left roots sp.le,sq_nonneg X]
  have pos : 0 < ∑ a, w a := by rw [wsum]; have := sum_nonneg (s:=univ) fun a _ => sqrt_nonneg (r a); positivity
  apply le_of_mul_le_mul_right _ pos
  change S * _ ≤ 512 * E * _
  exact (bound.trans (mul_le_mul_of_nonneg_left cs (by norm_num))).trans_eq (by ring)

theorem sum_signal {D : Type} [Fintype D] {p q : D → ℝ} {n : ℕ} {ε : ℝ}
    (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) (hn : 0<n) (he : 0<ε)
    (gap : ε ≤ tv p q) (e : D → ℝ) (ep : ∀ a, 0 ≤ e a)
    (bins : ∀ a, ((n:ℝ)*|p a-q a|)^2 ≤ 32 * (1 + √((n:ℝ)*(p a+q a)) + (n:ℝ)*|p a-q a|) * e a) :
    signal (Fintype.card D) ε n ≤ 512 * ∑ a, e a := by
  have np : 0 < (n:ℝ) := by exact_mod_cast hn
  refine aggregate (x:=fun a => (n:ℝ)*|p a-q a|) (r:=fun a => (n:ℝ)*(p a+q a))
    np he (fun a => by positivity) ?_ (fun a => mul_nonneg np.le (add_nonneg (hp.1 a) (hq.1 a))) ?_ ep bins
  · rw [← mul_sum]; apply mul_le_mul_of_nonneg_left _ np.le; unfold tv at gap; linarith
  · rw [← mul_sum,sum_add_distrib,hp.2,hq.2]; norm_num

theorem total_signal {D : Type} [Fintype D] {p q : D → ℝ} {n : ℕ} {ε : ℝ}
    (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D) (hn : 0<n) (he : 0<ε)
    (gap : ε ≤ tv p q) : signal (Fintype.card D) ε n ≤ 512 * ∑ a, energy p q a n :=
  sum_signal hp hq hn he gap _ (fun _ => sum_nonneg fun _ _ => sq_nonneg _) (fun a => bin_signal hp hq a n)

#print axioms total_signal
end
end TransportGame.Pool.SplitScore
