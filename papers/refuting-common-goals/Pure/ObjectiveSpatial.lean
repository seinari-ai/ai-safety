import Pure.ObjectiveTangent
import Pure.ObjectiveSampling

/-! Expand the weighted square on the whole space. This keeps the window
smooth at all orders, while bounding the requested hard-box integral. -/
namespace ObjectiveTransport.Triple.CPZProof.HL
open MeasureTheory Set Real Finset
noncomputable section
variable {m : ℕ} [NeZero m] {w : ℝ} {S : Finset (Flag m)}

theorem expand (L : Flag m → Flag m) (f : Pulse) (d : Flag m → ℝ) (hw : 0 < w) (hw1 : w ≤ 1) (hS : ∀ p ∈ S, (L p).unit) :
    (∫ x in Icc (fun _ : Fin m => (-2:ℝ)) (fun _ => 2), ∫ y : ℝ, Sampling.fieldAt L f.val w d S x y ^2) ≤
    ∑ p ∈ S, ∑ q ∈ S, d p*d q * ∫ z, product (window m) w (L p) (L q) f f z := by
  let G (p q : Flag m) (z : Space m) := d p*d q * product (window m) w (L p) (L q) f f z
  let H (z : Space m) := (window m).val z.1 * Sampling.fieldAt L f.val w d S z.1 z.2 ^2
  have eq : H = fun z => ∑ p ∈ S, ∑ q ∈ S, G p q z := by
    funext z; unfold H G product Sampling.fieldAt input
    rw [sq,sum_mul_sum,mul_sum]
    refine sum_congr rfl fun p _ => ?_; rw [mul_sum]
    exact sum_congr rfl fun q _ => by ring
  have gi (p) (hp : p ∈ S) (q) (_ : q ∈ S) : Integrable (G p q) :=
    (product_int (window m) hw hw1 (hS p hp) (L q) f f).const_mul _
  have hi : Integrable H := by rw [eq]; exact integrable_finsetSum S fun p hp => integrable_finsetSum S (gi p hp)
  have val : (∫ z, H z) = ∑ p ∈ S, ∑ q ∈ S, d p*d q * ∫ z, product (window m) w (L p) (L q) f f z := by
    rw [eq,integral_finsetSum S (fun p hp => integrable_finsetSum S (gi p hp))]
    refine sum_congr rfl fun p hp => ?_; rw [integral_finsetSum S (gi p hp)]
    exact sum_congr rfl fun q _ => integral_const_mul ..
  rw [← val,Measure.volume_eq_prod,integral_prod H hi]
  refine le_trans (le_of_eq ?_) (setIntegral_le_integral (s := Icc (fun _ : Fin m => (-2:ℝ)) (fun _ => 2)) hi.integral_prod_left
    (Filter.Eventually.of_forall (fun x => integral_nonneg fun y => mul_nonneg (window_nn x) (sq_nonneg _))))
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  simp only [H,window_one hx,one_mul]

lemma uniform {ι : Type} [Fintype ι] {α : Type} (D : ι → α → ℝ)
    (h : ∀ i, ∃ M : ℝ, 0 < M ∧ ∀ x, |D i x| ≤ M) :
    ∃ M : ℝ, 0 < M ∧ ∀ i x, |D i x| ≤ M := by
  choose C pos b using h
  exact ⟨1 + ∑ i, C i, add_pos_of_pos_of_nonneg zero_lt_one (sum_nonneg fun i _ => (pos i).le),
    fun i x => (b i x).trans ((single_le_sum (f:=C) (fun j _ => (pos j).le) (mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))⟩

lemma steepest (p q : Flag m) : ∃ i : Fin m, |p.c i - q.c i| = ‖p.c-q.c‖ := by
  obtain ⟨i,_,e⟩ := exists_mem_eq_sup univ univ_nonempty (fun i => ‖(p.c-q.c) i‖₊)
  refine ⟨i,?_⟩; rw [Pi.norm_def,e]; simp

omit [NeZero m] in
lemma zero_out (χ : Window m) (f : Pulse) (p q : Flag m) (hw : 0 < w) (z : Space m)
    (n : ¬ ((‖z.1‖ ≤ 3 ∧ |z.2-line p z.1| ≤ w) ∧ |z.2-line q z.1| ≤ w)) :
    product χ w p q f f z = 0 := by
  have h (a : Flag m) (hn : ¬ |z.2-line a z.1| ≤ w) : f.val (input a w z) = 0 := by
    apply f.out; rw [input,abs_div,abs_of_pos hw,lt_div_iff₀ hw,one_mul]; exact lt_of_not_ge hn
  by_cases hx : ‖z.1‖ ≤ 3
  · by_cases hp : |z.2-line p z.1| ≤ w
    · simp [product,h q (fun l => n ⟨⟨hx,hp⟩,l⟩)]
    · simp [product,h p hp]
  · simp [product,χ.out _ (lt_of_not_ge hx)]

#print axioms expand
end
end ObjectiveTransport.Triple.CPZProof.HL
