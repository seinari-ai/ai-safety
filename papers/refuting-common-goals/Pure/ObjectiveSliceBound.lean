import Pure.ObjectiveSlices

namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real
noncomputable section

theorem proj_nn (S : Finset F) (a t b : ℝ) : 0 ≤ proj S a t b :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by split <;> norm_num))

theorem sizes {ι : Type} [DecidableEq ι] (S : Finset F) (T : Finset ι) (f : F → ι)
    (h : ∀ q ∈ S, f q ∈ T) : (∑ i ∈ T, ((S.filter (fun q => f q=i)).card:ℝ)) = S.card := by
  simpa using sum_fiberwise_of_maps_to h (fun _ => (1:ℝ))

def Masked := ∃ (φ : ℝ → ℝ) (C : ℝ) (k : ℕ), 0 < C ∧ (∀ t, 0 ≤ φ t) ∧ (∀ t, φ t ≤ 1) ∧
    (∀ t, |t| ≤ 1/16 → φ t = 1) ∧ (∀ t, 1 ≤ |t| → φ t = 0) ∧
    ∀ (S : Finset F) (g : F → ℝ) (l b P L : ℝ), (∀ p ∈ S, p.unit) → (∀ p ∈ S, |g p| ≤ 1) →
      0 < b → b ≤ l → l ≤ 1 → 0 ≤ P → (S.card:ℝ) ≤ L →
      mass S b b 1 ≤ P*b^2 → (∀ r, b ≤ r → r ≤ 1 → mass S 1 r r ≤ L*r^2) →
      (marked S l g φ b - 2*marked S l g φ (b/2))^2 ≤
        C*(1+|log b|)^k*b^2*S.card^2*P*L

theorem along_slices (hp : Planar) : ∃ (φ : ℝ → ℝ) (C : ℝ) (k : ℕ), 0 < C ∧
    (∀ t, 0 ≤ φ t) ∧ (∀ t, φ t ≤ 1) ∧ (∀ t, |t| ≤ 1/16 → φ t = 1) ∧ (∀ t, 1 ≤ |t| → φ t = 0) ∧
    ∀ (S : Finset F) (g : F → ℝ) (l b P a : ℝ) (T : Finset ℝ), (∀ p ∈ S, p.unit) →
      (∀ p ∈ S, |g p| ≤ 1) → 0 < b → b ≤ l → l ≤ 1 → 0 ≤ P → mass S b b 1 ≤ P*b^2 →
      |a| ≤ 1/2 → (∀ t ∈ T, |t| ≤ 3) → (∀ q ∈ S, sl a b q ∈ T) →
      (marked S l g φ b - 2*marked S l g φ (b/2))^2*b ≤
        S.card*(C*(1+|log b|)^k*P*b^2)*(∑ t ∈ T, proj S a t b) := by
  obtain ⟨φ,C,k,pc,n,m,z₀,o,H⟩ := hp
  have fe := pointFee_pos
  refine ⟨φ,180^2*C*pointFee,k,by positivity,n,m,z₀,o,?_⟩
  intro S g l b P a T unit hg hb bl ll pp count ha tt maps
  let I (t : ℝ) := tiles S l a b t
  let Q (t : ℝ) (i : Key) := (pts S a b t).filter (fun q => key l q=i)
  let D (t : ℝ) (i : Key) := onSlice φ S g l a t b b i - 2*onSlice φ S g l a t b (b/2) i
  let K := C*(1+|log b|)^k*(P*b^2*pointFee)
  have nk : 0 ≤ K := by unfold K; positivity
  have row (t) (ht : t ∈ T) : (∑ i ∈ I t, D t i)^2*b ≤
      (pts S a b t).card*(180^2*C*pointFee*(1+|log b|)^k*P*b^2)*proj S a t b := by
    have loc (i) (_ : i ∈ I t) : D t i ^2*b ≤ (Q t i).card*K*proj (lines S l g i) a t b := by
      have sub : Q t i ⊆ pts S a b t := filter_subset ..
      have h := H (Q t i) (lines S l g i) (fun q => q.x 0) Flag.y (rem a t b) (sx a) (sy t) d b (P*b^2*pointFee)
        (fun _ h => pts_fit hb unit (sub h)) (fun p h => fit ha (tt t ht) p (unit _ (mem_filter.mp h).1))
        hb (bl.trans ll) (by positivity) (cap hb ha unit count sub)
      apply h.trans_eq; change _ * proj (lines S l g i) a t b = _; unfold K; ring
    have sum := combine (I t) (D t) (fun i => (Q t i).card) (fun i => proj (lines S l g i) a t b)
      hb nk (fun _ _ => by positivity) (fun _ _ => proj_nn ..) loc
    have sz : (∑ i ∈ I t, ((Q t i).card:ℝ)) = (pts S a b t).card :=
      sizes _ _ (key l) (fun _ h => mem_image_of_mem _ h)
    rw [sz] at sum
    apply (sum.trans (mul_le_mul_of_nonneg_left (charges S hb bl ha t hg) (by positivity))).trans_eq
    unfold K; ring
  have v := combine T (fun t => ∑ i ∈ I t, D t i) (fun t => (pts S a b t).card) (fun t => proj S a t b)
    hb (by positivity) (fun _ _ => by positivity) (fun _ _ => proj_nn ..) row
  have eq (w : ℝ) : marked S l g φ w = ∑ t ∈ T, ∑ i ∈ I t, onSlice φ S g l a t b w i := by
    unfold marked; rw [sum_comm,← sum_fiberwise_of_maps_to maps]
    exact sum_congr rfl (fun t _ => partition hb φ S g l a t w)
  have sz : (∑ t ∈ T, ((pts S a b t).card:ℝ)) = S.card := sizes S T (sl a b) maps
  rw [sz] at v
  rw [eq,eq,mul_sum,← sum_sub_distrib]; simp_rw [mul_sum,← sum_sub_distrib]; rw [← mul_sum]; exact v

#print axioms along_slices
end
end ObjectiveTransport.Triple.CPZProof.Slice
