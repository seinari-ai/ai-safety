import Pure.ObjectiveSliceField
import Pure.ObjectiveSampling

/-! A width-w slab in x, unit thickness in the auxiliary coordinate g,
and width w/4 in the scaled height. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open MeasureTheory Set Real
open scoped ContDiff Classical
noncomputable section

theorem sampling : ∃ K : ℝ, 0 < K ∧ ∀ (Q B : Finset F) (x y g s z f : F → ℝ) (w P E : ℝ),
    (∀ q ∈ Q, |x q| ≤ 1 ∧ |y q| ≤ 1 ∧ |g q| ≤ 1) →
    (∀ p ∈ B, |s p| ≤ 1 ∧ |z p| ≤ 4 ∧ |f p| ≤ 1) → 0 < w → w ≤ 1 → 0 ≤ P →
    (∀ X Y : ℝ, ((Q.filter (fun q => |x q-X| ≤ 10*w ∧ |y q-Y| ≤ 10*w)).card:ℝ) ≤ P) →
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → (∀ t, 1 ≤ |t| → φ t = 0) →
    (∀ j : ℕ, j ≤ 3 → ∀ d : F → ℝ, (∀ p ∈ B, |d p| ≤ 1) →
      (∫ X in Icc (fun _ : Fin 2 => (-2:ℝ)) (fun _ => 2), ∫ Y : ℝ,
        (beamField (iteratedDeriv j φ) w d s z f B X Y)^2) ≤ E) →
    (∑ q ∈ Q, (beamField φ w (fun _ => 1) s z f B ![x q,g q] (y q/4))^2)*w^2 ≤ K*P*E := by
  refine ⟨256,by norm_num,?_⟩
  intro Q B x y g s z f w P E hq hb hw lw _ hp φ hf hz he
  let loc (q : F) : F := ⟨![x q,g q],y q/4,0⟩
  let W : Fin 2 → ℝ := ![w,1]
  have qu (q) (h : q ∈ Q) : (loc q).unit := by
    obtain ⟨a,b,c⟩ := hq q h
    refine ⟨fun i => ?_,by simp [loc,abs_div]; linarith,by simp [loc]⟩
    fin_cases i <;> simp [loc,a,c]
  have cap (t : (Fin 2 → ℝ) × ℝ) :
      ((Q.filter fun q => t ∈ Sampling.patch (loc q) W (w/4)).card : ℝ) ≤ P := by
    apply le_trans _ (hp (t.1 0) (4*t.2)); apply Nat.cast_le.mpr; apply Finset.card_le_card
    intro q h; obtain ⟨h,⟨a,b⟩,⟨c,d⟩⟩ := Finset.mem_filter.mp h
    have a0 : x q ≤ t.1 0 := a 0; have b0 : t.1 0 ≤ x q+w := b 0
    simp only [loc] at c d
    exact Finset.mem_filter.mpr ⟨h,abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩⟩
  have t := Sampling.anisotropic Q B loc (beam s z f w) W (w/4) P E
    (fun p h => beam_unit hw lw (hb p h)) qu (by positivity) (by linarith)
    (by intro i; fin_cases i <;> simp [W,hw]) (by intro i; fin_cases i <;> simp [W,lw])
    (by
      intro p h i; obtain ⟨a,_,b⟩ := hb p h
      fin_cases i <;> simp [beam,W,abs_div,abs_mul,abs_of_pos hw]
      · linarith [mul_le_mul_of_nonneg_right a hw.le]
      · linarith [mul_le_mul_of_nonneg_left b hw.le]) cap φ hf hz he (fun _ => 1) (by simp)
  simp only [W,Fin.prod_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,mul_one] at t
  change (∑ q ∈ Q, (beamField φ w (fun _ => 1) s z f B ![x q,g q] (y q/4))^2)*w*(w/4) ≤ 4^3*P*E at t
  linarith only [t]

#print axioms sampling
end
end ObjectiveTransport.Triple.CPZProof.Slice
