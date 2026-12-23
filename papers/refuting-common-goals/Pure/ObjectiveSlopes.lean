import Pure.ObjectiveBranch

/-! A finite descent with moving base point and varying comparison scale.
Each bad move decreases a nonnegative slope by at least γ/B. -/
namespace ObjectiveTransport.Triple.CPZProof

theorem slopeTree {γ B : ℝ} (hg : 0 < γ) (hb : 1 ≤ B) :
    ∃ r : ℝ, 0 < r ∧ ∀ (W : ℝ → ℝ → ℝ) (X : ℝ → ℝ) (L i j : ℝ), 0 < L → i ≤ j →
    (∀ u, i ≤ u → u ≤ j → ∀ t, 0 ≤ t → t ≤ L → 0 ≤ W u t ∧ W u t ≤ 2*t) →
    ∃ u t : ℝ, i ≤ u ∧ u ≤ j ∧ X u ≤ X i + L/4 ∧ r*L ≤ t ∧ B*t ≤ L/4 ∧
      ∀ v s : ℝ, u ≤ v → v ≤ j → X v ≤ X u + t → 0 ≤ s → s ≤ L → s ≤ B*t →
        W u t * s ≤ (W v s + γ*t) * t := by
  have bp : 0 < B := by linarith
  have gp := div_pos hg bp
  obtain ⟨N,hN⟩ := exists_nat_gt (2/(γ/B))
  let c := min 1 (γ/2)
  have cp : 0 < c := by unfold c; positivity
  have cu : c ≤ 1 := min_le_left ..
  have cg : c ≤ γ/2 := min_le_right ..
  let a := 1/(4*(B+1)^N)
  have ap : 0 < a := by unfold a; positivity
  refine ⟨c^N*a,by positivity,fun W X L i j hL ij bd => ?_⟩
  by_contra! bad
  let T := a*L
  have tp : 0 < T := mul_pos ap hL
  have ub (k : ℕ) (hk : k ≤ N) : (B+1)^k*T ≤ L/4 := by
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ B+1) hk) tp.le).trans
    unfold T a; field_simp; exact le_rfl
  have step (k : ℕ) (hk : k ≤ N) : ∃ u t : ℝ, i ≤ u ∧ u ≤ j ∧ X u ≤ X i + (B+1)^k*T ∧
      c^k*T ≤ t ∧ t ≤ (B+1)^k*T ∧ W u t ≤ (2-k*(γ/B))*t := by
    induction k with
    | zero =>
      have l : T ≤ L/4 := by simpa using ub 0 (Nat.zero_le _)
      exact ⟨i,T,le_rfl,ij,by simpa using tp.le,by simp,by simp,by simpa using (bd i le_rfl ij T tp.le (by linarith)).2⟩
    | succ k ih =>
      obtain ⟨u,t,iu,uj,xu,ct,tu,wt⟩ := ih (by omega)
      have tpos := (show 0 < c^k*T by positivity).trans_le ct
      have t4 := tu.trans (ub k (by omega))
      have low : c^N*a*L ≤ t := by
        rw [mul_assoc]; exact (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one cp.le cu (by omega : k ≤ N)) tp.le).trans ct
      obtain ⟨v,s,uv,vj,xv,sp,sl,sb,loss⟩ := bad u t iu uj (by linarith [ub k (by omega)]) low (by
        have z := ub (k+1) hk; rw [pow_succ',mul_assoc] at z
        exact (mul_le_mul (by linarith) tu tpos.le (by positivity)).trans z)
      have wv := (bd v (iu.trans uv) vj s sp sl).1
      have wu := (bd u iu uj t tpos.le (by linarith)).2
      have move : W v s + γ*t < (2-k*(γ/B))*s := by
        apply lt_of_mul_lt_mul_right _ tpos.le
        linarith only [loss,mul_le_mul_of_nonneg_right wt sp]
      have lo : c*t ≤ s := by
        apply le_of_mul_le_mul_right _ tpos
        linarith only [loss,mul_le_mul_of_nonneg_right wu sp,mul_nonneg wv tpos.le,
          mul_le_mul_of_nonneg_right cg (sq_nonneg t)]
      refine ⟨v,s,iu.trans uv,vj,?_,?_,?_,?_⟩
      · rw [pow_succ',mul_assoc]; linarith [le_mul_of_one_le_left (by positivity : 0 ≤ (B+1)^k*T) hb]
      · rw [pow_succ',mul_assoc]; exact (mul_le_mul_of_nonneg_left ct cp.le).trans lo
      · rw [pow_succ',mul_assoc]; exact sb.trans (mul_le_mul (by linarith) tu tpos.le (by positivity))
      · have p := mul_le_mul_of_nonneg_left sb gp.le
        rw [← mul_assoc,div_mul_cancel₀ _ bp.ne'] at p
        rw [Nat.cast_succ]; linarith only [move,p]
  obtain ⟨u,t,iu,uj,_,ct,tu,wt⟩ := step N le_rfl
  have tpos := (show 0 < c^N*T by positivity).trans_le ct
  have neg : 2-(N:ℝ)*(γ/B) < 0 := by linarith [(div_lt_iff₀ gp).mp hN]
  exact (mul_neg_of_neg_of_pos neg tpos).not_ge
    ((bd u iu uj t tpos.le (by linarith [ub N le_rfl])).1.trans wt)

#print axioms slopeTree
end ObjectiveTransport.Triple.CPZProof
