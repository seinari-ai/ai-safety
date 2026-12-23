import Pure.ObjectiveDecay
import Pure.ObjectiveSampling

/-! A real-variable high-low inequality in m tangential dimensions. A
compact n-fold primitive supplies 2n powers of angular decay. The ordinary
nonnegative bump difference has two primitives, so it covers m ≤ 4. -/
namespace ObjectiveTransport.Triple.CPZProof
open MeasureTheory Set Real Finset
open scoped ContDiff
noncomputable section
namespace HL

theorem energy (m n : ℕ) [NeZero m] (hm : m ≤ n+n) (F : Source) :
    ∃ A : ℝ, 0 < A ∧ ∀ (S : Finset (Flag m)) (w L : ℝ) (d : Flag m → ℝ),
    (∀ p ∈ S, p.unit) → 0 < w → w ≤ 1 → (∀ p : Flag m, (count S 4 (4*w) w p : ℝ) ≤ L) →
    (∀ p ∈ S, |d p| ≤ 1) →
    (∫ x in Icc (fun _ : Fin m => (-2:ℝ)) (fun _ => 2), ∫ y : ℝ, field (iteratedDeriv n F.val) w d S x y ^2) ≤
      A * ((1+|log w|)*S.card*L*w) := by
  obtain ⟨D,pos,h⟩ := decay m n hm F
  obtain ⟨C,hC,t⟩ := joint_sum m
  refine ⟨D*C,by positivity,?_⟩
  intro S w L d hS hw hw1 hl hd
  refine (expand id (F.wave n) d hw hw1 hS).trans ?_
  calc
    _ ≤ ∑ _p ∈ S, D * (C*(1+|log w|)*L*w) := by
      refine sum_le_sum fun p hp => ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (t S w L hS hw hw1 hl p hp) pos.le)
      rw [mul_sum]; refine sum_le_sum fun q hq => ?_
      refine (le_abs_self _).trans ?_; rw [abs_mul,abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (mul_le_one₀ (hd p hp) (abs_nonneg _) (hd q hq))).trans
        (h p q w hw hw1 (hS p hp) (hS q hq))
    _ = _ := by rw [sum_const,nsmul_eq_mul]; ring

/-- The two sides and their bounded signed weights are independent. -/
def weighted {m : ℕ} (f : ℝ → ℝ) (B S : Finset (Flag m)) (d c : Flag m → ℝ) (w : ℝ) :=
  ∑ q ∈ S, c q * ∑ p ∈ B, d p * f (offset p q / w)

theorem weighted_one {m : ℕ} (f : ℝ → ℝ) (S : Finset (Flag m)) (w : ℝ) :
    weighted f S S (fun _ => 1) (fun _ => 1) w = incidenceSum f S w := by
  simp only [weighted,one_mul,incidenceSum]; rw [sum_comm]

theorem bilinear (m n : ℕ) [NeZero m] (hm : m ≤ n+n) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ t, 1 ≤ |t| → f t = 0)
    (prim : ∀ j : ℕ, ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t, 1 ≤ |t| → F t = 0) ∧
      iteratedDeriv n F = iteratedDeriv j f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (B S : Finset (Flag m)) (d c : Flag m → ℝ) (w P L : ℝ),
      (∀ p ∈ B, p.unit) → (∀ q ∈ S, q.unit) → (∀ p ∈ B, |d p| ≤ 1) → (∀ q ∈ S, |c q| ≤ 1) →
      0 < w → w ≤ 1 →
      (∀ p : Flag m, (count S w (4*w) 4 p : ℝ) ≤ P) →
      (∀ p : Flag m, (count B 4 (4*w) w p : ℝ) ≤ L) →
      (weighted f B S d c w)^2 * w^m ≤ C*(1+|log w|) * B.card * S.card * P * L := by
  choose F smooth out eq using prim
  choose A pos en using fun j => energy m n hm ⟨F j,smooth j,out j⟩
  let K₀ := ∑ j ∈ range (m+2), A j
  have hB : 0 < K₀ := sum_pos (fun j _ => pos j) (nonempty_range_iff.mpr (by omega))
  obtain ⟨K,hK,sample⟩ := sampling (m := m)
  refine ⟨K*K₀,by positivity,?_⟩
  intro B S d c w P L hB₀ hS hd₀ hc hw hw1 hp hl
  have hL : 0 ≤ L := (Nat.cast_nonneg _).trans (hl ⟨0,0,0⟩)
  have u := sample S B w P (K₀*((1+|log w|)*B.card*L*w)) hS hB₀ hw hw1 hp f hf hz
  have v := u (by
    intro j hj d hd
    rw [← eq j]
    exact (en j B w L d hB₀ hw hw1 hl hd).trans (mul_le_mul_of_nonneg_right
      (single_le_sum (f:=A) (fun i _ => (pos i).le) (mem_range.mpr (by omega : j < m+2))) (by positivity))) d hd₀
  let H := field f w d B
  have wgt : ∑ q ∈ S, c q ^ 2 ≤ (S.card:ℝ) := by
    simpa using (sum_le_sum (s := S) (f := fun q => c q ^ 2) (g := fun _ => (1:ℝ)) fun q hq => by
      rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hc q hq))
  have hcs := (sum_mul_sq_le_sq_mul_sq S c (fun q => H q.x q.y)).trans
    (mul_le_mul_of_nonneg_right wgt (sum_nonneg fun _ _ => sq_nonneg _))
  have g : weighted f B S d c w = ∑ q ∈ S, c q * H q.x q.y := by
    simp only [weighted,H,field,atom,line,offset,sub_add_eq_sub_sub]
  rw [g]; apply le_of_mul_le_mul_right _ hw
  rw [mul_assoc,← pow_succ]
  refine (mul_le_mul_of_nonneg_right hcs (pow_nonneg hw.le (m+1))).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left v (Nat.cast_nonneg _)).trans_eq (by ring)

theorem discrepancy (m n : ℕ) [NeZero m] (hm : m ≤ n+n) (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ t, 1 ≤ |t| → f t = 0)
    (prim : ∀ j : ℕ, ∃ F : ℝ → ℝ, ContDiff ℝ ∞ F ∧ (∀ t, 1 ≤ |t| → F t = 0) ∧
      iteratedDeriv n F = iteratedDeriv j f) :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset (Flag m)) (w P L : ℝ), (∀ p ∈ S, p.unit) → 0 < w → w ≤ 1 →
      (∀ p : Flag m, (count S w (4*w) 4 p : ℝ) ≤ P) →
      (∀ p : Flag m, (count S 4 (4*w) w p : ℝ) ≤ L) →
      (incidenceSum f S w)^2 * w^m ≤ C*(1+|log w|) * S.card^2 * P * L := by
  obtain ⟨C,hC,h⟩ := bilinear m n hm f hf hz prim
  refine ⟨C,hC,fun S w P L hS hw sw hp hl => ?_⟩
  have t := h S S (fun _ => 1) (fun _ => 1) w P L hS hS (by simp) (by simp) hw sw hp hl
  rw [weighted_one] at t; exact t.trans_eq (by ring)

#print axioms bilinear

lemma gap {m : ℕ} (S : Finset (Flag m)) (w : ℝ) :
    incidenceSum bump S w - 2*incidenceSum bump S (w/2) = incidenceSum (profile 1) S w := by
  unfold incidenceSum
  rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun p _ => ?_
  rw [mul_sum, ← sum_sub_distrib]; refine sum_congr rfl fun q _ => ?_
  simp only [profile,Nat.zero_add,pow_one]; rw [show offset p q/(w/2) = 2*(offset p q/w) by ring]

end HL
open HL

theorem highLow (m : ℕ) [NeZero m] (hm : m ≤ 4) : HighLow m := by
  obtain ⟨C,hc,h⟩ := discrepancy m 2 hm (profile 1) (profile_smooth 1) (profile_zero 1) profile_pair
  refine ⟨bump,C,1,hc,bump.nonneg',fun _ => bump.le_one,?_,?_,?_⟩
  · intro x hx; apply bump.one_of_mem_closedBall
    simpa [bump,Metric.mem_closedBall,Real.dist_eq] using hx
  · intro x hx; exact bumpOut x (by linarith)
  intro S w P L hS hw hw1 hp hl
  rw [gap,pow_one]; exact h S w P L hS hw hw1 hp hl

#print axioms highLow
end
end ObjectiveTransport.Triple.CPZProof
