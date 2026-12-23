import SmoothRates.PolyRank
import SmoothRates.Linear
import SmoothRates.Pinball

/-!
# Polyhedral calibration versus smooth calibration on the same experiment

The dimension gain is in the reverse direction: one smooth report suffices,
whereas every finite panel loss requires as many reports as questions.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates.Shells
variable {J E : Type*} [Fintype J] {j : J}

def correct (d : Law j) := {a | gap d a = 0}

theorem scalar_calibrated (j : J) : Calibrated (P (j := j)) correct (scalar j) (read J) := by
  apply (root_rate j).calibration
  intro d a hn
  exact sq_pos_of_ne_zero hn

theorem poly_lower [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Type*} [Finite T] [Nonempty T] (D : T → Panel (Outcome J) E) {ψ : E → Action J}
    (hc : Calibrated (P (j := j)) correct (Panel.roof D) ψ) : Fintype.card J ≤ finrank ℝ E := by
  obtain ⟨S,hs,ho⟩ := Polyhedral.list D
  have hf (d : Law j) := (hc d).1
  rw [← finrank_pi ℝ]
  apply Tangent.list_rank (Panel.roof_convex (Panel.bounded_finite D)) (fun _ => one_pos)
    (center hf) hc hs (fun i => ho _ (full_support i) (hf i)) (contrast J)
  intro v hv
  obtain ⟨x,z,B,he,hx,_,hz⟩ := all_chords j v hv
  exact ⟨x,z,B,he,Tangent.excludes hx,Tangent.excludes hz⟩

def pieces (J : Type*) [Fintype J] (t : Bool) : Panel (Outcome J) (Vector J) :=
  if t then ⟨fun y => (-sign y.2) • LinearMap.proj y.1,fun _ => 1⟩ else ⟨fun _ => 0,fun _ => 0⟩

def hinge (y : Outcome J) (u : Vector J) := Panel.roof (pieces J) y u

theorem hinge_value (y : Outcome J) (u : Vector J) : hinge y u = max 0 (1-sign y.2*u y.1) := by
  have hb := Panel.under_roof (Panel.bounded_finite (pieces J))
  apply le_antisymm
  · apply Panel.roof_le
    intro b
    cases b
    · simp [pieces,Panel.eval]
    · simp [pieces,Panel.eval,sub_eq_add_neg]
  · apply max_le
    · simpa [hinge,pieces,Panel.eval] using hb false y u
    · simpa [hinge,pieces,Panel.eval,sub_eq_add_neg] using hb true y u

def pay (s u : ℝ) := (1+s)*max 0 (1-u) + (1-s)*max 0 (1+u)

theorem hinge_risk (x u : Vector J) : risk hinge (weights x) u = ∑ i, pay (x i) (u i) := by
  rw [risk,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  rw [Fintype.sum_bool,yes,no,hinge_value,hinge_value]
  simp [pay,sign,sub_eq_add_neg]

theorem hinge_step (s u : ℝ) (hs : |s| ≤ 1/4) :
    pay s (sign (bit s)) + 2*(if bit u = bit s then 0 else |s|) ≤ pay s u := by
  have h₁ : 0 ≤ 1+s := by linarith [(abs_le.mp hs).1]
  have h₂ : 0 ≤ 1-s := by linarith [(abs_le.mp hs).2]
  have a := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (1-u)) h₁
  have b := mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (1+u)) h₂
  have c := le_max_left (0:ℝ) (1-u)
  have d := le_max_left (0:ℝ) (1+u)
  by_cases h : 0 < s
  · by_cases k : 0 < u
    · norm_num [pay,sign,bit,h,k]
      linarith [mul_nonneg h.le c,
        mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (1-u)) h₂]
    · norm_num [pay,sign,bit,h,k,abs_of_pos h]
      linarith [mul_nonpos_of_nonneg_of_nonpos h.le (le_of_not_gt k)]
  · by_cases k : 0 < u
    · norm_num [pay,sign,bit,h,k,abs_of_nonpos (le_of_not_gt h)]
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) k.le]
    · norm_num [pay,sign,bit,h,k]
      linarith [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) d,
        mul_le_mul_of_nonneg_left (le_max_right (0:ℝ) (1+u)) h₁]

theorem hinge_rate (j : J) : Transfer (P (j := j)) gap hinge answers 2 := by
  let v (d : Law j) (i : J) := sign (bit (d.bias i))
  have bound (d : Law j) (u : Vector J) :
      risk hinge (P d) (v d) + 2 * gap d (answers u) ≤ risk hinge (P d) u := by
    rw [P,hinge_risk,hinge_risk,gap,regret,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hinge_step _ _ (bias_bound d i)
  refine ⟨by norm_num,fun d => ⟨risk hinge (P d) (v d),forall_mem_range.mpr fun u => ?_⟩,
    fun d _ hb u => (add_le_add_left (hb _) _).trans (bound d u)⟩
  linarith [bound d u,gap_nonneg d (answers u)]

theorem poly_upper (j : J) : Calibrated (P (j := j)) correct (Panel.roof (pieces J)) answers := by
  apply (hinge_rate j).calibration
  exact fun d a hn => lt_of_le_of_ne (gap_nonneg d a) (Ne.symm hn)

/-- The lower bound one also holds for plain calibration. -/
theorem calibration_positive [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Loss (Outcome J) E} {ψ : E → Action J}
    (hc : Calibrated (P (j := j)) correct L ψ) : 0 < finrank ℝ E := by
  rw [finrank_pos_iff]
  by_contra! hs
  let x : Vector J := fun _ => if ψ 0 j then -1 else 1
  have hx : Cone j x := by cases h : ψ 0 j <;> simp [Cone,x,h]
  have hn : ψ 0 j ≠ answers x j := by cases h : ψ 0 j <;> norm_num [answers,bit,x,h]
  obtain ⟨d,_,_,_,_,he⟩ := Tangent.excludes (rays hx j (abs_pos.mp hx.1) (B := {ψ 0}) (by simp [hn])) 0
  exact he (ψ 0) rfl (Tangent.chosen hc (i := d) (u := 0) fun v =>
    (congrArg (risk L (P d)) (Subsingleton.elim 0 v)).le)

theorem positive [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {L : Loss (Outcome J) E} {ψ : E → Action J} {c : ℝ}
    (ht : Transfer (P (j := j)) (Root gap) L ψ c) : 0 < finrank ℝ E :=
  calibration_positive (j := j) (ht.calibration fun _ _ hn => sq_pos_of_ne_zero hn)

end SmoothRates.Shells
