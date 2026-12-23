import Pure.ObjectivePhase

/-! High-order dyadic differences and stable coarse-side inversion. -/
namespace ObjectiveTransport.Triple.CPZProof
open Real
noncomputable section

def cascade (I : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => I
  | j+1 => fun w => cascade I j w - 2^(j+1)*cascade I j (w/2)

def delta (J : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => J
  | j+1 => fun w => delta J j w - 2^j*delta J j (w/2)

theorem delta_norm (I : ℝ → ℝ) (j : ℕ) (w : ℝ) :
    delta (fun t => I t / t) j w = cascade I j w / w := by
  induction j generalizing w with
  | zero => rfl
  | succ j ih => simp only [delta,cascade,ih,div_div_eq_mul_div,pow_succ]; ring

/-- The factor two between successive weights absorbs both appearances of
an interior difference in the coarse-side triangular recurrence. -/
private def energy (J : ℝ → ℝ) : ℕ → ℝ → ℝ
  | 0 => fun x => |delta J 1 x|
  | j+1 => fun x => energy J j x + 2^(j+1)*|delta J (j+2) x|

private lemma first_le (J : ℝ → ℝ) (r : ℕ) (x : ℝ) : |delta J 1 x| ≤ energy J r x := by
  induction r with
  | zero => exact le_rfl
  | succ r ih => exact ih.trans (le_add_of_nonneg_right (by positivity))

private lemma step (J : ℝ → ℝ) (r : ℕ) (x : ℝ) :
    2*energy J r x ≤ energy J r (2*x) + |delta J (r+2) (2*x)| := by
  have up (j : ℕ) : 2^j*|delta J j x| ≤ |delta J j (2*x)| + |delta J (j+1) (2*x)| := by
    have a := abs_sub (delta J j (2*x)) (delta J (j+1) (2*x))
    conv_lhs at a => rw [delta]; simp only [show 2*x/2 = x by ring,sub_sub_cancel,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^j)]
    exact a
  induction r with
  | zero => simpa only [energy,pow_one] using up 1
  | succ r ih =>
    have f := up (r+2)
    rw [pow_succ _ (r+1)] at f
    have c := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 1 ≤ r+1 by omega)) (abs_nonneg (delta J (r+2) (2*x)))
    rw [pow_one] at c
    simp only [energy]; linarith only [ih,f,c]

private lemma coarse (j : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (J : ℝ → ℝ) (x K : ℝ), 0 < x →
    (∀ w, x/2^j ≤ w → w ≤ x → |J w| ≤ K) → |delta J j x| ≤ C*K := by
  induction j with
  | zero => exact ⟨1,zero_lt_one,fun J x K _ h => by simpa [delta] using h x (by simp) le_rfl⟩
  | succ j ih =>
    obtain ⟨C,hC,ih⟩ := ih
    refine ⟨C+2^j*C,by positivity,fun J x K hx h => ?_⟩
    rw [pow_succ,← div_div] at h
    have l := ih J x K hx (fun w hl hu => h w (by linarith [show 0 < x/2^j by positivity]) hu)
    have r := ih J (x/2) K (by positivity) (fun w hl hu => h w (by rwa [div_right_comm]) (by linarith))
    simp only [delta]; refine (abs_sub ..).trans ?_
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^j),add_mul,mul_assoc]
    exact add_le_add l (mul_le_mul_of_nonneg_left r (by positivity))

private lemma init (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (J : ℝ → ℝ) (x K : ℝ), 0 < x →
    (∀ w, x/2^(r+1) ≤ w → w ≤ x → |J w| ≤ K) → energy J r x ≤ C*K := by
  induction r with
  | zero => exact coarse 1
  | succ r ih =>
    obtain ⟨C,hC,ih⟩ := ih; obtain ⟨B,hB,d⟩ := coarse (r+2)
    refine ⟨C+2^(r+1)*B,by positivity,fun J x K hx h => ?_⟩
    have a := ih J x K hx (fun w hl hu => h w ((div_le_div_of_nonneg_left hx.le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.le_succ _))).trans hl) hu)
    rw [add_mul,mul_assoc]; exact add_le_add a (mul_le_mul_of_nonneg_left (d J x K hx h) (by positivity))

private lemma iterate (J : ℝ → ℝ) (r : ℕ) {b A E F : ℝ} (hb : 0 < b) (he : 0 ≤ E)
    (err : ∀ w, b ≤ w → w ≤ A → |delta J (r+2) w| ≤ E+(w/b)*F)
    (n : ℕ) (x : ℝ) (hx : b ≤ x) (hn : 2^n*x ≤ A) :
    energy J r x ≤ energy J r (2^n*x)/2^n + E + n*(x/b)*F := by
  induction n generalizing x with
  | zero => simp; exact he
  | succ n ih =>
    rw [pow_succ,mul_assoc] at hn
    have s := step J r x
    have xp := hb.trans_le hx
    have t := ih (2*x) (by linarith) hn
    have u := err (2*x) (by linarith) ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))).trans hn)
    rw [Nat.cast_succ,pow_succ,mul_assoc,← div_div]
    rw [mul_div_assoc] at t u
    linarith only [s,t,u]

/-- A uniform error sums geometrically. An error linear in the width
contributes once per scale. Initial values enter with weight b/A. -/
theorem invert_mixed (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (J : ℝ → ℝ) (b A K E F : ℝ),
    0 < b → b ≤ A → 0 ≤ K → 0 ≤ E → 0 ≤ F →
    (∀ w, b ≤ w → w ≤ A → |delta J (r+1) w| ≤ E+(w/b)*F) →
    (∀ w, A/2^(r+2) ≤ w → w ≤ A → |J w| ≤ K) →
    |delta J 1 b| ≤ C * ((b/A)*K + E + (1+|log (b/A)|)*F) := by
  cases r with
  | zero =>
    refine ⟨1,zero_lt_one,fun J b A K E F hb ba hk _ hf err _ => ?_⟩
    have ha := hb.trans_le ba
    have p := err b le_rfl ba; rw [div_self hb.ne',one_mul] at p
    linarith [show 0 ≤ (b/A)*K by positivity,mul_nonneg (abs_nonneg (log (b/A))) hf]
  | succ r =>
    obtain ⟨B,hB,H⟩ := init r
    have hp : 0 < log 2 := log_pos (by norm_num)
    let C := 2*B+1+(log 2)⁻¹
    refine ⟨C,by unfold C; positivity,fun J b A K E F hb ba hk he hf err first => ?_⟩
    have ha := hb.trans_le ba
    obtain ⟨n,l,u⟩ := exists_nat_pow_near ((one_le_div hb).mpr ba) (by norm_num : (1:ℝ) < 2)
    have bound := (le_div_iff₀ hb).mp l
    have last := (div_lt_iff₀ hb).mp u
    have t := iterate J r hb he err n b le_rfl bound
    rw [div_self hb.ne',mul_one] at t
    have d : A/2 < 2^n*b := by rw [pow_succ] at last; linarith
    have a := H J (2^n*b) K (by positivity) (fun w hw hw' => first w (by
      rw [pow_succ _ (r+2),← div_div,div_right_comm]
      exact (div_le_div_of_nonneg_right d.le (by positivity)).trans ((div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_succ (r+1)))).trans hw))
      (hw'.trans bound))
    have start : energy J r (2^n*b)/2^n ≤ C*((b/A)*K) := by
      apply (div_le_div_of_nonneg_right a (by positivity)).trans
      rw [show B*K/2^n = B*(1/2^n)*K by ring,← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ hk
      have cb : 2*B ≤ C := by unfold C; linarith [inv_pos.mpr hp]
      have q : 1/(2:ℝ)^n ≤ 2*(b/A) := by rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) ha]; linarith
      exact (mul_le_mul_of_nonneg_left q hB.le).trans
        (by rw [← mul_assoc,mul_comm B]; exact mul_le_mul_of_nonneg_right cb (by positivity))
    have steps : (n:ℝ) ≤ C*(1+|log (b/A)|) := by
      have ll := log_le_log (by positivity) l
      rw [log_pow,log_div ha.ne' hb.ne'] at ll
      have s : (n:ℝ) ≤ |log (b/A)| / log 2 := by
        rw [le_div_iff₀ hp,log_div hb.ne' ha.ne']; linarith [neg_le_abs (log b-log A)]
      rw [div_eq_inv_mul] at s
      exact s.trans (mul_le_mul (by unfold C; linarith : (log 2)⁻¹ ≤ C) (by linarith) (abs_nonneg _) (by unfold C; positivity))
    have ce : E ≤ C*E := le_mul_of_one_le_left he (by unfold C; linarith [inv_pos.mpr hp])
    exact (first_le J r b).trans (t.trans (by linarith only [start,ce,mul_le_mul_of_nonneg_right steps hf]))

theorem invert (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (J : ℝ → ℝ) (b A K E : ℝ),
    0 < b → b ≤ A → 0 ≤ K → 0 ≤ E →
    (∀ w, b ≤ w → w ≤ A → |delta J (r+1) w| ≤ E) →
    (∀ w, A/2^(r+2) ≤ w → w ≤ A → |J w| ≤ K) →
    |delta J 1 b| ≤ C * ((b/A)*K + E) := by
  obtain ⟨C,hC,H⟩ := invert_mixed r
  refine ⟨C,hC,fun J b A K E hb ba hk he err first => ?_⟩
  simpa using H J b A K E 0 hb ba hk he le_rfl (by simpa using err) first

theorem invert_weighted (r : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ (J : ℝ → ℝ) (b A K E : ℝ),
    0 < b → b ≤ A → 0 ≤ K → 0 ≤ E →
    (∀ w, b ≤ w → w ≤ A → |delta J (r+1) w| ≤ (w/b)*E) →
    (∀ w, A/2^(r+2) ≤ w → w ≤ A → |J w| ≤ K) →
    |delta J 1 b| ≤ C * ((b/A)*K + (1+|log (b/A)|)*E) := by
  obtain ⟨C,hC,H⟩ := invert_mixed r
  refine ⟨C,hC,fun J b A K E hb ba hk he err first => ?_⟩
  simpa using H J b A K 0 E hb ba hk le_rfl he (by simpa using err) first

/-- At every order ≥2 the linear weight really costs one logarithm.
Take J(w) = -2(w/b)log w: its initial contribution bK is bounded by 2,
while the first difference at b grows like |log b|. -/
theorem linear_witness (r : ℕ) : ∃ E : ℝ, 0 ≤ E ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
    ∃ J : ℝ → ℝ, (∀ w, 0 < w → w ≤ 1 → J w ∈ Set.Icc 0 (2/b)) ∧
      (∀ w, 0 < w → |delta J (r+2) w| = (w/b)*E) ∧
      |log b| - log 2 ≤ |delta J 1 b| := by
  let f := fun b w : ℝ => -2*(w/b)*log w
  have diff (b w : ℝ) (hw : 0 < w) : delta (f b) 1 w = -(w/b)*(log w + log 2) := by
    simp only [delta,f,pow_zero,log_div hw.ne' (by norm_num : (2:ℝ) ≠ 0)]; ring
  have power (j : ℕ) : ∃ c : ℝ, ∀ b w : ℝ, 0 < w → delta (f b) (j+2) w = w/b*c := by
    induction j with
    | zero =>
      refine ⟨-log 2,fun b w hw => ?_⟩
      change delta (f b) 1 w - 2^1*delta (f b) 1 (w/2) = _
      rw [diff b w hw,diff b _ (by positivity),log_div hw.ne' (by norm_num)]; ring
    | succ j ih =>
      obtain ⟨c,h⟩ := ih; refine ⟨(1-2^(j+1))*c,fun b w hw => ?_⟩
      change delta (f b) (j+2) w - 2^(j+2)*delta (f b) (j+2) (w/2) = _
      rw [h b w hw,h b _ (by positivity),pow_succ _ (j+1)]; ring
  obtain ⟨c,h⟩ := power r
  refine ⟨|c|,abs_nonneg _,fun b hb lb => ⟨f b,?_,?_,?_⟩⟩
  · intro w hw lw
    have k := log_le_sub_one_of_pos (inv_pos.mpr hw); rw [log_inv] at k
    have t := mul_le_mul_of_nonneg_right k hw.le; rw [sub_mul,inv_mul_cancel₀ hw.ne'] at t
    refine ⟨mul_nonneg_of_nonpos_of_nonpos (by have := div_pos hw hb; linarith) (log_nonpos hw.le lw),?_⟩
    unfold f; rw [show -2*(w/b)*log w = -2*w*log w/b by ring]
    exact div_le_div_of_nonneg_right (by linarith) hb.le
  · intro w hw; rw [h b w hw,abs_mul,abs_of_pos (div_pos hw hb)]
  · rw [diff b b hb,div_self hb.ne',neg_one_mul,abs_neg,abs_of_nonpos (log_nonpos hb.le lb)]
    linarith [neg_le_abs (log b + log 2)]

#print axioms invert
#print axioms invert_weighted
#print axioms linear_witness
end
end ObjectiveTransport.Triple.CPZProof
