import Pure.ObjectiveDensity

/-! Uniform nodes in integrated density space have the required physical
spacing near every parameter, paying O(ε²) per step for density variation. -/
namespace ObjectiveTransport.Envelope
noncomputable section
variable {n : ℕ} {e a b x h : ℝ}

def delta (e : ℝ) := e + 16*e^2
def width (e x : ℝ) := 8/3*e*K x

theorem nodes (he : 0 < e) (hn : (n:ℝ)*delta e ≤ coefficient) :
    ∃ p : Fin (n+1) → ℝ, (∀ i, p i ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ i j, i ≠ j → delta e ≤ |F (p i)-F (p j)| := by
  have pos : 0 < delta e := by unfold delta; positivity
  have ex (i : Fin (n+1)) : i.val*delta e ∈ F '' Set.Icc (0:ℝ) 1 := by
    apply intermediate_value_Icc zero_le_one F_cont.continuousOn
    rw [F_zero,F_one]; exact ⟨by positivity,(mul_le_mul_of_nonneg_right
      (show (i.val:ℝ) ≤ n by exact_mod_cast Nat.le_of_lt_succ i.isLt) pos.le).trans hn⟩
  choose p hp eq using ex
  refine ⟨p,hp,fun i j ne => ?_⟩
  rw [eq,eq,le_abs]; rcases lt_or_gt_of_ne ne with h|h
  · right; linarith [mul_le_mul_of_nonneg_right
      (show (i.val:ℝ)+1 ≤ j.val by exact_mod_cast (show i.val+1 ≤ j.val from h)) pos.le]
  · left; linarith [mul_le_mul_of_nonneg_right
      (show (j.val:ℝ)+1 ≤ i.val by exact_mod_cast (show j.val+1 ≤ i.val from h)) pos.le]

theorem spacing (he : 0 < e) (se : e ≤ 1/16)
    (ax : |a-x| ≤ 4*e) (bx : |b-x| ≤ 4*e) (sep : delta e ≤ |F a-F b|) :
    width e x ≤ |a-b| := by
  wlog ab : a ≤ b generalizing a b
  · rw [abs_sub_comm]; exact this bx ax (by rwa [abs_sub_comm]) (le_of_not_ge ab)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (F_mono ab))] at sep
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr ab)]
  have pos : 0 < K x-4*e := by linarith [K_low x]
  have bound := F_upper ab pos (fun t ht => by
    have d : |t-x| ≤ 4*e := abs_le.mpr ⟨by linarith [(abs_le.mp ax).1,ht.1],by linarith [(abs_le.mp bx).2,ht.2]⟩
    linarith [(abs_sub_le_iff.mp ((K_lip t x).trans d)).2])
  have sec := (mul_le_mul_of_nonneg_right sep pos.le).trans bound
  unfold width; unfold delta at sec
  linarith [mul_le_mul_of_nonneg_right (K_low x) (sq_nonneg e),mul_le_mul_of_nonneg_right se (sq_nonneg e),sq_nonneg e]

/-- Shift the open interval of radius h to contain at most one packed node,
keeping its centre within h/2 of x. -/
theorem shift (p : Fin n → ℝ) (sep : ∀ i j, i ≠ j → |p i-x| ≤ 3*h/2 → |p j-x| ≤ 3*h/2 → h ≤ |p i-p j|)
    (pos : 0 < h) : ∃ z, |z-x| ≤ h/2 ∧ ∀ i j, |p i-z| < h → |p j-z| < h → i = j := by
  by_cases has : ∃ i, |p i-x| ≤ h/2
  · obtain ⟨k,hk⟩ := has
    have one (i) (hi : |p i-p k| < h) : i = k := by
      by_contra ne
      exact hi.not_ge (sep i k ne (by linarith [abs_sub_le (p i) (p k) x]) (by linarith))
    exact ⟨_,hk,fun i j hi hj => (one i hi).trans (one j hj).symm⟩
  push Not at has
  refine ⟨x+h/2,by rw [add_sub_cancel_left,abs_of_pos (by positivity : 0 < h/2)],?_⟩
  intro i j hi hj
  have range (i) (s : |p i-(x+h/2)| < h) : h/2 < p i-x ∧ p i-x < 3*h/2 := by
    rcases lt_abs.mp (has i) with lt|lt <;> constructor <;> linarith [(abs_lt.mp s).1,(abs_lt.mp s).2]
  have a := range i hi; have b := range j hj
  by_contra ne
  exact (show |p i-p j| < h from abs_lt.mpr ⟨by linarith,by linarith⟩).not_ge
    (sep i j ne (abs_le.mpr ⟨by linarith,by linarith⟩) (abs_le.mpr ⟨by linarith,by linarith⟩))

#print axioms nodes
#print axioms spacing
#print axioms shift
end
end ObjectiveTransport.Envelope
