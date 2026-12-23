import Pure.ObjectiveMask

namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real
noncomputable section
variable {S : Finset F} {a t b l P : ℝ} {g : F → ℝ}

theorem combine {ι : Type} (I : Finset ι) (D N E : ι → ℝ) {K : ℝ} (hb : 0 < b) (hk : 0 ≤ K)
    (nn : ∀ i ∈ I, 0 ≤ N i) (en : ∀ i ∈ I, 0 ≤ E i)
    (h : ∀ i ∈ I, (D i)^2*b ≤ N i*K*E i) :
    (∑ i ∈ I, D i)^2*b ≤ (∑ i ∈ I, N i)*K*(∑ i ∈ I, E i) := by
  have u : |∑ i ∈ I, D i| * √b ≤ ∑ i ∈ I, √(N i*K)*√(E i) := by
    apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs ..) (sqrt_nonneg _)).trans
    rw [sum_mul]; apply sum_le_sum; intro i hi
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,sq_abs,sq_sqrt hb.le,mul_pow,sq_sqrt (mul_nonneg (nn i hi) hk),sq_sqrt (en i hi)]
    exact h i hi
  have s := (pow_le_pow_left₀ (by positivity) u 2).trans (sum_mul_sq_le_sq_mul_sq I (fun i => √(N i*K)) (fun i => √(E i)))
  rw [mul_pow,sq_abs,sq_sqrt hb.le] at s
  apply s.trans_eq; rw [sum_mul I N K]; apply congrArg₂ (· * ·)
  · exact sum_congr rfl fun i hi => sq_sqrt (mul_nonneg (nn i hi) hk)
  · exact sum_congr rfl fun i hi => sq_sqrt (en i hi)

def pointFee : ℝ := 30^5*11^2*11

theorem pointFee_pos : 0 < pointFee := by unfold pointFee; positivity

theorem cap (hb : 0 < b) (ha : |a| ≤ 1/2) (unit : ∀ p ∈ S, p.unit)
    (pc : mass S b b 1 ≤ P*b^2) {Q : Finset F} (sub : Q ⊆ pts S a b t) (X Y : ℝ) :
    ((Q.filter (fun q => |q.x 0-X| ≤ 10*b ∧ |q.y-Y| ≤ 10*b)).card:ℝ) ≤ P*b^2*pointFee := by
  let o : F := ⟨![X,a*X+t],Y,0⟩
  apply le_trans _ ((count_le S (11*b) (11*b) 1 o).trans ?_)
  · apply Nat.cast_le.mpr; apply card_le_card; intro q hq
    obtain ⟨hq,x,y⟩ := mem_filter.mp hq
    obtain ⟨qs,e⟩ := mem_filter.mp (sub hq)
    have w := slab hb a q; rw [e] at w
    have d : |a*(q.x 0-X)| ≤ 1/2*(10*b) := by rw [abs_mul]; gcongr
    refine mem_filter.mpr ⟨qs,fun i => ?_,?_,fun i => by simpa [o] using (unit q qs).2.2 i⟩
    · fin_cases i
      · simpa [o] using (show |q.x 0-X| ≤ 11*b by linarith)
      · change |q.x 1-(a*X+t)| ≤ 11*b; rw [abs_le] at d w ⊢; constructor <;> linarith
    · simpa [o,offset,pairing] using (show |q.y-Y| ≤ 11*b by linarith)
  · have r : Radius b b 1 := ⟨hb,hb,by norm_num,by linarith⟩
    have R : Radius (11*b) (11*b) 1 := ⟨by positivity,by positivity,by norm_num,by linarith⟩
    have h := mass_grow S r R (by linarith) (by linarith) le_rfl
    rw [mul_div_cancel_right₀ _ hb.ne',one_div,inv_one,one_pow,mul_one] at h
    exact h.trans (mul_le_mul_of_nonneg_right pc pointFee_pos.le)

def sx (a : ℝ) (p : F) := c p+a*d p
def sy (t : ℝ) (p : F) := z p+t*d p
def rem (a t b : ℝ) (q : F) := (q.x 1-a*q.x 0-t)/b

theorem fit (ha : |a| ≤ 1/2) (ht : |t| ≤ 3) (p : F) (u : p.unit) :
    |sx a p| ≤ 1 ∧ |sy t p| ≤ 4 ∧ |d p| ≤ 1 := by
  have v : |d p| ≤ 1/2 := by unfold d; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [u.2.2 1]
  have h : |c p| ≤ 1/2 := by unfold c; rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith [u.2.2 0]
  have y : |z p| ≤ 2 := (abs_sub ..).trans (by linarith [u.2.1,pairing_le u.2.2 u.1])
  exact ⟨(abs_add_le ..).trans (by rw [abs_mul]; linarith [mul_le_mul ha v (abs_nonneg _) (by norm_num)]),
    (abs_add_le ..).trans (by rw [abs_mul]; linarith [mul_le_mul ht v (abs_nonneg _) (by norm_num)]),by linarith⟩

theorem pts_fit (hb : 0 < b) (unit : ∀ p ∈ S, p.unit) {q : F} (h : q ∈ pts S a b t) :
    |q.x 0| ≤ 1 ∧ |q.y| ≤ 1 ∧ |rem a t b q| ≤ 1 := by
  obtain ⟨m,rfl⟩ := mem_filter.mp h
  exact ⟨(unit q m).1 0,(unit q m).2.1,by rw [rem,abs_div,abs_of_pos hb,div_le_one hb]; exact slab hb ..⟩

def onSlice (φ : ℝ → ℝ) (S : Finset F) (g : F → ℝ) (l a t b w : ℝ) (i : Key) :=
  planeSum φ ((pts S a b t).filter (fun q => key l q=i)) (lines S l g i) (fun q => q.x 0) Flag.y
    (rem a t b) (sx a) (sy t) d b w

theorem partition (hb : 0 < b) (φ : ℝ → ℝ) (S : Finset F) (g : F → ℝ) (l a t w : ℝ) :
    (∑ q ∈ pts S a b t, ∑ p ∈ S, if keep l g p (key l q) then φ (offset p q/w) else 0) =
      ∑ i ∈ tiles S l a b t, onSlice φ S g l a t b w i := by
  have maps (q) (h : q ∈ pts S a b t) : key l q ∈ tiles S l a b t := mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to maps]; apply sum_congr rfl; intro i _
  rw [onSlice,planeSum,sum_comm (s := lines S l g i)]
  apply sum_congr rfl; intro q hq; rw [(mem_filter.mp hq).2,← sum_filter]
  apply sum_congr rfl; intro p _
  have eq : offset p q = q.y-sx a p*q.x 0-sy t p-b*d p*rem a t b q := by
    simp [offset,sx,sy,c,d,z,rem,pairing,Fin.sum_univ_two]; field_simp; ring
  rw [eq]

#print axioms partition
end
end ObjectiveTransport.Triple.CPZProof.Slice
