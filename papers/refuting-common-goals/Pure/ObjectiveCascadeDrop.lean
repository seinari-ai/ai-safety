import Pure.ObjectiveProfileBound

/-! Recover the ordinary drop from a higher-order difference. Invert from
unit scale towards b, keeping the gain b/w at the witnessing scale w. -/
namespace ObjectiveTransport.Triple.CPZProof
open Finset Real HL
noncomputable section

private theorem witness (r : ℕ) : ∃ D : ℝ, 0 < D ∧ ∀ (J : ℝ → ℝ) (b K : ℝ),
    0 < b → b ≤ 1 → 0 ≤ K → (∀ w, 1/2^(r+2) ≤ w → w ≤ 1 → |J w| ≤ K) →
    |J b-J (b/2)| ≤ D*b*K ∨ ∃ w, b ≤ w ∧ w ≤ 1 ∧
      |J b-J (b/2)| ≤ D*(1+|log b|)*(b/w)*|delta J (r+1) w| := by
  obtain ⟨C,hC,inv⟩ := invert_weighted r
  refine ⟨2*C,by positivity,?_⟩
  intro J b K hb lb hk start
  by_cases h : |J b-J (b/2)| ≤ 2*C*b*K
  · exact .inl h
  right
  let G := |J b-J (b/2)|
  let E := G/(2*C*(1+|log b|))
  by_contra! fail
  have err (w : ℝ) (bw : b ≤ w) (lw : w ≤ 1) : |delta J (r+1) w| ≤ (w/b)*E := by
    have hw := hb.trans_le bw
    unfold E G; rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    have v := mul_le_mul_of_nonneg_left (fail w bw lw).le (show 0 ≤ w/b by positivity)
    refine le_trans (le_of_eq ?_) v; field_simp
  have res := inv J b 1 K E hb lb hk (div_nonneg (abs_nonneg _) (by positivity)) err start
  simp only [delta,pow_zero,one_mul,div_one] at res
  have eq : C*(1+|log b|)*E = G/2 := by unfold E; field_simp
  change G ≤ _ at res; change ¬G ≤ _ at h; linarith

private theorem initial_bound {m : ℕ} (B S : Finset (Flag m)) (f g : Flag m → ℝ)
    (hf : ∀ p ∈ B, |f p| ≤ 1) (hg : ∀ q ∈ S, |g q| ≤ 1) {M : ℝ} (cap : B.card * (S.card:ℝ) ≤ M)
    (r : ℕ) (w : ℝ) (hw : 1/2^(r+2) ≤ w) : |weighted bump B S f g w / w| ≤ 2^(r+2)*M := by
  have p : 0 < w := lt_of_lt_of_le (by positivity) hw
  have h : |weighted bump B S f g w| ≤ M := by
    refine le_trans ?_ cap
    calc
      _ ≤ ∑ _q ∈ S, ∑ _p ∈ B, (1:ℝ) := by
        apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro q hq; rw [abs_mul]
        apply (mul_le_of_le_one_left (abs_nonneg _) (hg q hq)).trans
        apply (abs_sum_le_sum_abs ..).trans; apply sum_le_sum; intro x hx
        rw [abs_mul,abs_of_nonneg bump.nonneg]
        exact mul_le_one₀ (hf x hx) bump.nonneg bump.le_one
      _ = _ := by simp [mul_comm]
  rw [abs_div,abs_of_pos p,div_le_iff₀ p]
  have u := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).mp hw) ((abs_nonneg _).trans h)
  linarith

theorem weighted_drop (m : ℕ) [NeZero m] : ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧
    ∀ (B S : Finset (Flag m)) (f g : Flag m → ℝ) (M d b a : ℝ) (P L : ℝ → ℝ),
    (∀ p ∈ B, p.unit) → (∀ q ∈ S, q.unit) → (∀ p ∈ B, |f p| ≤ 1) → (∀ q ∈ S, |g q| ≤ 1) →
    B.card * (S.card:ℝ) ≤ M →
    0 < d → d ≤ b → b ≤ a → a ≤ 1 →
    (∀ w, d ≤ w → w ≤ 1 → ∀ p : Flag m, (count S w (4*w) 4 p : ℝ) ≤ P w) →
    (∀ w, d ≤ w → w ≤ 1 → ∀ p : Flag m, (count B 4 (4*w) w p : ℝ) ≤ L w) →
    let J := fun t => weighted bump B S f g t / t
    |J b - J (b/2)| ≤ C*a*M ∨ ∃ w, d ≤ w ∧ w ≤ 1 ∧ b ≤ w ∧
      |J b - J (b/2)|^2*w^(m+2) ≤ C*(1+|log d|)^k*(b/w)^2*M*P w*L w := by
  obtain ⟨D,pos,choose⟩ := witness m
  obtain ⟨A,hA,bound⟩ := weighted_estimate m (m+1) (Or.inl (by omega))
  let C := max (D*2^(m+2)) (D^2*A)
  refine ⟨C,3,by unfold C; positivity,?_⟩
  intro B S f g M d b a P L ub us hf hg cap hd db ba la hp hl J
  have hM : 0 ≤ M := le_trans (by positivity) cap
  have hb := hd.trans_le db; have lb := ba.trans la
  rcases choose J b (2^(m+2)*M) hb lb (by positivity) (fun w hw _ => initial_bound B S f g hf hg cap m w hw) with h|⟨w,bw,lw,h⟩
  · left; apply h.trans; rw [show D*b*(2^(m+2)*M) = D*2^(m+2)*b*M by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left ..) ba hb.le (by unfold C; positivity)) hM
  have dw := db.trans bw; have hw := hd.trans_le dw
  refine .inr ⟨w,dw,lw,bw,?_⟩
  have P0 : 0 ≤ P w := (Nat.cast_nonneg _).trans (hp w dw lw ⟨0,0,0⟩)
  have L0 : 0 ≤ L w := (Nat.cast_nonneg _).trans (hl w dw lw ⟨0,0,0⟩)
  have less (x : ℝ) (l : d ≤ x) (u : x ≤ 1) : 1+|log x| ≤ 1+|log d| := by
    rw [abs_of_nonpos (log_nonpos (hd.le.trans l) u),abs_of_nonpos (log_nonpos hd.le (l.trans u))]
    linarith [log_le_log hd l]
  have t := bound B S f g w (P w) (L w) ub us hf hg hw lw (hp w dw lw) (hl w dw lw)
  have z : (cascade (weighted bump B S f g) (m+1) w)^2 * w^m ≤ A*(1+|log d|)*M*P w*L w := by
    rw [mul_assoc _ (B.card:ℝ) (S.card:ℝ)] at t; apply t.trans; have := less w dw lw; gcongr
  have r : |J b - J (b/2)| ≤ D*(1+|log d|)*(b/w)*|cascade (weighted bump B S f g) (m+1) w / w| := by
    unfold J at h; rw [delta_norm] at h; apply h.trans; have := less b db lb; gcongr
  have s := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) r 2) (pow_nonneg hw.le (m+2))
  apply s.trans
  rw [mul_pow _ |_/w|,sq_abs,div_pow,pow_add]
  calc
    _ = (D*(1+|log d|)*(b/w))^2 * ((cascade (weighted bump B S f g) (m+1) w)^2 * w^m) := by field_simp
    _ ≤ _ := (mul_le_mul_of_nonneg_left z (sq_nonneg _)).trans (by
      have u : D^2*A ≤ C := le_max_right ..
      convert mul_le_mul_of_nonneg_right u (show 0 ≤ (1+|log d|)^3*(b/w)^2*M*P w*L w by positivity) using 1 <;> ring)

theorem cascade_drop (m : ℕ) [NeZero m] : ∃ C : ℝ, ∃ k : ℕ, 0 < C ∧
    ∀ (S : Finset (Flag m)) (M d b a : ℝ) (P L : ℝ → ℝ), (∀ p ∈ S, p.unit) → S.card ≤ M →
    0 < d → d ≤ b → b ≤ a → a ≤ 1 →
    (∀ w, d ≤ w → w ≤ 1 → ∀ p : Flag m, (count S w (4*w) 4 p : ℝ) ≤ P w) →
    (∀ w, d ≤ w → w ≤ 1 → ∀ p : Flag m, (count S 4 (4*w) w p : ℝ) ≤ L w) →
    let J := fun t => incidenceSum bump S t / t
    |J b - J (b/2)| ≤ C*a*M^2 ∨ ∃ w, d ≤ w ∧ w ≤ 1 ∧ b ≤ w ∧
      |J b - J (b/2)|^2*w^(m+2) ≤ C*(1+|log d|)^k*(b/w)^2*M^2*P w*L w := by
  obtain ⟨C,k,hC,h⟩ := weighted_drop m
  refine ⟨C,k,hC,fun S M d b a P L unit cap hd db ba la hp hl => ?_⟩
  have size := pow_le_pow_left₀ (Nat.cast_nonneg _) cap 2
  rw [sq (S.card:ℝ)] at size
  simpa only [weighted_one] using h S S (fun _ => 1) (fun _ => 1) (M^2) d b a P L unit unit
    (by simp) (by simp) size hd db ba la hp hl

#print axioms weighted_drop
#print axioms cascade_drop
end
end ObjectiveTransport.Triple.CPZProof
