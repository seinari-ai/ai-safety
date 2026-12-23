import Pure.TransportSigns
import Pure.TransportNet

/-! Weighted threshold chaining. A selector can depend arbitrarily on all
signs. The chain terminates exactly on the finite weighted support. -/
namespace TransportGame.Pool.Threshold
open Finset Real
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] {V : D → G → ℝ}
  {A : Finset (Finset D)} {w : D → ℝ} {K : ℝ}

def mask (w : D → ℝ) (S : Finset D) (d : D) := if d ∈ S then w d else 0

def weight (w : D → ℝ) (d : D) := w d ^ 2

theorem dsq (w : D → ℝ) (s t : Finset D) :
    dist (weight w) s t = ∑ i, (mask w s i - mask w t i)^2 := by
  unfold dist avg; refine sum_congr rfl fun i _ => ?_
  by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> simp [a,b,weight,mask]

private theorem cost (hk : 0 < K) (j : ℕ) (s t : Finset (Finset D))
    (size : ((s.card:ℝ)*t.card) ≤ exp (80*K*(j+1)))
    (u v : (D → Bool) → Finset D) (hu : ∀ σ, u σ ∈ s) (hv : ∀ σ, v σ ∈ t)
    (b : ∀ σ, dist (weight w) (u σ) (v σ) ≤ 4 * mesh j) :
    avg (signs D) (fun σ => signed σ (mask w (u σ))) - avg (signs D) (fun σ => signed σ (mask w (v σ))) ≤
    82*√K*((j:ℝ)+1)/2^j := by
  let l := √K * 2^j
  let E := (s ×ˢ t).filter (fun e => dist (weight w) e.1 e.2 ≤ 4*mesh j)
  let x (e : Finset D × Finset D) := fun d => mask w e.1 d - mask w e.2 d
  have sE : (E.card:ℝ) ≤ exp (80*K*(j+1)) := by
    have z := card_filter_le (s ×ˢ t) (fun e => dist (weight w) e.1 e.2 ≤ 4*mesh j)
    rw [card_product] at z; exact (show (E.card:ℝ) ≤ (s.card:ℝ)*t.card by exact_mod_cast z).trans size
  have p : 0 < l := by unfold l; positivity
  have h := choose_edge p x (fun σ => (u σ,v σ)) (fun σ => mem_filter.mpr ⟨mem_product.mpr ⟨hu σ,hv σ⟩,b σ⟩) sE
    (V:=4*mesh j) (fun i hi => by rw [← dsq]; exact (mem_filter.mp hi).2)
  have eq : avg (signs D) (fun σ => signed σ (x (u σ,v σ))) =
      avg (signs D) (fun σ => signed σ (mask w (u σ))) - avg (signs D) (fun σ => signed σ (mask w (v σ))) := by
    simp only [avg,signed,x,mul_sub,sum_sub_distrib]
  rw [eq] at h
  apply le_of_mul_le_mul_left _ p; apply h.trans; unfold l mesh
  field_simp; rw [sq_sqrt hk.le]; nlinarith [mul_nonneg hk.le (Nat.cast_nonneg (α:=ℝ) j)]

private theorem terminal (w : D → ℝ) : ∃ j, ∀ s t : Finset D,
    dist (weight w) s t ≤ mesh j → mask w s = mask w t := by
  let S := univ.filter (fun i => 0 < w i ^ 2)
  by_cases n : S.Nonempty
  · obtain ⟨a,u,r⟩ := S.exists_min_image (fun i => w i^2) n
    obtain ⟨j,b⟩ := mesh_small (mem_filter.mp u).2
    refine ⟨j,fun s t h => ?_⟩; funext i; by_contra ne
    have c : (mask w s i - mask w t i)^2 = w i^2 := by
      unfold mask at *; split_ifs at * <;> simp_all only [not_true_eq_false,sub_zero,zero_sub,neg_sq]
    have v : i ∈ S := mem_filter.mpr ⟨mem_univ _,c ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr ne)⟩
    rw [dsq] at h
    exact b.not_ge ((r _ v).trans (c.ge.trans ((single_le_sum (f:=fun i => (mask w s i-mask w t i)^2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans h)))
  · have z (i : D) : w i = 0 := by
      by_contra k; exact n ⟨i,mem_filter.mpr ⟨mem_univ _,sq_pos_of_ne_zero k⟩⟩
    exact ⟨0,fun _ _ _ => by ext; simp [mask,z]⟩

theorem chain (hw : weight w ∈ stdSimplex ℝ D) (h : ∀ S ∈ A, Realized V S)
    (f : (D → Bool) → Finset D) (hf : ∀ σ, f σ ∈ A) :
    avg (signs D) (fun σ => signed σ (mask w (f σ))) ≤ 410 * √(Fintype.card G+1:ℝ) := by
  let K := (Fintype.card G+1:ℝ)
  have kp : 0 < K := by unfold K; positivity
  choose B sub size cover using net hw h
  choose U mem close using fun j σ => cover j (f σ) (hf σ)
  let Y j := avg (signs D) (fun σ => signed σ (mask w (U j σ)))
  have step (j : ℕ) : Y (j+1) - Y j ≤ 82 * √K * (j+1)/2^j := by
    apply cost kp j (B (j+1)) (B j) _ _ _ (mem _) (mem _)
    · intro σ
      have a := close (j+1) σ; have b := close j σ
      rw [dsq] at a b ⊢
      refine le_trans (b:=∑ i, (2*(mask w (f σ) i - mask w (U (j+1) σ) i)^2 +
        2*(mask w (f σ) i - mask w (U j σ) i)^2)) (sum_le_sum fun i _ => ?_) ?_
      · nlinarith only [sq_nonneg (2*mask w (f σ) i-mask w (U (j+1) σ) i-mask w (U j σ) i)]
      · rw [sum_add_distrib,← mul_sum,← mul_sum]
        have m : mesh (j+1) ≤ mesh j := by unfold mesh; rw [pow_succ (2:ℝ) j]; exact one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_nonneg ((2:ℝ)^j)])
        linarith only [a,b,m]
    · refine (mul_le_mul (size _) (size _) (by positivity) (exp_pos _).le).trans ?_
      rw [← exp_add,exp_le_exp,Nat.cast_add,Nat.cast_one]; change 20*K*_ + 20*K*_ ≤ _
      linarith only [kp,mul_nonneg kp.le (Nat.cast_nonneg (α:=ℝ) j)]
  have base : Y 0 ≤ 82*√K := by
    have z := cost (w:=w) kp 0 (B 0) {∅} (by
      simp; apply (size 0).trans; rw [exp_le_exp]; unfold K; push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (Fintype.card G)])
      (U 0) (fun _ => ∅) (mem _) (fun _ => mem_singleton_self _) (fun σ => by
        rw [dsq]; refine le_trans (b:=∑ i, weight w i) (sum_le_sum fun i _ => ?_) ?_
        · simp [mask,weight]; split <;> simp [sq_nonneg]
        · rw [hw.2]; norm_num [mesh])
    simpa [Y,mask,avg,signed] using z
  have all (j : ℕ) : Y j + 164 * √K * (j+2)/2^j ≤ 410*√K := by
    induction j with
    | zero => push_cast; norm_num; linarith
    | succ j ih =>
      rw [Nat.cast_succ,pow_succ]
      have e : 164 * √K * (j+2)/2^j - 164 * √K * ((j:ℝ)+1+2)/(2^j*2) = 82 * √K * (j+1)/2^j := by ring
      linarith only [ih,e,step j]
  obtain ⟨j,endpt⟩ := terminal w
  have eq (σ : D → Bool) : mask w (f σ) = mask w (U j σ) := endpt _ _ (close j σ)
  simp_rw [eq]; exact le_trans (le_add_of_nonneg_right (by positivity)) (all j)

#print axioms chain
end
end TransportGame.Pool.Threshold
