import Pure.TransportThreshold

/-! A collision-free finite sample bounds any packing in weighted
squared disagreement. Sampling with replacement allows arbitrary atoms. -/
namespace TransportGame.Pool.Threshold
open Finset Real
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] {p : D → ℝ} {δ : ℝ}

def dist (p : D → ℝ) (S T : Finset D) := avg p (fun a => if a ∈ S ↔ a ∈ T then 0 else 1)

def traceOn {n : ℕ} (x : Fin n → D) (S : Finset D) := univ.filter (fun i => x i ∈ S)

private theorem separate (hp : p ∈ stdSimplex ℝ D) (A : Finset (Finset D))
    (sep : ∀ S ∈ A, ∀ T ∈ A, S ≠ T → δ ≤ dist p S T) (n : ℕ)
    (e : (A.card:ℝ)^2 * exp (-(n*δ)) < 1) :
    ∃ x : Fin n → D, Set.InjOn (traceOn x) A := by
  let f (S T : Finset D) (x : Fin n → D) : ℝ := if S ≠ T ∧ traceOn x S = traceOn x T then 1 else 0
  let w := iid p n
  have rate (S : Finset D) (u : S ∈ A) (T : Finset D) (v : T ∈ A) : avg w (f S T) ≤ exp (-(n*δ)) := by
    by_cases h : S = T
    · simp [f,h,avg]; exact (exp_pos _).le
    let g (a : D) : ℝ := if a ∈ S ↔ a ∈ T then 1 else 0
    have cf : avg p g + dist p S T = 1 := by
      unfold dist avg; rw [← sum_add_distrib]; refine Eq.trans ?_ hp.2
      exact sum_congr rfl fun d _ => by by_cases hd : d ∈ S ↔ d ∈ T <;> simp [g,hd]
    have low : 0 ≤ avg p g := sum_nonneg fun a _ => mul_nonneg (hp.1 a) (by unfold g; split <;> norm_num)
    have b : avg p g ≤ exp (-δ) := by linarith only [cf,sep S u T v h,add_one_le_exp (-δ)]
    have eq : f S T = fun x => ∏ i, g (x i) := by
      funext x; unfold f; by_cases y : traceOn x S = traceOn x T
      · rw [if_pos ⟨h,y⟩]; symm; refine prod_eq_one fun i _ => ?_
        have l : i ∈ traceOn x S ↔ i ∈ traceOn x T := by rw [y]
        simp [traceOn] at l; exact if_pos l
      · rw [if_neg (fun z => y z.2)]; symm
        have z : ∃ i, ¬ (x i ∈ S ↔ x i ∈ T) := by
          by_contra! r; apply y; ext i; simp [traceOn,r i]
        obtain ⟨i,m⟩ := z
        exact prod_eq_zero (mem_univ i) (if_neg m)
    rw [eq,show w = joint (fun _ : Fin n => p) from rfl,independent (fun _ : Fin n => p) (fun _ => g),prod_const,card_univ,Fintype.card_fin,← mul_neg,exp_nat_mul]
    exact pow_le_pow_left₀ low b n
  let F (x : Fin n → D) := ∑ S ∈ A, ∑ T ∈ A, f S T x
  have b : avg w F < 1 := by
    have eq : avg w F = ∑ S ∈ A, ∑ T ∈ A, avg w (f S T) := by
      simp only [avg,F,mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_comm
    rw [eq]; refine lt_of_le_of_lt (sum_le_sum (fun S u => sum_le_sum (fun T v => rate S u T v))) ?_
    simp only [sum_const,nsmul_eq_mul]; linarith only [e]
  have hw : w ∈ stdSimplex ℝ _ := joint_mem fun _ => hp
  obtain ⟨x,hx⟩ : ∃ x, F x < 1 := by
    by_contra! l; exact b.not_ge ((avg_const hw 1).symm.le.trans (avg_le hw l))
  refine ⟨x,fun S u T v z => ?_⟩; by_contra h
  have nn (S T : Finset D) : 0 ≤ f S T x := by unfold f; split <;> norm_num
  have r : f S T x ≤ F x := (single_le_sum (f:=fun j => f S j x) (fun j _ => nn _ _) v).trans
    (single_le_sum (f:=fun i => ∑ j ∈ A, f i j x) (fun i _ => sum_nonneg fun j _ => nn _ _) u)
  rw [show f S T x = 1 from if_pos ⟨h,z⟩] at r; exact hx.not_ge r

/-- Tilt at δ/8 cancels the sample count, including the ceiling. -/
theorem packing (hp : p ∈ stdSimplex ℝ D) {V : D → G → ℝ} {A : Finset (Finset D)}
    (h : ∀ S ∈ A, Realized V S) (hd : 0 < δ) (up : δ ≤ 1)
    (sep : ∀ S ∈ A, ∀ T ∈ A, S ≠ T → δ ≤ dist p S T) :
    (A.card:ℝ) ≤ exp (2 + 2*Fintype.card G*log (8/δ)) := by
  by_cases z : A.card = 0
  · rw [z,Nat.cast_zero]; exact (exp_pos _).le
  let M := (A.card:ℝ)
  have mp : 0 < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero z)
  have ml : 0 ≤ log M := log_nonneg (by unfold M; exact_mod_cast (show 1 ≤ A.card by omega))
  let n := ⌈(2*log M+1)/δ⌉₊
  have bot : 2*log M+1 ≤ n*δ := (div_le_iff₀ hd).mp (Nat.le_ceil _)
  have top : (n:ℝ)*δ ≤ 2*log M+1+δ := by
    have u : (n:ℝ) < (2*log M+1)/δ + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith only [(lt_div_iff₀ hd).mp (show (n:ℝ)-1 < (2*log M+1)/δ by linarith)]
  have e : M^2 * exp (-(n*δ)) < 1 := by
    rw [← exp_log mp,sq,← exp_add,← exp_add,exp_lt_one_iff]; linarith
  obtain ⟨x,hx⟩ := separate hp A sep n e
  have trace : ∀ S ∈ A.image (traceOn x), Realized (fun i => V (x i)) S := by
    intro U hu; obtain ⟨S,s,rfl⟩ := mem_image.mp hu; obtain ⟨m,t⟩ := h S s
    exact ⟨m,fun i => by simp [traceOn,t]⟩
  have v := tilted (show 0 < δ/8 by positivity) (by linarith) (dimension _ trace)
  rw [card_image_of_injOn hx,Fintype.card_fin] at v
  have l := log_le_log (by positivity) v
  rw [log_mul mp.ne' (by positivity),log_pow,log_exp,show δ/8 = (8/δ)⁻¹ by rw [inv_div],log_inv,inv_div] at l
  apply (log_le_iff_le_exp mp).mp
  have r : 0 ≤ log (8/δ) := log_nonneg ((one_le_div hd).mpr (by linarith))
  change log M ≤ _
  linarith only [l,top,up,mul_nonneg (Nat.cast_nonneg (α:=ℝ) (Fintype.card G)) r]

#print axioms packing
end
end TransportGame.Pool.Threshold
