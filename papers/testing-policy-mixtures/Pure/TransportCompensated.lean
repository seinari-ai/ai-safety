import Pure.TransportCrossingPrefix
import Pure.TransportSymbolClock
import Pure.TransportIX

/-! Predictable variance charge for a finite adaptive energy path. -/
namespace TransportGame.Pool.Compensated
open Real Finset
open scoped Classical
noncomputable section
variable {Ω D : Type} [Fintype Ω] [Fintype D]

def energy (g : D → ℕ → ℝ) (v : D → ℕ) := ∑ a, ∑ j ∈ range (v a), g a j

theorem insert_energy [DecidableEq D] (g : D → ℕ → ℝ) (v : D → ℕ) (a : D) :
    energy g (Function.update v a (v a+1)) = energy g v + g a (v a) := by
  unfold energy; rw [← add_sum_erase _ _ (mem_univ a),← add_sum_erase _ (fun i => ∑ j ∈ range (v i), g i j) (mem_univ a)]
  rw [Function.update_self,sum_range_succ,add_right_comm]
  congr 1; congr 1; apply sum_congr rfl; intro i hi; rw [Function.update_of_ne (mem_erase.mp hi).1]

theorem mgf {w : Ω → ℝ} (hw : w ∈ stdSimplex ℝ Ω) (X : Ω → ℝ) {t : ℝ}
    (ht : ∀ o, |t * X o| ≤ 1) :
    avg w (fun o => exp (t * X o - (t * avg w X + t^2 * avg w (fun i => X i ^ 2)))) ≤ 1 := by
  let c := t * avg w X + t^2 * avg w (fun i => X i ^ 2)
  have b : avg w (fun o => exp (t*X o)) ≤ exp c := by
    apply le_trans _ (add_one_le_exp c)
    have l (o : Ω) : exp (t*X o) ≤ t*X o + t^2*X o^2 + 1 := by
      nlinarith only [(abs_le.mp (abs_exp_sub_one_sub_id_le (ht o))).2]
    refine (avg_le hw l).trans_eq ?_
    simp only [avg,mul_add,sum_add_distrib,mul_one,hw.2,c,mul_sum]
    congr 2 <;> apply sum_congr rfl <;> intros <;> ring
  simp only [exp_sub,avg,div_eq_mul_inv,← mul_assoc,← sum_mul]
  rw [← div_eq_mul_inv]
  exact (div_le_one (exp_pos c)).mpr b

variable (w : List Ω → Ω → ℝ) (V : List Ω → ℝ) (gain : List Ω → Ω → ℝ)

def jump (h : List Ω) (o : Ω) := V (o::h) - V h - gain h o

def drift (h : List Ω) (_ : Ω) := avg (w h) (jump V gain h)

def budget (h : List Ω) (_ : Ω) := avg (w h) (fun i => jump V gain h i ^ 2)

theorem tail (hw : ∀ h, w h ∈ stdSimplex ℝ Ω) (n : ℕ) (t z : ℝ)
    (ht : ∀ h o, |t * jump V gain h o| ≤ 1) :
    tree w (fun h => if z + t^2 * total (budget w V gain) h ≤
      t * (V h - V [] - total gain h - total (drift w V gain) h) then 1 else 0) n [] ≤ exp (-z) := by
  let X := fun h o => t * jump V gain h o - (t * drift w V gain h o + t^2 * budget w V gain h o)
  have step (h) : ∑ o, w h o * exp (1 * X h o) ≤ exp (1*0) := by
    simp only [one_mul,exp_zero]; exact mgf (hw h) _ (ht h)
  have tel (h) : total X h = t * (V h - V [] - total gain h - total (drift w V gain) h) - t^2 * total (budget w V gain) h := by
    induction h with
    | nil => simp [total]
    | cons o h ih => rw [total,ih,total,total,total]; unfold X jump; ring
  refine (tree_exp (fun h o => (hw h).1 o) step (c := z) ?_ n []).trans_eq (by simp [total])
  intro h; rw [tel]; split
  · rename_i e; apply one_le_exp_iff.mpr; linarith
  · exact (exp_pos _).le

omit [Fintype Ω] in
theorem delete_energy [DecidableEq D] (g : D → ℕ → ℝ) (v : D → ℕ) (a : D) (ha : 0 < v a) :
    energy g (Function.update v a (v a-1)) = energy g v - g a (v a-1) := by
  have b := insert_energy g (Function.update v a (v a-1)) a
  rw [Function.update_self, Nat.sub_add_cancel ha, Function.update_idem, Function.update_eq_self] at b
  exact eq_sub_of_add_eq b.symm

variable [DecidableEq D]

def increment (g : D → ℕ → ℝ) (v : D → ℕ) (i : D × D) :=
  energy g (Function.update v i.1 (v i.1+1)) - energy g v - (g i.1 (v i.1) - g i.2 (v i.2))

theorem feedback (g : D → ℕ → ℝ) (v : D → ℕ) {Q : D → ℝ} (hq : Q ∈ stdSimplex ℝ D)
    (y : D → ℝ) : avg (pair Q y) (increment g v) = ∑ a, y a * g a (v a) := by
  have e (i : D × D) : increment g v i = g i.2 (v i.2) := by rw [increment,insert_energy]; ring
  simp only [avg,e,pair,Fintype.sum_prod_type,mul_assoc,← mul_sum,← sum_mul,hq.2,one_mul]

#print axioms tail

/-- Linearized tick: the mass of each possible singleton event. -/
def tick (M r : ℝ) (Q y : D → ℝ) (u : D → ℕ) (f : (D × D) ⊕ D → ℝ) :=
  avg (pair Q y) (fun i => f (.inl i)) / M + ∑ a, (u a:ℝ) / r * f (.inr a)

def residual (g : D → ℕ → ℝ) (v : D → ℕ) : (D × D) ⊕ D → ℝ
  | .inl i => increment g v i
  | .inr a => -g a (v a-1)

theorem charge (g : D → ℕ → ℝ) (v u : D → ℕ) {Q : D → ℝ} (hq : Q ∈ stdSimplex ℝ D)
    (y : D → ℝ) (M r : ℝ) (hr : 0 < r) :
    tick M r Q y u (residual g v) = (∑ a, (r/M*y a*g a (v a) - u a*g a (v a-1))) / r := by
  unfold tick; simp only [residual,feedback g v hq y,div_eq_mul_inv,sum_mul,← sum_add_distrib]
  apply sum_congr rfl; intros; field_simp; ring

theorem unit (g : D → ℕ → ℝ) (hg : ∀ a k, |g a k| ≤ 1) (v : D → ℕ) (o : (D × D) ⊕ D) :
    |residual g v o| ≤ 1 := by
  cases o with
  | inl i => rw [residual,increment,insert_energy,show ∀ x y z : ℝ, x+y-x-(y-z)=z by intros; ring]; exact hg _ _
  | inr a => rw [residual,abs_neg]; exact hg _ _

theorem variance (g : D → ℕ → ℝ) (hg : ∀ a k, |g a k| ≤ 1) (v u : D → ℕ)
    {Q y : D → ℝ} (hq : Q ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D)
    {M r : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) :
    tick M r Q y u (fun o => residual g v o ^ 2) ≤ 1/M + ∑ a, (u a:ℝ)/r := by
  have b (o) : residual g v o ^ 2 ≤ 1 := by nlinarith [sq_abs (residual g v o),unit g hg v o,abs_nonneg (residual g v o)]
  apply add_le_add
  · exact div_le_div_of_nonneg_right ((avg_le (pair_mem hq hy) (g := fun _ => 1) (fun i => b (.inl i))).trans_eq (avg_const (pair_mem hq hy) 1)) hm
  · exact sum_le_sum fun a _ => mul_le_of_le_one_right (by positivity) (b (.inr a))

variable {I : Type} [Fintype I] [DecidableEq I]

/-- Discard collisions after charging each independent slot; hazard costs add. -/
theorem product_mgf (p : I → Ω → ℝ) (hp : ∀ i, p i ∈ stdSimplex ℝ Ω)
    (X : I → Ω → ℝ) (t : ℝ) (ht : ∀ i o, |t * X i o| ≤ 1)
    (keep : (I → Ω) → ℝ) (hk : ∀ u, keep u ≤ 1) :
    avg (joint p) (fun u => keep u * exp (t * (∑ i, X i (u i)) -
      (t * (∑ i, avg (p i) (X i)) + t^2 * ∑ i, avg (p i) (fun o => X i o ^ 2)))) ≤ 1 := by
  let f := fun i o => exp (t*X i o - (t*avg (p i) (X i) + t^2*avg (p i) (fun j => X i j ^ 2)))
  refine le_trans (b := avg (joint p) (fun u => ∏ i, f i (u i))) (avg_le (joint_mem hp) ?_) ?_
  · intro u; unfold f; rw [← Real.exp_sum,sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
    exact mul_le_of_le_one_left (exp_pos _).le (hk u)
  · rw [independent]; exact prod_le_one (fun i _ => sum_nonneg fun o _ => mul_nonneg ((hp i).1 o) (exp_pos _).le)
      (fun i _ => mgf (hp i) _ (ht i))

open Crossing Threshold

theorem step_prior {n j : ℕ} (x : Word n) (hj : j < n) :
    prior x (j+1) = prior x j + if x ⟨j,hj⟩ then 1 else 0 := by
  induction j generalizing n with
  | zero => cases n with
    | zero => omega
    | succ n => cases n <;> simp [prior]; rfl
  | succ j ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [prior,prior,ih (Fin.tail x) (Nat.lt_of_succ_lt_succ hj),← add_assoc]; rfl

def primitive (g : ℕ → ℝ) (k : ℕ) := ∑ j ∈ range k, g j

theorem slot {n j : ℕ} (g : ℕ → ℝ) (x : Word n) (hj : j < n) :
    primitive g (prior x (j+1)) - primitive g (prior x j) =
      if x ⟨j,hj⟩ then g (prior x j) else 0 := by
  rw [step_prior x hj]; split <;> simp [primitive,sum_range_succ]

def noise {n : ℕ} (p : ℝ) (g : ℕ → ℝ) (x : Word n) (j : ℕ) :=
  primitive g (prior x j) - p * ∑ i ∈ range j, g (prior x i)

theorem endpoint {n : ℕ} (p : ℝ) (g : ℕ → ℝ) (x : Word n) (i j : ℕ) :
    primitive g (prior x j) - primitive g (prior x i) =
      p * ((∑ l ∈ range j, g (prior x l)) - ∑ l ∈ range i, g (prior x l)) +
      noise p g x j - noise p g x i := by unfold noise; ring

theorem noise_step {n j : ℕ} (p : ℝ) (g : ℕ → ℝ) (x : Word n) (hj : j < n) :
    noise p g x (j+1) - noise p g x j = ((if x ⟨j,hj⟩ then 1 else 0) - p) * g (prior x j) := by
  unfold noise; rw [sum_range_succ]; have e := slot g x hj; split <;> rename_i h <;> simp [h] at e <;> linarith

#print axioms product_mgf
#print axioms noise_step

section Adaptive
variable (p : List (I → Ω) → I → Ω → ℝ) (X : List (I → Ω) → I → Ω → ℝ)
    (keep : List (I → Ω) → (I → Ω) → ℝ)
    (F : List (I → Ω) → ℝ) (pay : List (I → Ω) → (I → Ω) → ℝ)

def meanSum (h : List (I → Ω)) (_ : I → Ω) := ∑ i, avg (p h i) (X h i)

def costSum (h : List (I → Ω)) (_ : I → Ω) := ∑ i, avg (p h i) (fun o => X h i o ^ 2)

theorem adaptive (hp : ∀ h i, p h i ∈ stdSimplex ℝ Ω) (hk : ∀ h u, keep h u ∈ Set.Icc (0:ℝ) 1)
    (step : ∀ h u, keep h u ≠ 0 → F (u::h) - F h - pay h u = ∑ i, X h i (u i))
    (n : ℕ) (t z : ℝ) (ht : ∀ h i o, |t * X h i o| ≤ 1) :
    tree (fun h u => joint (p h) u * keep h u) (fun h => if z + t^2 * total (costSum p X) h ≤
      t * (F h - F [] - total pay h - total (meanSum p X) h) then 1 else 0) n [] ≤ exp (-z) := by
  let Y := fun h u => t * (F (u::h) - F h - pay h u) - (t * meanSum p X h u + t^2 * costSum p X h u)
  have m (h) : ∑ u, joint (p h) u * keep h u * exp (1 * Y h u) ≤ exp (1*0) := by
    simp only [one_mul,exp_zero]
    refine le_trans ?_ (product_mgf (p h) (hp h) (X h) t (ht h) (keep h) (fun u => (hk h u).2))
    apply le_of_eq; apply sum_congr rfl; intro u _; by_cases a : keep h u = 0
    · simp [a]
    · rw [mul_assoc]; unfold Y; rw [step h u a]; rfl
  have tel (h) : total Y h = t * (F h - F [] - total pay h - total (meanSum p X) h) - t^2 * total (costSum p X) h := by
    induction h with
    | nil => simp [total]
    | cons u h ih => rw [total,ih,total,total,total]; unfold Y; ring
  refine (tree_exp (fun h u => mul_nonneg ((joint_mem (hp h)).1 u) (hk h u).1) m (c := z) ?_ n []).trans_eq (by simp [total])
  intro h; rw [tel]; split
  · rename_i e; apply one_le_exp_iff.mpr; linarith
  · exact (exp_pos _).le
end Adaptive

#print axioms adaptive

section Tape
variable (p : List (I → Bool) → I → ℝ) (g : List (I → Bool) → I → ℝ)

def draw (h : List (I → Bool)) (i : I) (b : Bool) := ((if b then 1 else 0) - p h i) * g h i

omit [Fintype I] [DecidableEq I] in
theorem draw_mean (h : List (I → Bool)) (i : I) :
    avg (bit (p h i)) (draw p g h i) = 0 := by simp [avg,bit,draw]; ring

omit [Fintype I] [DecidableEq I] in
theorem draw_cost (h : List (I → Bool)) (i : I) (hp : 0 ≤ p h i) (hg : |g h i| ≤ 1) :
    avg (bit (p h i)) (fun b => draw p g h i b ^ 2) ≤ p h i := by
  have b : g h i ^ 2 ≤ 1 := by nlinarith [sq_abs (g h i),abs_nonneg (g h i)]
  simp [avg,bit,draw]
  nlinarith only [mul_le_mul_of_nonneg_left b hp,sq_nonneg (p h i * g h i)]

theorem tape_mgf (hp : ∀ h i, p h i ∈ Set.Icc (0:ℝ) 1) (hg : ∀ h i, |g h i| ≤ 1)
    (F : List (I → Bool) → ℝ) (step : ∀ h u, F (u::h) - F h = ∑ i, draw p g h i (u i))
    {t : ℝ} (ht : |t| ≤ 1) (h : List (I → Bool)) :
    avg (joint (fun i => bit (p h i))) (fun u => exp (t * (F (u::h) - F h) - t^2 * ∑ i, p h i)) ≤ 1 := by
  let P := fun h i => bit (p h i)
  have k (i : I) (o : Bool) : |t * draw p g h i o| ≤ 1 := by
    unfold draw; rw [abs_mul,abs_mul]; apply mul_le_one₀ ht (by positivity)
    apply mul_le_one₀ _ (abs_nonneg _) (hg h i); rw [abs_le]; cases o <;> simp <;> constructor <;> linarith [(hp h i).1,(hp h i).2]
  refine le_trans ?_ (product_mgf (P h) (fun i => valid (hp h i)) _ t k (fun _ => 1) (fun _ => le_rfl))
  apply avg_le (joint_mem (fun i => valid (hp h i))); intro u
  simp only [step,P,draw_mean,sum_const_zero,mul_zero,zero_add,one_mul,Real.exp_le_exp]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => draw_cost p g h i (hp h i).1 (hg h i)) (sq_nonneg t)) _

theorem tape_tail (hp : ∀ h i, p h i ∈ Set.Icc (0:ℝ) 1) (hg : ∀ h i, |g h i| ≤ 1)
    (F : List (I → Bool) → ℝ) (step : ∀ h u, F (u::h) - F h = ∑ i, draw p g h i (u i))
    (n : ℕ) (t z : ℝ) (ht : |t| ≤ 1) :
    tree (fun h => joint (fun i => bit (p h i))) (fun h => if z + t^2 * total (fun s _ => ∑ i, p s i) h ≤
      t * (F h - F []) then 1 else 0) n [] ≤ exp (-z) := by
  let P := fun h i => bit (p h i)
  let Y := fun h u => t * (F (u::h) - F h) - t^2 * ∑ i, p h i
  have m (h) : ∑ u, joint (P h) u * exp (1 * Y h u) ≤ exp (1*0) := by
    simpa only [avg,P,Y,one_mul,exp_zero] using tape_mgf p g hp hg F step ht h
  have tel (h) : total Y h = t * (F h - F []) - t^2 * total (fun s _ => ∑ i, p s i) h := by
    induction h with
    | nil => simp [total]
    | cons u h ih => rw [total,ih,total]; unfold Y; ring
  refine (tree_exp (fun h u => (joint_mem (fun i => valid (hp h i))).1 u) m (c := z) ?_ n []).trans_eq (by simp [total])
  intro h; rw [tel]; split
  · rename_i e; apply one_le_exp_iff.mpr; linarith
  · exact (exp_pos _).le
end Tape
#print axioms tape_tail
