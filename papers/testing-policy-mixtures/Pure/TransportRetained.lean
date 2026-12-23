import Pure.TransportThin

/-! A fair color per slot realizes the supplied gradient. Exponential
bounds transfer to the uncolored path by first maximizing the retained
statistic over the original selector's finite image. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold
open scoped Classical
noncomputable section
variable {D U A B : Type} [Fintype D] [DecidableEq D] [Fintype U] [Fintype A] [Fintype B] {n : ℕ} {p : ℝ}

theorem joint_map (w : D → U → ℝ) (q : D → A → ℝ) (f : D → U → A)
    (h : ∀ i g, avg (w i) (fun x => g (f i x)) = avg (q i) g) (g : (D → A) → ℝ) :
    avg (joint w) (fun x => g (fun i => f i (x i))) = avg (joint q) g := by
  let r := fun (y : D → A) i (x : A) => if y i = x then (1:ℝ) else 0
  have e (y z : D → A) : (∏ i, r y i (z i)) = if z = y then 1 else 0 := by
    by_cases l : z = y
    · simp [r,l]
    · obtain ⟨i,a⟩ := Function.ne_iff.mp l
      rw [if_neg l]; exact prod_eq_zero (mem_univ i) (by simp [r,Ne.symm a])
  have a (y : D → A) : avg (joint w) (fun x => ∏ i, r y i (f i (x i))) = avg (joint q) (fun z => ∏ i, r y i (z i)) := by
    rw [independent w (fun i x => r y i (f i x)),independent]; exact prod_congr rfl fun i _ => h i _
  have b := sum_congr (s₁:=univ) rfl fun y _ => congrArg (fun v : ℝ => g y * v) (a y)
  simp only [← avg_scale,← avg_sum] at b
  simpa only [e,mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,if_true] using b

theorem pair_joint (w : D → U → ℝ) (q : D → A → ℝ) (f : (D → U × A) → ℝ) :
    avg (joint w) (fun x => avg (joint q) (fun c => f (fun i => (x i,c i)))) = avg (joint (fun i => pair (w i) (q i))) f := by
  rw [← pair_avg (joint w) (joint q) (fun x => f (fun i => (x.1 i,x.2 i)))]
  symm; refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow D (fun _ => U) (fun _ => A)) _ _ fun u => ?_
  simp only [joint,pair,prod_mul_distrib]; rfl

theorem mask_law (n : ℕ) (p : ℝ) (f : Word n → ℝ) :
    avg (iid (bit (2*p)) n) (fun x => avg (Reserve.fair n) (fun c => f (Reserve.mask x c))) = avg (iid (bit p) n) f := by
  let w := fun _ : Fin n => bit (2*p)
  let q := fun _ : Fin n => bit (1/2)
  let m := fun (_ : Fin n) (x : Bool × Bool) => x.1 && x.2
  refine (pair_joint w q (fun x => f (fun i => m i (x i)))).trans ?_
  refine joint_map (fun i => pair (w i) (q i)) (fun _ => bit p) m (fun i g => ?_) f
  rw [pair_avg]; simp [w,q,avg,bit,m]; ring

def raw (p : ℝ) (n V : ℕ) := pair (Slots.mass (Slots.tie n V p)) (iid (bit (2*p)) n)

def retain (x : Bin n) (c : Word n) : Bin n := (x.1,Reserve.mask x.2 c)

theorem retain_law (V : D → ℕ) (f : (D → Bin n) → ℝ) :
    avg (joint (fun i => raw p n (V i))) (fun x => avg (joint (fun _ : D => Reserve.fair n))
      (fun c => f (fun i => retain (x i) (c i)))) = avg (joint (fun i => setup p n (V i))) f := by
  let w := fun i => raw p n (V i)
  let q := fun _ : D => Reserve.fair n
  refine (pair_joint w q (fun a => f (fun i => retain (a i).1 (a i).2))).trans ?_
  refine joint_map (fun i => pair (w i) (q i)) (fun i => setup p n (V i)) (fun _ a => retain a.1 a.2) (fun i g => ?_) f
  unfold w q raw setup law; rw [pair_avg,pair_avg,pair_avg]
  exact congrArg (avg _) (funext fun b => mask_law n p (fun x => g (b,x)))

def score (p : ℝ) (V : ℕ) (x : Bin n) (N : ℕ) :=
  p*((∑ j ∈ range N, grad (cnt x.1) (prior x.2 j)) - ∑ j ∈ range V, grad (cnt x.1) (prior x.2 j))

theorem retain_mean (hp : 0 ≤ p) (x : Bin n) (N V : ℕ) (hn : N ≤ n) (hv : V ≤ n) :
    avg (Reserve.fair n) (fun c => realized p V (retain x c) N) = score p V x N := by
  have a (j : ℕ) : avg (Reserve.fair n) (fun c => jump (retain x c).2 (cnt (retain x c).1) j) = grad (cnt x.1) (prior x.2 j) :=
    thin_prior x.2 j (fun i => if cnt x.1 ≤ i then 1 else -1)
  have b (r : ℕ) : avg (Reserve.fair n) (fun c => ∑ j ∈ range r, jump (retain x c).2 (cnt (retain x c).1) j) =
      ∑ j ∈ range r, grad (cnt x.1) (prior x.2 j) := by
    simp_rw [← a]; simp only [avg,mul_sum]; rw [sum_comm]
  simp_rw [fun c => realized_sum hp (retain x c) V N hv hn]; rw [avg_scale,score,← b N,← b V]; simp only [avg,mul_sub,sum_sub_distrib]

#print axioms retain_law
#print axioms retain_mean
end
end TransportGame.Pool.Crossing
