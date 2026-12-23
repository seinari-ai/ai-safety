import Pure.TransportTapeTail
import Pure.TransportPhysical

/-! Removal histories disintegrate into independent reverse-hazard coins.
This is a law on the marked experiment itself; a policy can use every
survivor count and every earlier removal at every address. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing
open scoped Classical
noncomputable section
variable {D : Type} {M H r : ℕ}

def aux (ref : D → Word (M*H+1)) (feedback : ℕ → D) (x : Full D M H) : Physical.Aux D (M*H) :=
  ⟨ref,feedback,fun j a => cnt (stock x (H-j) a)⟩

def removals (x : Full D M H) (r : ℕ) : Address D M H → Bool := fun i => expires (x i) r

def tickLaw (x : Full D M H) (r : ℕ) (i : Address D M H) := bit (if alive (x i) r then 1/(r:ℝ) else 0)

def past (r : ℕ) (x y : Full D M H) := ∀ k ≥ r, ∀ i, alive (x i) k = alive (y i) k

theorem past.stock {x y : Full D M H} (h : past r x y) {k : ℕ} (hk : r ≤ k) :
    Reserve.stock x k = Reserve.stock y k := by
  funext a i; simp only [Reserve.stock,join,current,h _ hk]

theorem past.aux {x y : Full D M H} (h : past r x y) (ref : D → Word (M*H+1)) (fb : ℕ → D)
    {j : ℕ} (hj : r ≤ H-j) : (Reserve.aux ref fb x).reserve j = (Reserve.aux ref fb y).reserve j := by
  simp only [Reserve.aux,h.stock hj]

theorem past.admissible {x y : Full D M H} (h : past r x y) : Reserve.admissible x ↔ Reserve.admissible y := by
  have a (b : Bool) : bits x b = bits y b := by
    funext d i
    have t (z : Bool × Fin H) : alive z (max r H) = z.1 := by
      simp [alive,show z.2.val < max r H by omega]
    simpa only [t,bits] using h (max r H) (le_max_left ..) (b,d,i)
  simp only [Reserve.admissible,a]

theorem tick_mem (x : Full D M H) (hr : 0 < r) (i : Address D M H) :
    tickLaw x r i ∈ stdSimplex ℝ Bool := by
  apply valid; split
  · exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast hr)⟩
  · norm_num

private theorem one_tick (q : ℝ) (hr : 0 < r) (le : r ≤ H) (f : Bool × Fin H → Bool → ℝ)
    (blind : ∀ s t : Fin H, s.val < r → t.val < r → f (true,s) = f (true,t)) :
    avg (marked H q) (fun a => f a (expires a r)) =
    avg (marked H q) (fun a => avg (bit (if alive a r then 1/(r:ℝ) else 0)) (f a)) := by
  let g := fun a => f a true - f a false
  have h := conditional_tick q hr le g (fun s t hs ht => by unfold g; rw [blind s t hs ht])
  have u (a) : f a (expires a r) = f a false + g a * hit true (expires a r) := by
    cases expires a r <;> simp [g,hit]
  have v (a) : avg (bit (if alive a r then 1/(r:ℝ) else 0)) (f a) = f a false + g a * hit true (alive a r) / r := by
    cases alive a r <;> simp [avg,bit,g,hit]; ring
  simp_rw [u,v]; simp only [avg,mul_add,sum_add_distrib,← mul_div_assoc,← sum_div] at h ⊢; rw [h]

private def clip (r : ℕ) (a : Bool × Fin H) : Bool × Fin H := if alive a r then (true,⟨0,by have := a.2.isLt; omega⟩) else a

private theorem clip_past (x : Full D M H) : past r x (fun i => clip r (x i)) := by
  intro k hk i; dsimp only [clip]; split
  · rename_i h; simp only [alive,Bool.and_eq_true,decide_eq_true_eq] at h
    simp [alive,h.1,show (x i).2.val < k by omega,show 0 < k by omega]
  · rfl

variable [Fintype D] [DecidableEq D]

theorem disclose (y : D → ℝ) (hr : 0 < r) (le : r ≤ H)
    (f : Full D M H → (Address D M H → Bool) → ℝ) (blind : ∀ x z, past r x z → f x = f z) :
    avg (joint (markedLaw M H y)) (fun x => f x (removals x r)) =
    avg (joint (markedLaw M H y)) (fun x => avg (joint (tickLaw x r)) (f x)) := by
  let I := Address D M H
  let B := (Bool × Fin H) × Bool
  let P := markedLaw M H y
  let F := fun z : I → B => f (fun i => (z i).1) (fun i => (z i).2)
  let a := fun (z : I → B) i (v : Bool × Fin H) (b : Bool) => if z i = (clip r v,b) then (1:ℝ) else 0
  have rep (x : Full D M H) (d : I → Bool) : f x d = ∑ z, F z * ∏ i, a z i (x i) (d i) := by
    let w := fun i => (clip r (x i),d i)
    rw [sum_eq_single w]
    · simp only [a,w,if_true,prod_const_one,mul_one]; exact congrFun (blind _ _ (clip_past x)) _
    · intro z _ ne; obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
      rw [prod_eq_zero (mem_univ i) (show a z i (x i) (d i) = 0 from if_neg hi),mul_zero]
    · simp
  have rep2 (x : Full D M H) : avg (joint (tickLaw x r)) (f x) = ∑ z, F z * avg (joint (tickLaw x r)) (fun d => ∏ i, a z i (x i) (d i)) := by
    rw [funext (rep x),avg_sum]; simp_rw [avg_scale]
  simp_rw [rep2,rep,avg_sum,avg_scale]
  apply sum_congr rfl; intro z _; congr 1
  have e (x : Full D M H) : avg (joint (tickLaw x r)) (fun d => ∏ i, a z i (x i) (d i)) =
      ∏ i, avg (bit (if alive (x i) r then 1/(r:ℝ) else 0)) (a z i (x i)) := independent _ (fun i => a z i (x i))
  simp_rw [e]
  refine (independent P (fun i v => a z i v (expires v r))).trans (Eq.trans ?_ (independent P (fun i v => avg (bit (if alive v r then 1/(r:ℝ) else 0)) (a z i v))).symm)
  apply prod_congr rfl; intro i _; apply one_tick _ hr le; intro s t hs ht
  simp [a,clip,alive,hs,ht]

variable {x : Full D M H}

omit [DecidableEq D] in
theorem stock_sum (ok : admissible x) (k : ℕ) (f : D → ℝ) :
    (∑ a, (cnt (stock x k a):ℝ) * f a) = ∑ i, hit true (alive (x i) k) * f i.2.1 := by
  simp only [count_nat,count,hits,Fintype.sum_prod_type,Fintype.sum_bool,← sum_add_distrib,sum_mul]
  apply sum_congr rfl; intro a _; apply sum_congr rfl; intro i _
  have h := still_clean x ok k a i
  change hit true (current x k true a i || current x k false a i)*f a = hit true (current x k true a i)*f a + hit true (current x k false a i)*f a
  generalize current x k true a i = w, current x k false a i = t at h ⊢
  cases w <;> cases t <;> simp_all [hit]

omit [DecidableEq D] in
theorem stock_change (ok : admissible x) (r : ℕ) (f : D → ℝ) :
    (∑ a, (cnt (stock x (r-1) a):ℝ) * f a) + (∑ i, hit true (removals x r i) * f i.2.1) =
    ∑ a, (cnt (stock x r a):ℝ) * f a := by
  rw [stock_sum ok,stock_sum ok,← sum_add_distrib]
  apply sum_congr rfl; intro i _; rw [← add_mul]; congr 1
  simp only [hit,alive,removals,expires,Bool.and_eq_true,decide_eq_true_eq]
  split_ifs <;> first | norm_num1; done | omega | simp_all; omega

omit [DecidableEq D] in
theorem stock_zero (ok : admissible x) (h : ∀ i, removals x r i = false) :
    (fun a => cnt (stock x (r-1) a)) = (fun a => cnt (stock x r a)) := by
  funext a; apply Nat.cast_injective (R:=ℝ)
  simpa [h,hit] using stock_change ok r (fun d => if d = a then 1 else 0)

theorem stock_single (ok : admissible x) {i : Address D M H} (h : ∀ j, removals x r j = decide (j = i)) (a : D) :
    cnt (stock x (r-1) a) + (if i.2.1 = a then 1 else 0) = cnt (stock x r a) := by
  apply Nat.cast_injective (R:=ℝ)
  have e := stock_change ok r (fun d => if d = a then 1 else 0)
  have c : ∀ j, hit true (removals x r j) = if j = i then 1 else 0 := by simp [hit,h]
  simp only [c,ite_mul,one_mul,zero_mul,sum_ite_eq',mem_univ,if_true] at e
  simpa using e

#print axioms disclose
#print axioms stock_zero
#print axioms stock_single
end
end TransportGame.Pool.Reserve
