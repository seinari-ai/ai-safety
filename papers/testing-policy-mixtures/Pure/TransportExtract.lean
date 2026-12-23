import Pure.TransportRetention

/-! A bounded test on unequal iid samples becomes a test on n slots of
each independent optional-label channel. The same test works for every law. -/
namespace TransportGame.Pool.Tape
open Finset Real
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I] {n r T h : ℕ}

abbrev Sequence (n : ℕ) (I : Type) := Fin n → I → Option Bool

def extract (n r T h : ℕ) (f : (Fin T → I × Bool) → (Fin h → I × Bool) → ℝ) (u : Tape n r I) :=
  take n T (fun a => take r h (f a)
    (fun j i => (u i).2 j)) (fun j i => (u i).1 j)

theorem extract_mem {f : (Fin T → I × Bool) → (Fin h → I × Bool) → ℝ} (hf : ∀ a b, f a b ∈ Set.Icc (0:ℝ) 1) (u : Tape n r I) :
    extract n r T h f u ∈ Set.Icc (0:ℝ) 1 := take_mem _ _ _ (fun _ => take_mem _ _ _ (fun _ => hf _ _) _) _

def unroll (n r : ℕ) (I : Type) : Tape n r I ≃ Sequence n I × Sequence r I where
  toFun u := (fun j i => (u i).1 j, fun j i => (u i).2 j)
  invFun z := fun i => (fun j => z.1 j i,fun j => z.2 j i)
  left_inv _ := rfl
  right_inv _ := rfl

theorem unroll_law (w v : I → Bool → ℝ) (n r : ℕ) (f : Sequence n I × Sequence r I → ℝ) :
    avg (tape w v n r) (fun u => f (unroll n r I u)) =
    avg (pair (iid (law w) n) (iid (law v) r)) f := by
  refine Fintype.sum_equiv (unroll n r I) _ _ fun u => ?_
  simp only [tape,joint,pair,iid,law,prod_mul_distrib]
  rw [prod_comm (s := univ (α := I)) (t := univ (α := Fin n)),
      prod_comm (s := univ (α := I)) (t := univ (α := Fin r))]; rfl

variable {w v : I → Bool → ℝ} (hw : ∀ i b, 0 ≤ w i b) (hv : ∀ i b, 0 ≤ v i b)
  (tw : total w ∈ Set.Icc (1/4:ℝ) 2) (tv : total v ∈ Set.Icc (1/4:ℝ) 2)

include hw hv in
theorem extract_law (pw : 0 < total w) (pv : 0 < total v) (n r : ℕ) (f : (Fin T → I × Bool) → (Fin h → I × Bool) → ℝ) :
    avg (tape w v n r) (extract n r T h f) = success w n T * success v r h * avg (iid (norm w) T) (fun a => avg (iid (norm v) h) (f a)) := by
  let g := fun z : Sequence n I × Sequence r I =>
    take n T (fun a => take r h (f a) z.2) z.1
  change avg (tape w v n r) (fun u => g (unroll n r I u)) = _
  have comm {R S : Type} [Fintype R] [Fintype S] (p : R → ℝ) (q : S → ℝ) (F : R → S → ℝ) :
      avg p (fun x => avg q (F x)) = avg q (fun y => avg p (fun x => F x y)) := by
    simp only [avg,mul_sum]; rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  rw [unroll_law,pair_avg,comm _ _ (fun a b => g (a,b))]
  have eq (b : Sequence r I) : avg (iid (law w) n) (fun a => g (a,b)) =
      success w n T * avg (iid (norm w) T) (fun x => take r h (f x) b) :=
    take_law hw pw n T (fun x => take r h (f x) b)
  simp only [eq,avg_scale]
  rw [comm (iid (law v) r) (iid (norm w) T) (fun b x => take r h (f x) b)]
  simp only [take_law hv pv,avg_scale,mul_assoc]

include hw hv tw tv in
theorem success_bound (size : 512*T ≤ n) (sz : 512*h ≤ r) : success w n T * success v r h ∈ Set.Icc (31/32:ℝ) 1 := by
  have a := chance_mem hw (by linarith [tw.1]); have b := chance_mem hv (by linarith [tv.1])
  have l := enough a (chance_lower hw tw) size
  have rr := enough b (chance_lower hv tv) sz
  refine ⟨?_,(mul_le_mul (retain_mem a n T).2 (retain_mem b r h).2 (retain_mem b r h).1 zero_le_one).trans_eq (one_mul _)⟩
  exact (by norm_num : (31/32:ℝ) ≤ (63/64)*(63/64)).trans (mul_le_mul l rr (by norm_num) (retain_mem a n T).1)

include hw hv tw tv in
theorem extract_gap (size : 512*T ≤ n) (sz : 512*h ≤ r) {f : (Fin T → I × Bool) → (Fin h → I × Bool) → ℝ} (hf : ∀ a b, f a b ∈ Set.Icc (0:ℝ) 1) :
    avg (iid (norm w) T) (fun a => avg (iid (norm v) h) (f a)) - avg (tape w v n r) (extract n r T h f) ∈ Set.Icc (0:ℝ) (1/32) := by
  have pw : 0 < total w := by linarith [tw.1]
  have pv : 0 < total v := by linarith [tv.1]
  have z := joint_mem (fun _ : Fin T => norm_mem hw pw)
  have y := joint_mem (fun _ : Fin h => norm_mem hv pv)
  have lo := (avg_const z 0).symm.le.trans (avg_le z fun a => (avg_const y 0).symm.le.trans (avg_le y (fun b => (hf a b).1)))
  have hi := (avg_le z (fun a => (avg_le y (fun b => (hf a b).2)).trans_eq (avg_const y 1))).trans_eq (avg_const z 1)
  have q := success_bound hw hv tw tv size sz
  rw [extract_law hw hv pw pv]
  unfold iid; constructor <;> nlinarith only [lo,hi,q.1,q.2,mul_le_mul_of_nonneg_right q.2 lo,mul_le_mul_of_nonneg_right q.1 lo]

#print axioms extract_gap
end
end TransportGame.Pool.Tape
