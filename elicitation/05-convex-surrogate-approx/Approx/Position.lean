import Approx.Box

/-! # Rewriting ranking differences in position coordinates -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Position
open Chain Targets

variable {X : Type*} [DecidableEq X] [Fintype X] {u d : ℕ → ℝ}

def seat (a : Order X) (i : X) := a.val.idxOf i + 1

theorem valid_at (a : Order X) : a.val.Nodup :=
  (valid.mp a.property).nodup_iff.mpr (nodup_toList _)

theorem length (a : Order X) : a.val.length = Fintype.card X := by
  rw [(valid.mp a.property).length_eq,length_toList,card_univ]

theorem limits (a : Order X) (i : X) : 1 ≤ seat a i ∧ seat a i ≤ Fintype.card X := by
  have hi : i ∈ a.val := (valid.mp a.property).mem_iff.mpr (by simp)
  exact ⟨Nat.le_add_left _ _,(List.idxOf_lt_length_iff.mpr hi).trans_eq (length a)⟩

theorem filled (a : Order X) {j : ℕ} (hj : 1 ≤ j) (hn : j ≤ Fintype.card X) :
    ∃ i, seat a i = j := by
  have h : j-1 < a.val.length := by rw [length]; omega
  refine ⟨a.val[j-1],?_⟩
  rw [seat,(valid_at a).idxOf_getElem _ h]; omega

def renamed (a : Order X) (e : X ≃ X) : Order X := by
  refine ⟨a.val.map e,valid.mpr ((List.perm_ext_iff_of_nodup
    ((valid_at a).map e.injective) (nodup_toList _)).mpr fun i => ?_)⟩
  simp only [List.mem_map,(valid.mp a.property).mem_iff,mem_toList,mem_univ,true_and,iff_true]
  exact e.surjective i

omit [Fintype X] in
theorem index (l : List X) (e : X ≃ X) (i : X) : (l.map e).idxOf (e i) = l.idxOf i := by
  induction l with
  | nil => simp
  | cons j l ih =>
    by_cases h : j = i
    · simp [h]
    rw [List.map_cons,List.idxOf_cons_ne _ (e.injective.ne h),List.idxOf_cons_ne _ h,ih]

theorem switched (a : Order X) (i j r : X) :
    seat (renamed a (Equiv.swap i j)) r = seat a (Equiv.swap i j r) := by
  unfold seat
  rw [← index a.val (Equiv.swap i j) (Equiv.swap i j r),Equiv.swap_apply_self]
  rfl

omit [Fintype X] in
theorem run_sum (y s : Finset X) (l : List X) (hl : l.Nodup) (hs : ∀ i ∈ l, i ∉ s) :
    run (DCG u d y) s l = ∑ i ∈ l.toFinset,
      if i ∈ y then d (#s+l.idxOf i+1) * u #y else 0 := by
  induction l generalizing s with
  | nil => simp [run]
  | cons j l ih =>
    obtain ⟨hj,hl⟩ := List.nodup_cons.mp hl
    have h : j ∉ s := hs j (by simp)
    have ht (i) (hi : i ∈ l) : i ∉ insert j s := fun he => (mem_insert.mp he).elim
      (fun e => hj (e ▸ hi)) (hs i (List.mem_cons_of_mem _ hi))
    rw [run,ih _ hl ht,List.toFinset_cons,sum_insert (by simpa),List.idxOf_cons_self,add_zero,DCG]
    congr 1
    apply sum_congr rfl
    intro i hi
    have he : j ≠ i := fun e => hj (e ▸ List.mem_toFinset.mp hi)
    rw [List.idxOf_cons_ne _ he,card_insert_of_notMem h,show #s+1+l.idxOf i = #s+(l.idxOf i).succ by omega]

def score (d : ℕ → ℝ) (v : Vector X) (a : Order X) := ∑ i, d (seat a i) * v i

def mean (u : ℕ → ℝ) (p : Vector (Finset X)) (i : X) := contain u p {i}

theorem atom (a : Order X) (y : Finset X) : run (DCG u d y) ∅ a.val =
    score d (mean u (Pi.single y 1)) a := by
  have hu : a.val.toFinset = univ := by ext i; simp [(valid.mp a.property).mem_iff]
  rw [run_sum _ _ _ (valid_at a) (by simp),hu]
  simp [score,mean,contain_atom,seat,mul_ite]

theorem expectation (p : Vector (Finset X)) (a : Order X) :
    ∑ y, p y * run (DCG u d y) ∅ a.val = score d (mean u p) a := by
  simp only [atom,score,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp_rw [mul_left_comm (p _) (d _),← mul_sum]
  have h := sum_basis p ((LinearMap.proj {i}).comp (contain u))
  exact congrArg (d (seat a i) * ·) h

theorem gap (p : Vector (Finset X)) (a b : Order X) :
    binary {1} u (drop d) a p - binary {1} u (drop d) b p =
      score d (mean u p) a - score d (mean u p) b := by
  rw [dcg_gap]; simp only [mul_sub,sum_sub_distrib,expectation]

theorem swap (v : Vector X) (a : Order X) (i j : X) :
    score d v (renamed a (Equiv.swap i j)) - score d v a =
      (d (seat a j) - d (seat a i)) * (v i - v j) := by
  by_cases h : i = j
  · simp only [score,switched]; simp only [h,Equiv.swap_self,Equiv.refl_apply,sub_self,zero_mul]
  let f (r : X) := d (seat a (Equiv.swap i j r)) * v r - d (seat a r) * v r
  simp only [score,switched,← sum_sub_distrib]
  have he : j ∈ univ.erase i := mem_erase.mpr ⟨Ne.symm h,mem_univ _⟩
  rw [← sum_erase_add _ f (mem_univ i),← sum_erase_add _ f he,
    sum_eq_zero (s := (univ.erase i).erase j) (f := f) (fun r hr => by
      simp only [f,Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hr).2).1
        (mem_erase.mp hr).1,sub_self])]
  simp only [f,Equiv.swap_apply_left,Equiv.swap_apply_right]; ring

end ConvexReports.Approx.Position
