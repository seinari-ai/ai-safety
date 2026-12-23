import Pure.UniversalPrior.HiddenIntrinsic

/-! First entry into a closed splitting class. The series solves the finite
Dirichlet problem: a positive residual maximum would propagate along every
positive edge to a closed class, where the boundary forces zero. -/
namespace UniversalPrior.Hidden
open Finset Filter
open scoped Classical Topology
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)
noncomputable section

def firstAt : ℕ → S → ℝ
  | 0, s => if Closed c s ∧ Split c s then 1 else 0
  | n+1, s => if Closed c s ∧ Split c s then 0 else
      ∑ b, ∑ t, c.step s b t * firstAt n t

def firstEntry (n : ℕ) := ∑ s, c.initial s * firstAt c n s

def hitBefore (n : ℕ) := ∑ j ∈ range n, firstEntry c j

theorem firstAt_nonneg (n : ℕ) (s : S) : 0 ≤ firstAt c n s := by
  induction n generalizing s with
  | zero => rw [firstAt]; split <;> norm_num
  | succ n ih =>
    rw [firstAt]; split
    · exact le_rfl
    exact sum_nonneg fun b _ => sum_nonneg fun t _ => mul_nonneg (step_nonneg c s b t) (ih t)

theorem firstEntry_nonneg (n : ℕ) : 0 ≤ firstEntry c n :=
  sum_nonneg fun s _ => mul_nonneg (init_nonneg c s) (firstAt_nonneg c n s)

theorem hitBefore_mono : Monotone (hitBefore c) :=
  monotone_nat_of_le_succ fun n => by
    rw [hitBefore,hitBefore,sum_range_succ]; exact le_add_of_nonneg_right (firstEntry_nonneg _ _)

theorem max_reach (g : S → ℝ) (hbd : ∀ s, Closed c s → g s = 0)
    (harm : ∀ s, ¬ Closed c s → 0 < g s → g s = ∑ b, ∑ t, c.step s b t * g t)
    (s : S) : g s ≤ 0 := by
  obtain ⟨u,_,hu⟩ := exists_max_image univ g ⟨s,mem_univ _⟩
  by_contra! h
  have pos := h.trans_le (hu s (mem_univ _))
  have move {v w : S} {d : Bool} (he : g v = g u) (hp : 0 < c.step v d w) : g w = g u := by
    have hn : ¬ Closed c v := fun hv => pos.ne' (he.symm.trans (hbd _ hv))
    by_contra ne
    have strict : (∑ b, ∑ t, c.step v b t * g t) < ∑ b, ∑ t, c.step v b t * g u := by
      have le (b t) := mul_le_mul_of_nonneg_left (hu t (mem_univ _)) (step_nonneg c v b t)
      exact sum_lt_sum (fun b _ => sum_le_sum fun t _ => le b t)
        ⟨d,mem_univ _,sum_lt_sum (fun t _ => le d t)
          ⟨w,mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hu w (mem_univ _)) ne) hp⟩⟩
    simp only [← sum_mul,c.sum,one_mul,← harm v hn (he.symm ▸ pos),he] at strict
    exact lt_irrefl _ strict
  obtain ⟨w,⟨x,hx⟩,hw⟩ := terminal c u
  have spread (x : Word) (v : S) (he : g v = g u) (hx : 0 < kernel c v x w) : g w = g u := by
    induction x generalizing v with
    | nil =>
      by_cases e : v = w
      · exact e ▸ he
      simp [kernel,e] at hx
    | cons b x ih =>
      rw [kernel] at hx
      obtain ⟨t,_,ht⟩ := (sum_pos_iff_of_nonneg (f := fun t => c.step v b t * kernel c t x w)
        (fun _ _ => mul_nonneg (step_nonneg _ _ _ _) (kernel_nonneg _ _ _ _))).mp hx
      exact ih t (move he (pos_of_mul_pos_left ht (kernel_nonneg _ _ _ _)))
        (pos_of_mul_pos_right ht (step_nonneg _ _ _ _))
  exact pos.ne' ((spread x u rfl hx).symm.trans (hbd _ hw))

/-- First-entry mass is the unique nonnegative harmonic extension of the
indicator of splitting on the terminal classes. -/
theorem firstAt_hasSum (f : S → ℝ) (nn : ∀ s, 0 ≤ f s)
    (bd : ∀ s, Closed c s → f s = if Split c s then 1 else 0)
    (harm : ∀ s, f s = ∑ b, ∑ t, c.step s b t * f t)
    (s : S) : HasSum (fun n => firstAt c n s) (f s) := by
  have bound (s : S) (n : ℕ) : ∑ j ∈ range n, firstAt c j s ≤ f s := by
    induction n generalizing s with
    | zero => simpa using nn s
    | succ n ih =>
      rw [sum_range_succ']
      by_cases target : Closed c s ∧ Split c s
      · simp [firstAt,target,bd s target.1]
      simp only [firstAt,target,if_false,add_zero]
      rw [sum_comm,harm s]
      refine sum_le_sum fun b _ => ?_
      rw [sum_comm]
      exact sum_le_sum fun t _ => by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left (ih t) (step_nonneg _ _ _ _)
  let H (s : S) := ∑' j, firstAt c j s
  have ht (v) : HasSum (fun j => firstAt c j v) (H v) :=
    (summable_of_sum_range_le (fun j => firstAt_nonneg c j v) (bound v)).hasSum
  have le (v) : H v ≤ f v := Real.tsum_le_of_sum_range_le (fun j => firstAt_nonneg c j v) (bound v)
  have hbd (v) (hc : Closed c v) : f v - H v = 0 := by
    apply sub_eq_zero.mpr; apply le_antisymm _ (le v)
    have h := (ht v).summable.sum_le_tsum (range 1) (fun i _ => firstAt_nonneg c i v)
    simpa [bd v hc,firstAt,hc,H] using h
  have hh (v) (hc : ¬ Closed c v) : H v = ∑ b, ∑ t, c.step v b t * H t := by
    refine (ht v).unique ?_
    rw [← hasSum_nat_add_iff' 1]
    simp only [sum_range_one,firstAt,hc,false_and,if_false,sub_zero]
    exact hasSum_sum fun b _ => hasSum_sum fun t _ => (ht t).mul_left _
  have ge := max_reach c (fun v => f v - H v) hbd (fun v hv _ => by
    rw [harm v,hh v hv]; simp only [mul_sub,sum_sub_distrib]) s
  rw [← le_antisymm (le s) (sub_nonpos.mp ge)]
  exact ht s

theorem firstEntry_hasSum (f : S → ℝ) (nn : ∀ s, 0 ≤ f s)
    (bd : ∀ s, Closed c s → f s = if Split c s then 1 else 0)
    (harm : ∀ s, f s = ∑ b, ∑ t, c.step s b t * f t) :
    HasSum (firstEntry c) (∑ s, c.initial s * f s) :=
  hasSum_sum fun s _ => (firstAt_hasSum c f nn bd harm s).mul_left _

#print axioms firstEntry_hasSum
end
end UniversalPrior.Hidden
