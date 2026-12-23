import Pure.TransportTape

/-! Exact one-hit identity and a uniform probability of retention. -/
namespace TransportGame.Pool.Tape
open Finset Real
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

def single (a : I × Bool) (j : I) := if j = a.1 then some a.2 else none

omit [Fintype I] in
theorem injective : Function.Injective (single (I := I)) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  have a := congrFun h i
  by_cases e : i = j <;> simp [single,e] at a ⊢; exact a

def keep (u : I → Option Bool) : Option (I × Bool) :=
  if h : ∃ a, u = single a then some h.choose else none

theorem keep_iff (u : I → Option Bool) (a : I × Bool) : keep u = some a ↔ u = single a := by
  unfold keep; split
  · rename_i h; simp only [Option.some.injEq]; exact ⟨fun e => e ▸ h.choose_spec,
      fun e => injective (h.choose_spec.symm.trans e)⟩
  · rename_i h; exact iff_of_false (by simp) (fun e => h ⟨_,e⟩)

def denom (w : I → Bool → ℝ) := ∏ i, (1+(w i true+w i false))

def chance (w : I → Bool → ℝ) := total w / denom w

def law (w : I → Bool → ℝ) := joint (fun i => flag (w i))

variable {w : I → Bool → ℝ} (hw : ∀ i b, 0 ≤ w i b) (ht : 0 < total w)

omit [DecidableEq I] in
include hw in
theorem denom_pos : 0 < denom w := prod_pos fun i _ => by linarith [hw i true,hw i false]

omit [DecidableEq I] in
include hw in
theorem chance_lower (mass : total w ∈ Set.Icc (1/4:ℝ) 2) : 1/32 ≤ chance w := by
  have exp2 : exp 2 ≤ 8 := by
    have r := Real.add_one_le_exp (-1/32)
    have a : (31/32:ℝ)^64 ≤ exp (-2) := by
      rw [show (-2:ℝ) = (64:ℕ)*(-1/32:ℝ) by norm_num,exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith) _
    have c : 1/8 ≤ exp (-2) := (by norm_num : (1/8:ℝ) ≤ (31/32:ℝ)^64).trans a
    rw [exp_neg,one_div] at c; exact (inv_le_inv₀ (by norm_num) (exp_pos _)).mp c
  have u : denom w ≤ exp (total w) := by
    unfold total; rw [exp_sum]
    exact prod_le_prod (fun i _ => by linarith [hw i true,hw i false]) fun i _ =>
      by rw [add_comm]; exact add_one_le_exp _
  rw [chance,le_div_iff₀ (denom_pos hw)]; linarith [mass.1,u.trans ((exp_le_exp.mpr mass.2).trans exp2)]

include ht in
theorem one_hit (a : I × Bool) : law w (single a) = chance w * norm w a := by
  have e (i : I) : flag (w i) (single a i) =
      (if i = a.1 then w i a.2 else 1)/(1+(w i true+w i false)) := by
    unfold single; split <;> simp [flag]
  simp only [law,joint,e,prod_div_distrib,Fintype.prod_ite_eq',chance,norm,denom]
  rw [div_mul_div_comm,mul_comm (total w),mul_div_mul_right _ _ ht.ne']

include hw ht in
theorem one_slot (f : Option (I × Bool) → ℝ) :
    avg (law w) (fun u => f (keep u)) = (1-chance w)*f none + chance w * avg (norm w) (fun a => f (some a)) := by
  have expand (u : I → Option Bool) : f (keep u) = f none +
      ∑ a, if u = single a then f (some a) - f none else 0 := by
    simp_rw [← keep_iff]; cases keep u with
    | none => simp
    | some a => simp
  have z : law w ∈ stdSimplex ℝ (I → Option Bool) := joint_mem fun i => flag_mem (hw i)
  unfold avg; simp only [expand,mul_add,sum_add_distrib,← sum_mul,z.2,one_mul,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,if_true,one_hit ht,mul_sub,sum_sub_distrib,← sum_mul,
    mul_assoc,← mul_sum,(norm_mem hw ht).2]; ring

include hw ht in
theorem chance_mem : chance w ∈ Set.Icc (0:ℝ) 1 := by
  refine ⟨div_nonneg ht.le (denom_pos hw).le,?_⟩
  let f := fun a : Option (I × Bool) => if a.isSome then (0:ℝ) else 1
  have h : 0 ≤ avg (law w) (fun u => f (keep u)) := sum_nonneg fun i _ =>
    mul_nonneg ((joint_mem (fun j => flag_mem (hw j))).1 _) (by by_cases e : (keep i).isSome <;> simp [f,e])
  rw [one_slot hw ht] at h; simpa [f,avg] using h

#print axioms one_slot
#print axioms chance_lower
end
end TransportGame.Pool.Tape
