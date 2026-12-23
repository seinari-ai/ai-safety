import Pure.ControlledParity

/-! Positive evaluation on an arbitrary final column, shared by both filters. -/
namespace Controlled.Machine
open Sharp Finset
noncomputable section
variable {S : Type} [Fintype S] (P : Machine Bool Bool S)

private def flow : Word → Module.End ℝ (S → ℝ)
  | [] => 1
  | x::w => P.act x * flow w

def eval (w : Word) := (row P.initial).comp (flow P w)

theorem eval_append (w : Word) (x) (v : S → ℝ) :
    P.eval (w++[x]) v = P.eval w (P.act x v) := by
  have e : flow P (w++[x]) = flow P w * P.act x := by
    induction w with
    | nil => simp [flow]
    | cons y w ih => rw [List.cons_append,flow,flow,ih,mul_assoc]
  simp only [eval,LinearMap.comp_apply,e,Module.End.mul_apply]

theorem eval_unit (w : Word) : P.eval w 1 = P.law w := by
  have e : flow P w 1 = column P.act 1 w := by
    induction w with
    | nil => rfl
    | cons x w ih => rw [flow,Module.End.mul_apply,ih,column]
  simp only [eval,LinearMap.comp_apply,e,law]

theorem eval_nn (w : Word) (v : S → ℝ) (hv : ∀ i, 0 ≤ v i) : 0 ≤ P.eval w v := by
  induction w using List.reverseRecOn generalizing v with
  | nil =>
    change 0 ≤ ∑ i, P.initial i * v i
    exact sum_nonneg fun s _ => mul_nonneg (P.initial_nn s) (hv s)
  | append_singleton w x ih =>
    rw [eval_append]
    apply ih; intro i
    change 0 ≤ ∑ j, P.edge x.1 x.2 i j * v j
    exact sum_nonneg fun j _ => mul_nonneg (P.edge_nn _ _ i j) (hv j)

theorem eval_bound (w : Word) (v : S → ℝ) {c : ℝ} (h : ∀ i, |v i| ≤ c) :
    |P.eval w v| ≤ c * P.law w := by
  have u := P.eval_nn w (c • (1 : S → ℝ) - v) fun i => sub_nonneg.mpr
    (by simpa using (abs_le.mp (h i)).2)
  have l := P.eval_nn w (c • (1 : S → ℝ) + v) fun i => by
    simpa [add_comm] using (neg_le_iff_add_nonneg.mp (abs_le.mp (h i)).1)
  simp only [map_sub,map_add,map_smul,smul_eq_mul,eval_unit] at u l
  rw [abs_le]; constructor <;> linarith

end
end Controlled.Machine
