import Goodhart.AdaptiveCube

/-! Exact value of every precommitted comparison schedule, including randomized selection
of the schedule before seeing any answers. A product likelihood is preserved at each branch,
even when the query itself was chosen adaptively. -/

noncomputable section
namespace Goodhart.Cube
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I]

abbrev Weights (I : Type) := I → Bool → ℝ

def joint (v : Weights I) (θ : I → Bool) := ∏ i, v i (θ i)

def valid (v : Weights I) := ∀ i t, 0 ≤ v i t

def others (v : Weights I) (i : I) := ∏ j ∈ univ.erase i, (v j true + v j false)

lemma others_nonneg {v : Weights I} (hv : valid v) (i : I) : 0 ≤ others v i :=
  prod_nonneg fun j _ => add_nonneg (hv j _) (hv j _)

lemma uniform_joint : uniform (I → Bool) = joint (fun _ => half) := by
  funext θ
  have h (t) : half t = (2:ℝ)⁻¹ := by cases t <;> simp [half]
  simp [uniform,joint,h]

private lemma replace (f g : I → ℝ) (i : I) (h : ∀ j, j ≠ i → g j = f j) :
    (∏ j, g j) = g i * ∏ j ∈ univ.erase i, f j := by
  rw [← mul_prod_erase _ g (mem_univ i)]
  congr 1
  exact prod_congr rfl (fun j hj => h j (mem_erase.mp hj).1)

lemma joint_dot (v : Weights I) (i : I) (x : Bool → ℝ) :
    dot (joint v) (fun θ => x (θ i)) = others v i * dot (v i) x := by
  let f := fun j t => v j t * (if j = i then x t else 1)
  have e (θ : I → Bool) : ∏ j, f j (θ j) = joint v θ * x (θ i) := by
    simp only [f,joint,prod_mul_distrib,Fintype.prod_ite_eq']
  rw [dot, ← show (∑ θ, ∏ j, f j (θ j)) = _ from Fintype.sum_congr _ _ e,
    ← Fintype.prod_sum f, replace (fun j => v j true + v j false) _ i
      (fun j hj => by simp [f,hj]),mul_comm]
  simp [f, others, dot]

variable (μ : I → ℝ) (F : I → Menu Bool) (σ : I → Rate)

def cost (v : Weights I) (k : I → ℕ) :=
  ∑ i, μ i * (others v i * V (F i) certain (σ i) (k i) (v i true) (v i false))

theorem terminal (hμ : μ ∈ simplex I) {v : Weights I} (hv : valid v) :
    (Survey.tasks μ F).value (joint v) = cost μ F σ v (fun _ => 0) := by
  have h (g : I → Bool → ℝ) : dot (joint v) (fun θ => ∑ i, μ i * g i (θ i)) =
      ∑ i, μ i * (others v i * dot (v i) (g i)) := by
    simp only [← joint_dot]
    simp only [dot, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [cost, V_zero, vec_eta]
  apply le_antisymm
  · apply Menu.value_le
    rintro _ ⟨g,hg,rfl⟩
    rw [h]
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((F i).le_value _ (hg i)) (others_nonneg hv i)) (hμ.1 i)
  · let g := fun i => (F i).best (v i)
    exact (h g).symm.trans_le ((Survey.tasks μ F).le_value _ ⟨g, fun i => (F i).best_mem _,rfl⟩)

def next (v : Weights I) (i : I) (y : Bool) : Weights I :=
  update v i fun t => v i t * (if y = t then 1-(σ i).val else (σ i).val)

omit [Fintype I] in
lemma valid_next {v : Weights I} (hv : valid v) (i : I) (y : Bool) : valid (next σ v i y) := by
  intro j t
  by_cases hj : j = i
  · subst j; rw [next,update_self]
    exact mul_nonneg (hv _ _) (by split; exact sub_nonneg.mpr (σ i).property.2; exact (σ i).property.1)
  · rw [next,update_of_ne hj]; exact hv _ _

lemma update_joint (v : Weights I) (i : I) (y : Bool) :
    (ask σ i).update (joint v) y = joint (next σ v i y) := by
  funext θ
  rw [Channel.update, joint, joint, replace (fun j => v j (θ j)) (fun j => next σ v i y j (θ j)) i
    (fun j hj => by rw [next,update_of_ne hj]), next,update_self]
  rw [← mul_prod_erase _ (fun j => v j (θ j)) (mem_univ i)]
  simp only [ask]; ring

lemma others_self (v : Weights I) (i : I) (y : Bool) : others (next σ v i y) i = others v i := by
  exact prod_congr rfl fun j hj => by rw [next,update_of_ne (mem_erase.mp hj).1]

lemma others_step (v : Weights I) {i j : I} (h : j ≠ i) :
    (∑ y, others (next σ v i y) j) = others v j := by
  let H := univ.erase j
  have hi : i ∈ H := mem_erase.mpr ⟨h.symm,mem_univ _⟩
  let t := ∏ k ∈ H.erase i, (v k true + v k false)
  have e (y) : others (next σ v i y) j = (next σ v i y i true + next σ v i y i false) * t := by
    rw [others, ← mul_prod_erase _ _ hi]
    congr 1
    exact prod_congr rfl fun k hk => by rw [next,update_of_ne (mem_erase.mp hk).1]
  have e' : others v j = (v i true + v i false) * t := (mul_prod_erase H _ hi).symm
  simp only [e, e', Fintype.sum_bool]; simp [next]; ring

omit [Fintype I] in
def bump (k : I → ℕ) (i : I) := update k i (k i + 1)

lemma cost_step (v : Weights I) (i : I) (k : I → ℕ) :
    (∑ y, cost μ F σ (next σ v i y) k) = cost μ F σ v (bump k i) := by
  unfold cost
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [← mul_sum]
  congr 1
  by_cases hj : j = i
  · subst j
    simp only [bump,update_self, V_certain, revealed, others_self, Fintype.sum_bool]
    rw [mul_add]; simp [next, mul_comm]
  · have e (y) : next σ v i y j = v j := update_of_ne hj _ _
    simp only [bump, update_of_ne hj,e,← sum_mul,others_step σ v hj]

lemma cost_mono (hμ : μ ∈ simplex I) {v : Weights I} (hv : valid v) {k l : I → ℕ} (h : ∀ i, k i ≤ l i) :
    cost μ F σ v k ≤ cost μ F σ v l := sum_le_sum fun i _ =>
  mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (V_mono_samples _ _ _ _ _ (h i))
    (others_nonneg hv i)) (hμ.1 i)

lemma cost_half (k : I → ℕ) : cost μ F σ (fun _ => half) k =
    ∑ i, μ i * optimum (F i) certain (σ i) (k i) := by
  have h (i : I) : others (fun _ => half) i = 1 := by norm_num [others, half]
  simp only [cost,h,one_mul]; rfl

/-- A committed schedule still allows joint, answer-dependent terminal decisions. -/
def fixed (M : Menu (I → Bool)) : {n : ℕ} → (Fin n → I) → Menu (I → Bool)
  | 0, _ => M
  | _+1, s => (ask σ (s 0)).observe (fixed M (Fin.tail s))

def counts : {n : ℕ} → (Fin n → I) → I → ℕ
  | 0, _ => fun _ => 0
  | _+1, s => bump (counts (Fin.tail s)) (s 0)

theorem fixed_value (hμ : μ ∈ simplex I) {n : ℕ} (s : Fin n → I) {v : Weights I} (hv : valid v) :
    (fixed σ (Survey.tasks μ F) s).value (joint v) = cost μ F σ v (counts s) := by
  induction n generalizing v with
  | zero => exact terminal μ F σ hμ hv
  | succ n ih =>
    rw [fixed,Channel.observe_value,counts,← cost_step]
    exact sum_congr rfl fun y _ => by rw [update_joint]; exact ih _ (valid_next σ hv _ _)

omit [DecidableEq I] in
lemma fixed_inv (hf : ∀ i, Fair (F i)) {n : ℕ} (s : Fin n → I) :
    Invariant (fixed σ (Survey.tasks μ F) s) := by
  induction n with
  | zero => exact tasks_inv _ _ hf
  | succ n ih => exact ask_inv (ih _) _ _

variable [Nonempty I]

def designs (M : Menu (I → Bool)) (n : ℕ) := Menu.mix (fun s : Fin n → I => fixed σ M s)

theorem committed (hμ : μ ∈ simplex I) (hf : ∀ i, Fair (F i)) (n : ℕ) :
    (designs σ (Survey.tasks μ F) n).Exact
      (univ.sup' univ_nonempty fun s : Fin n → I => ∑ i, μ i * optimum (F i) certain (σ i) (counts s i)) := by
  have h : Invariant (designs σ (Survey.tasks μ F) n) := by
    rintro b _ ⟨⟨p,g⟩,⟨hp,hg⟩,rfl⟩
    exact ⟨(p,fun s => g s ∘ flip b), ⟨hp, fun s => fixed_inv μ F σ hf s b _ (hg s)⟩,rfl⟩
  have he := h.exact
  rw [designs, Menu.mix_value, uniform_joint] at he
  have hv : valid (fun _ : I => half) := fun _ => half_prob.1
  simp only [fixed_value μ F σ hμ _ hv,cost_half] at he
  exact he

/-- Even a fully adaptive query planner cannot do better than n labels at *each* prompt. -/
theorem all_queries_bound (hμ : μ ∈ simplex I) (n : ℕ) {v : Weights I} (hv : valid v) :
    bellman (ask σ) (Survey.tasks μ F) n (joint v) ≤ cost μ F σ v (fun _ => n) := by
  induction n generalizing v with
  | zero => exact (terminal μ F σ hμ hv).le
  | succ n ih =>
    rw [bellman]
    apply sup'_le
    intro i _
    apply le_trans _ (cost_mono μ F σ hμ hv (k := bump (fun _ => n) i) (by
      intro j; simp only [bump,update_apply]; split <;> simp))
    rw [← cost_step]
    exact sum_le_sum fun y _ => by rw [update_joint]; exact ih (valid_next σ hv _ _)

end Goodhart.Cube
