import Goodhart.QueryBudget

/-! Closed active laws. The first d paid comparisons suffice to learn every orientation in
the noiseless case. In the aligned-stakes model, the exact low-data slope survives noise.
The converse permits arbitrary repeated queries and arbitrary history-dependent choices. -/

noncomputable section
namespace Goodhart
open Finset Function

/-- Exact cost of leaving a prompt unobserved. -/
theorem Menu.blank_formula {F : Menu Bool} (hf : Fair F) (c : Rate) (n : ℕ) :
    optimum F c never n = F.oracle - (1-c.val)^n * (F.oracle-F.blind) := by
  apply le_antisymm
  · have h := (Menu.loss_bounds hf c never n).1
    rw [Menu.loss,Walk.noiseless _ _ rfl] at h; linarith
  induction n with
  | zero => simp [optimum,V_zero,Menu.blind,half]
  | succ n ih =>
    have ho := Menu.clairvoyant hf
    rw [optimum,V_certain,revealed,V_zero,V_zero] at ho
    have he : F.oracle ≤ revealed F c never n (1/2) (1/2) := by
      rw [← ho]; exact add_le_add (V_base F c never n _ _) (V_base F c never n _ _)
    rw [optimum,V_mix,pow_succ]
    unfold optimum at ih
    linarith [mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr c.property.2),mul_le_mul_of_nonneg_left he c.property.1]

namespace Cube
variable {I : Type} [DecidableEq I]

lemma count_sum {n : ℕ} (s : Fin n → I) (i : I) :
    counts s i = ∑ j, if i = s j then 1 else 0 := by
  induction n with
  | zero => simp [counts]
  | succ n ih =>
    rw [counts,Fin.sum_univ_succ]
    by_cases h : i = s 0
    · subst i; rw [bump,update_self,ih,if_pos rfl,add_comm]; rfl
    · rw [bump,update_of_ne h,ih,if_neg h,zero_add]; rfl

lemma distinct_counts {n : ℕ} (s : Fin n ↪ I) (i : I) :
    counts s i = if i ∈ univ.image s then 1 else 0 := by
  rw [count_sum, ← Finset.sum_ite_eq (univ.image s) i (fun _ => (1:ℕ)),sum_image s.injective.injOn]

variable [Fintype I] [Nonempty I]

omit [DecidableEq I] in
lemma fixed_subset (σ : I → Rate) (M : Menu (I → Bool)) {n : ℕ} (s : Fin n → I) :
    (fixed σ M s).carrier ⊆ (active (ask σ) M n).carrier := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rintro _ ⟨f,hf,rfl⟩
    rw [active]
    exact Menu.into_mix _ (s 0) ⟨f,fun y => ih _ (hf y),rfl⟩

variable (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] (G : Menu Bool) (σ : Rate)

/-- Achievable by scheduling a distinct prompt on each of the first n queries. -/
theorem linear_lower {n : ℕ} (hn : n ≤ Fintype.card I) :
    G.blind + n/(Fintype.card I:ℝ) * (optimum G certain σ 1-G.blind) ≤ interactive (uniform I) G σ n := by
  obtain ⟨s⟩ := Embedding.nonempty_of_card_le (show Fintype.card (Fin n) ≤ Fintype.card I by simpa)
  let M := Survey.tasks (uniform I) (fun _ => G)
  rw [interactive,← active_value,uniform_joint]
  apply le_trans _ (Menu.more _ _ (fixed_subset (fun _ => σ) M s) _)
  rw [fixed_value _ _ _ (uniform_prob I) _ (fun _ => half_prob.1),cost_half]
  let D := optimum G certain σ 1-G.blind
  have e (i : I) : uniform I i * optimum G certain σ (counts s i) =
      uniform I i * G.blind + (if i ∈ univ.image s then (Fintype.card I:ℝ)⁻¹ * D else 0) := by
    rw [distinct_counts]
    split
    · unfold D uniform; ring
    · rw [add_zero]; rfl
  simp only [e,sum_add_distrib,← sum_mul,(uniform_prob I).2,one_mul]
  rw [← Finset.sum_filter,filter_mem_eq_inter,univ_inter,sum_const,card_image_of_injective _ s.injective,
    card_univ,Fintype.card_fin,nsmul_eq_mul,div_eq_mul_inv,mul_assoc]

theorem linear_exact (hf : Fair G) (hs : σ.val ≤ 1-σ.val)
    (h : optimum G certain σ 1-G.blind = (1-2*σ.val)*(G.oracle-G.blind))
    {n : ℕ} (hn : n ≤ Fintype.card I) : interactive (uniform I) G σ n =
    G.blind + n/(Fintype.card I:ℝ) * ((1-2*σ.val)*(G.oracle-G.blind)) := by
  apply le_antisymm (linear_upper I G σ hf hs n)
  rw [← h]; exact linear_lower I G σ hn

/-- At equal stakes, any hard KL budget, and n ≤ d, spreading the queries is optimal even
against a fully adaptive learner. The exact gain over the blind value is linear in n/d. -/
theorem sparse (R : Stakes) (ha : R.a = R.b) (S : Source) (K : ℝ) (hK : 0 ≤ K)
    (hs : σ.val ≤ 1-σ.val) {n : ℕ} (hn : n ≤ Fintype.card I) :
    let F := R.payoff (S.ref.ball K hK)
    interactive (uniform I) F σ n = (n/(Fintype.card I:ℝ)) * ((1-2*σ.val)*F.oracle) := by
  intro F
  have hf := R.fair_ball S K hK
  have he (s : Rate) (m : ℕ) : optimum F certain s m = R.naive S (accuracy certain s m) K hK :=
    R.aligned S K hK ha _ _ _
  have hb : F.blind = 0 := by
    change optimum F certain σ 0 = _
    rw [he,accuracy_zero]; unfold Stakes.naive; simp [Stakes.result,Stakes.high,Stakes.low,ha]; ring
  have ho : F.oracle = R.naive S 1 K hK := by
    rw [← Menu.clairvoyant (show Fair F from hf),he,accuracy_one _ _ (by norm_num [never])]; norm_num [never,certain]
  have h : optimum F certain σ 1-F.blind = (1-2*σ.val)*(F.oracle-F.blind) := by
    rw [hb,ho,he,accuracy_one _ _ hs]; simp [certain,Stakes.naive,Stakes.result,Stakes.high,Stakes.low,ha]; ring
  rw [linear_exact I F σ hf hs h hn,hb,zero_add,sub_zero]

/-- Across all n the exact noiseless active and passive values, hence the exact gap. -/
theorem noiseless_law (hf : Fair G) (S : Source) (n : ℕ) :
    let d := Fintype.card I
    let c := S.coverage I
    interactive (uniform I) G never n = G.blind + (min n d:ℕ)/(d:ℝ) * (G.oracle-G.blind) ∧
    optimum G c never n = G.oracle - (1-c.val)^n * (G.oracle-G.blind) := by
  intro d c
  refine ⟨?_,Menu.blank_formula hf c n⟩
  have h (m : ℕ) (hm : m ≤ d) : interactive (uniform I) G never m =
      G.blind + m/(d:ℝ) * (G.oracle-G.blind) := by
    simpa only [show 1-2*never.val = 1 by norm_num [never],one_mul] using
      linear_exact I G never hf (by norm_num [never]) (by rw [Menu.clairvoyant hf]; norm_num [never]) hm
  rcases le_total n d with hh|hh
  · rw [min_eq_left hh]; exact h _ hh
  have hd : (d:ℝ) ≠ 0 := by unfold d; positivity
  rw [min_eq_right hh,div_self hd,one_mul,add_sub_cancel]
  have hl : G.oracle = interactive (uniform I) G never d := by
    rw [h d le_rfl,div_self hd,one_mul,add_sub_cancel]
  apply le_antisymm
  · apply le_trans (bounds S (uniform I) G never (uniform_prob I) hf n).2
    rw [Menu.blank_formula hf]; exact sub_le_self _ (mul_nonneg (pow_nonneg
      (sub_nonneg.mpr certain.property.2) _) (sub_nonneg.mpr (Menu.blind_le hf)))
  · rw [hl,interactive,interactive,← active_value,← active_value]
    exact increases _ _ _ hh

end Cube
end Goodhart
