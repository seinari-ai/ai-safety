import Pure.TransportIdealReserve
import Pure.TransportCategoricalRealize

/-! Compile private slot coins, ties and removal marks into an experiment.
Only active columns require labels. The label budget is fixed before the
continuation is called and is independent of the unknown symbol law. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Controlled Categorical Function
open scoped Classical
noncomputable section
variable {I A D : Type} [Fintype I] [DecidableEq I] [Fintype D] {k M T : ℕ}

theorem report_mem {w : A → D → ℝ} (hw : ∀ a, w a ∈ stdSimplex ℝ D) (e : Experiment A D k) :
    report e w ∈ Set.Icc (0:ℝ) 1 := by
  have b {l} (t : Test A D l) : win w t ∈ Set.Icc (0:ℝ) 1 := by
    induction t with
    | stop x => cases x <;> simp [win]
    | ask a f ih => exact average_test (hw a) ih
  refine ⟨e.pos _ (fun t => (b t).1),?_⟩
  have p := e.pos (1 - win w) (fun t => sub_nonneg.mpr (b t).2)
  rw [map_sub,e.total] at p; exact sub_nonneg.mp p

variable [Nonempty D]

private theorem allocate [Nonempty I] (a : A) (L : ℕ) (s : Finset I) (hs : s.card ≤ L)
    (E : (I → D) → Experiment A D k) (live : ∀ l u, (∀ i ∈ s, l i = u i) → E l = E u) :
    ∃ e : Experiment A D (k+L), ∀ w : A → D → ℝ, (∀ a, w a ∈ stdSimplex ℝ D) →
      report e w = avg (joint (fun _ : I => w a)) (fun l => report (E l) w) := by
  induction L generalizing s E with
  | zero =>
    let z : I → D := fun _ => Classical.arbitrary D
    have e : s = ∅ := card_eq_zero.mp (by omega)
    refine ⟨E z,fun w hw => ?_⟩
    simp only [fun l => live l z (by simp [e]),avg_const (joint_mem (fun _ : I => hw a))]
  | succ L ih =>
    obtain ⟨i,hi⟩ : ∃ i : I, (s.erase i).card ≤ L := by
      by_cases h : s.Nonempty
      · obtain ⟨i,hi⟩ := h; exact ⟨i,by rw [card_erase_of_mem hi]; omega⟩
      · exact ⟨Classical.arbitrary I,by simp [not_nonempty_iff_eq_empty.mp h]⟩
    have step (d : D) (l u : I → D) (e : ∀ j ∈ s.erase i, l j = u j) : E (update l i d) = E (update u i d) := by
      apply live; intro j hj; by_cases h : j = i
      · simp [h]
      · rw [update_of_ne h,update_of_ne h,e _ (mem_erase.mpr ⟨h,hj⟩)]
    choose F hF using fun d => ih (s.erase i) hi (fun l => E (update l i d)) (step d)
    obtain ⟨e,he⟩ := Categorical.observe a F
    refine ⟨e,fun w hw => ?_⟩
    rw [(he w).2]; simp_rw [fun d => hF d w hw]
    exact refresh (fun _ : I => hw a) i (fun l => report (E l) w)

variable [DecidableEq D]

theorem compile (a : A) (hm : 1 ≤ (M:ℝ)) (ht : 0 < T)
    (e : (D → ℕ) → Full D M (M*T) → Experiment A D k) :
    ∃ E : Experiment A D (k+4*T), ∀ w : A → D → ℝ, (∀ a, w a ∈ stdSimplex ℝ D) →
      |report E w - ideal M (M*T) (w a) (fun b x => report (e b x) w)| ≤
        exp (-(T:ℝ)) + fee M (M*T) (Fintype.card D) := by
  have mp : 0 < M := by exact_mod_cast zero_lt_one.trans_le hm
  have hh := Nat.mul_pos mp ht
  let I := Draw (M*(M*T))
  let _ : Nonempty I := ⟨(0,⟨0,Nat.mul_pos mp hh⟩)⟩
  have v := coins_mem hm (M*(M*T))
  have vt : joint (fun _ : D => bit (1/2)) ∈ stdSimplex ℝ _ := joint_mem fun _ => valid (by constructor <;> norm_num)
  have vs : joint (fun _ : Address D M (M*T) => uniform (M*T)) ∈ stdSimplex ℝ _ := joint_mem fun _ => uniform_mem hh
  let follow := fun x : I → D → Bool => draw vt (fun t => draw vs (fun s => e (tieCount (refBits x) t) (handles x s)))
  let W := fun (w : A → D → ℝ) c => avg (joint (fun _ : I => w a)) (fun l => report (follow (columns c l)) w)
  have step (c : I → Bool) : ∃ F : Experiment A D (k+4*T), ∀ w : A → D → ℝ, (∀ a, w a ∈ stdSimplex ℝ D) →
      |report F w - W w c| ≤ Slots.mark (fun d => 3*((M*T:ℕ):ℝ)/M+T ≤ uses d) c := by
    by_cases h : uses c ≤ 4*T
    · obtain ⟨F,hF⟩ := allocate a (4*T) (univ.filter fun i => c i = true) h (fun l => follow (columns c l)) (by
        intro l u eq; apply congrArg follow; funext i b; cases t : c i
        · simp [columns,t]
        · simp [columns,t,eq i (by simp [t])])
      refine ⟨F,fun w hw => ?_⟩
      rw [hF w hw]; change |W w c-W w c| ≤ _; rw [sub_self,abs_zero]; unfold Slots.mark; split <;> norm_num
    · refine ⟨(Test.stop false).pure,fun w hw => ?_⟩
      have u : W w c ∈ Set.Icc (0:ℝ) 1 := average_test (joint_mem (fun _ => hw a)) (fun _ => report_mem hw _)
      have cap' : 3*((M*T:ℕ):ℝ)/M+T ≤ uses c := by
        rw [Nat.cast_mul,← mul_assoc,mul_right_comm,mul_div_cancel_right₀ _ (by positivity : (M:ℝ) ≠ 0)]
        have j : (4:ℝ)*T < uses c := by exact_mod_cast Nat.lt_of_not_le h
        linarith
      rw [Slots.mark,if_pos cap']; change |(0:ℝ) - W w c| ≤ 1
      rw [zero_sub,abs_neg,abs_of_nonneg u.1]; exact u.2
  choose F hF using step
  refine ⟨draw v F,fun w hw => ?_⟩
  let f := fun b x => report (e b x) w
  have eq : simulate M (M*T) (w a) f = avg (coins M (M*(M*T))) (W w) := by
    simp only [simulate,f,W,follow,report,draw_avg,extras,avg]; rfl
  refine (abs_sub_le _ (simulate M (M*T) (w a) f) _).trans (add_le_add ?_ (ideal_close hm hh (hw a) f (fun _ _ => report_mem hw _)))
  rw [eq,report,draw_avg,avg,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans (le_trans ?_ (cap hm (M*T) T))
  apply sum_le_sum; intro c _; rw [← mul_sub,abs_mul,abs_of_nonneg (v.1 c)]
  exact mul_le_mul_of_nonneg_left (hF c w hw) (v.1 c)

#print axioms compile
end
end TransportGame.Pool.Reserve
