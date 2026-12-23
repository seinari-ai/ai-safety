import Pure.UniversalPrior.Hidden

/-! A positive observed cylinder has a uniformly heavy deterministic
continuation when every accessible terminal class has a unique output at
each length. We never reconstruct the hidden trajectory from the output. -/
namespace UniversalPrior.Hidden
open Finset
open scoped Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

theorem onward {s t u} (h : Reach c s t) (g : Reach c t u) : Reach c s u := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy⟩ := g
  refine ⟨x++y,?_⟩; rw [kernel_append]
  exact (mul_pos hx hy).trans_le (single_le_sum (f := fun v => kernel c s x v * kernel c v y u)
    (fun v _ => mul_nonneg (kernel_nonneg _ _ _ _) (kernel_nonneg _ _ _ _)) (mem_univ t))

theorem terminal (s : S) : ∃ t, Reach c s t ∧ Closed c t := by
  let R (q : S) := univ.filter (Reach c q)
  have self (q) : q ∈ R q := mem_filter.mpr ⟨mem_univ _,[],by simp⟩
  obtain ⟨t,ht,hm⟩ := exists_min_image (R s) (fun q => (R q).card) ⟨s,self s⟩
  have hst := (mem_filter.mp ht).2
  refine ⟨t,hst,fun u hu => ?_⟩
  have sub : R u ⊆ R t := fun v hv => mem_filter.mpr ⟨mem_univ _,onward c hu (mem_filter.mp hv).2⟩
  have eq := eq_of_subset_of_card_le sub (hm u (mem_filter.mpr ⟨mem_univ _,onward c hst hu⟩))
  exact (mem_filter.mp (show t ∈ R u from eq.symm ▸ self t)).2

theorem certain (s : S) (h : ¬ Split c s) (n : ℕ) :
    ∃ x : Word, x.length = n ∧ future c s x = 1 := by
  induction n with
  | zero => exact ⟨[],rfl,future_nil c s⟩
  | succ n ih =>
    obtain ⟨x,hx,e⟩ := ih
    have total := (future_step c s x).trans e
    by_cases hf : 0 < future c s (x++[false])
    · refine ⟨x++[false],by simp [hx],?_⟩
      have ht : ¬ 0 < future c s (x++[true]) := fun ht => h ⟨_,_,by simp,by simp,hf,ht⟩
      linarith [future_nonneg c s (x++[true])]
    · exact ⟨x++[true],by simp [hx],by linarith [future_nonneg c s (x++[false])]⟩

/-- One positive route per state and one posterior maximum suffice. -/
theorem heavy (h : ¬ Branch c) : ∃ δ : ℝ, 0 < δ ∧ ∀ x, 0 < law c x → ∀ n : ℕ,
    ∃ z : Word, x <+: z ∧ n ≤ z.length ∧ δ * law c x ≤ law c z := by
  have ne : (univ : Finset S).Nonempty := by
    by_contra h0
    have := c.init_sum
    rw [not_nonempty_iff_eq_empty.mp h0,sum_empty] at this
    norm_num at this
  choose t w e using fun s => show ∃ t, ∃ w, 0 < kernel c s w t ∧ Closed c t from by
    obtain ⟨t,⟨w,hw⟩,ht⟩ := terminal c s
    exact ⟨t,w,hw,ht⟩
  let p s := kernel c s (w s) (t s)
  obtain ⟨u,_,hu⟩ := exists_min_image univ p ne
  have hp : 0 < p u := (e u).1
  have count : 0 < ((univ : Finset S).card : ℝ) := by exact_mod_cast card_pos.mpr ne
  refine ⟨p u / (univ : Finset S).card,div_pos hp count,fun x hx n => ?_⟩
  obtain ⟨s,_,hs⟩ := exists_max_image univ (flow c x) ne
  have le : law c x ≤ (univ : Finset S).card * flow c x s := by
    simpa [law] using (sum_le_sum hs)
  have hxs := pos_of_mul_pos_right (hx.trans_le le) count.le
  have mass : flow c x s * p s ≤ flow c (x++w s) (t s) := by
    rw [flow_append]; exact single_le_sum (f := fun v => flow c x v * kernel c v (w s) (t s))
      (fun v _ => mul_nonneg (flow_nonneg _ _ _) (kernel_nonneg _ _ _ _)) (mem_univ s)
  have acc : Access c (t s) := ⟨_,(mul_pos hxs (e s).1).trans_le mass⟩
  obtain ⟨y,hy,ey⟩ := certain c (t s) (fun sp => h ⟨_,acc,(e s).2,sp⟩) n
  refine ⟨(x++w s)++y,⟨w s++y,by simp⟩,by simp [hy]; omega,?_⟩
  rw [law_append]
  have last := single_le_sum (s := univ) (f := fun v => flow c (x++w s) v * future c v y)
    (fun v _ => mul_nonneg (flow_nonneg _ _ _) (future_nonneg _ _ _)) (mem_univ (t s))
  rw [ey,mul_one] at last
  apply le_trans _ (mass.trans last)
  calc
    _ ≤ p u / (univ : Finset S).card * ((univ : Finset S).card * flow c x s) :=
      mul_le_mul_of_nonneg_left le (div_pos hp count).le
    _ = flow c x s * p u := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (hu s (mem_univ s)) hxs.le

#print axioms heavy
end UniversalPrior.Hidden
