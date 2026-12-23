import Pure.UniversalPrior.RawDefs

/-! Local conservation implies a prefix-free budget for the supremum of
all reachable marks. A mark can lie strictly below its node. On an antichain
containing that mark, no child below the mark can generate another bill. -/
namespace UniversalPrior.Atomless
open Relation Finset
open scoped Classical

theorem tree_budget {X : Type} {E : ℕ → (Word × X) → (Word × X) → Prop} {r : ℕ → (Word × X)}
    {m : ℕ → (Word × X) → Word → ℝ} {b : ℕ → (Word × X) → ℝ}
    (bn : ∀ i v, 0 ≤ b i v) (br : ∀ i, b i (r i) ≤ 1) (hn : ∀ i v y, 0 ≤ m i v y)
    (locality : ∀ i v, ∃ T : Finset (Word × X), (∀ z, E i v z → z ∈ T) ∧
      (∀ z ∈ T, v.1 <+: z.1 ∧ v.1.length < z.1.length ∧
        ∀ y, m i v y ≠ 0 → ¬ z.1 <+: y) ∧
      (∀ F : Finset Word, IsAntichain List.IsPrefix (F : Set Word) →
        (∑ y ∈ F, m i v y) + (∑ z ∈ T, if ∃ y ∈ F, m i v y ≠ 0 ∧ y <+: z.1 then 0 else b i z) ≤ b i v) ∧
      (∀ y, m i v y ≠ 0 → v.1 <+: y)) :
    (∀ i v, ReflTransGen (E i) (r i) v → ∀ y, m i v y ≤ 1) ∧
      ∀ i, Demand.Budget (reachSup E r m i) 1 := by
  choose T cover down cost support using locality
  have below (i : ℕ) (v w : (Word × X)) (h : ReflTransGen (E i) v w) (y : Word)
      (ne : m i w y ≠ 0) : v.1 <+: y := by
    have hp : v.1 <+: w.1 := by
      clear ne
      induction h with
      | refl => exact List.prefix_rfl
      | tail _ e ih => exact ih.trans (down i _ _ (cover i _ _ e)).1
    exact hp.trans (support i w y ne)
  -- Construct a single affordable majorant for all reachable bills on F.
  -- Taking suprema after this induction avoids any choice of maximizers.
  have major (i : ℕ) (F : Finset Word) (hf : IsAntichain List.IsPrefix (F : Set Word))
      (k : ℕ) (v : (Word × X)) (hk : ∀ y ∈ F, y.length < v.1.length + k) :
      ∃ d : Word → ℝ, (∀ y, 0 ≤ d y) ∧ (∑ y ∈ F, d y) ≤ b i v ∧
        ∀ w, ReflTransGen (E i) v w → ∀ y ∈ F, m i w y ≤ d y := by
    induction k generalizing v with
    | zero =>
      refine ⟨fun _ => 0,fun _ => le_rfl,by simpa using bn i v,?_⟩
      intro w hw y hy
      exact le_of_not_gt fun h => (Nat.not_lt_of_le (below i v w hw y h.ne').length_le)
        (by simpa using hk y hy)
    | succ k ih =>
      let blocked := fun z : (Word × X) => ∃ y ∈ F, m i v y ≠ 0 ∧ y <+: z.1
      have sub (z : (Word × X)) (hz : z ∈ T i v) : ∃ d : Word → ℝ, (∀ y, 0 ≤ d y) ∧
          (∑ y ∈ F, d y) ≤ (if blocked z then 0 else b i z) ∧
          ∀ w, ReflTransGen (E i) z w → ∀ y ∈ F, m i w y ≤ d y := by
        have hz' := down i v z hz
        split
        · rename_i h
          obtain ⟨x,hx,hne,hxz⟩ := h
          refine ⟨fun _ => 0,fun _ => le_rfl,by simp,?_⟩
          intro w hw y hy
          apply le_of_not_gt
          intro h
          have hzy := below i z w hw y h.ne'
          have eq : x = y := by_contra fun hne => hf hx hy hne (hxz.trans hzy)
          exact hz'.2.2 x hne (eq ▸ hzy)
        · apply ih z
          intro y hy
          have := hk y hy
          have := hz'.2.1
          omega
      choose! d dn dc dd using sub
      refine ⟨fun y => m i v y + ∑ z ∈ T i v, d z y,
        fun y => add_nonneg (hn _ _ _) (sum_nonneg fun z hz => dn z hz y),?_,?_⟩
      · rw [sum_add_distrib,sum_comm (s := F) (t := T i v)]
        exact (add_le_add le_rfl (sum_le_sum fun z hz => dc z hz)).trans (cost i v F hf)
      · intro w hw y hy
        have hnn (z) (hz : z ∈ T i v) := dn z hz y
        rcases hw.cases_head with rfl | ⟨z,he,hz⟩
        · exact le_add_of_nonneg_right (sum_nonneg hnn)
        · have hmem := cover i v z he
          exact (dd z hmem _ hz y hy).trans ((single_le_sum hnn hmem).trans
            (le_add_of_nonneg_left (hn _ _ _)))
  have root (i : ℕ) (F : Finset Word) (hf : IsAntichain List.IsPrefix (F : Set Word)) :=
    major i F hf (F.sup List.length + 1) (r i) (fun y hy => by
      have := le_sup (f := List.length) hy; omega)
  have hb (i v) (hv : ReflTransGen (E i) (r i) v) (y : Word) : m i v y ≤ 1 := by
    obtain ⟨d,_,hc,hd⟩ := root i {y} (by simp)
    exact (hd v hv y (by simp)).trans ((by simpa using hc : d y ≤ b i (r i)).trans (br i))
  refine ⟨hb,fun i F hf => ?_⟩
  obtain ⟨d,hnn,hc,hd⟩ := root i F hf
  apply le_trans _ (hc.trans (br i))
  apply sum_le_sum
  intro y hy
  apply (reachSup_lub hb i y).2
  rintro _ (rfl|⟨v,hv,rfl⟩)
  · exact hnn y
  · exact hd v hv y hy

#print axioms tree_budget
end UniversalPrior.Atomless
