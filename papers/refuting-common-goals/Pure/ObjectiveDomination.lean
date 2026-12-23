import Pure.ObjectiveMargin

/-! A directed domination bound in terms of the largest independent set.
For a reflexive relation we obtain the stronger bound `2*A*k`. -/
namespace ObjectiveTransport.Triple
open Finset
open scoped Classical
variable {X : Type} (R : X → X → Prop) (h : ∀ x, R x x)

private theorem smallColumn (S : Finset X) (ne : S.Nonempty) :
    ∃ x ∈ S, (S.filter (fun y => R y x)).card ≤ (S.filter (R x)).card := by
  by_contra! bad
  have less := sum_lt_sum_of_nonempty ne bad
  have swap : (∑ x ∈ S, ∑ y ∈ S, if R x y then (1:ℕ) else 0) =
      ∑ y ∈ S, ∑ x ∈ S, if R x y then (1:ℕ) else 0 := sum_comm
  simp only [sum_boole, Nat.cast_id] at swap
  exact (ne_of_lt less) swap

include h in
private theorem manyIndependent (D : ℕ) (S : Finset X)
    (cap : ∀ x ∈ S, (S.filter (R x)).card ≤ D) :
    ∃ T : Finset X, T ⊆ S ∧ (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ R i j) ∧ S.card ≤ 2*D*T.card := by
  by_cases ne : S.Nonempty
  · obtain ⟨x,hx,small⟩ := smallColumn R S ne
    let U := S.filter (R x) ∪ S.filter (fun y => R y x)
    have sub : U ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
    have xu : x ∈ U := mem_union_left _ (mem_filter.mpr ⟨hx,h x⟩)
    have bound : U.card ≤ 2*D := by
      have a := cap x hx
      exact (card_union_le _ _).trans (by omega)
    have count := card_sdiff_add_card_eq_card sub
    have decrease : (S \ U).card < S.card := by
      have pos := card_pos.mpr (show U.Nonempty from ⟨x,xu⟩)
      omega
    obtain ⟨T,subT,ind,est⟩ := manyIndependent D (S \ U) (by
      intro i hi
      exact (card_le_card (filter_subset_filter _ sdiff_subset)).trans (cap i (sdiff_subset hi)))
    have outside : ∀ y ∈ T, ¬ R x y ∧ ¬ R y x := by
      intro y hy
      obtain ⟨ys,yu⟩ := mem_sdiff.mp (subT hy)
      exact ⟨fun r => yu (mem_union_left _ (mem_filter.mpr ⟨ys,r⟩)),
        fun r => yu (mem_union_right _ (mem_filter.mpr ⟨ys,r⟩))⟩
    refine ⟨insert x T, insert_subset hx (subT.trans sdiff_subset), ?_, ?_⟩
    · intro i hi j hj hij
      rcases mem_insert.mp hi with rfl|it <;> rcases mem_insert.mp hj with rfl|jt
      · exact (hij rfl).elim
      · exact (outside j jt).1
      · exact (outside i it).2
      · exact ind i it j jt hij
    · have xt : x ∉ T := fun hx => (outside x hx).1 (h x)
      rw [card_insert_of_notMem xt, Nat.mul_succ]
      omega
  · exact ⟨∅,empty_subset _,by simp,by simp [not_nonempty_iff_eq_empty.mp ne]⟩
termination_by S.card

include h in
private theorem largeRow (S : Finset X) (A : ℕ) (ne : S.Nonempty)
    (pack : ∀ T : Finset X, T ⊆ S → (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ R i j) → T.card ≤ A) :
    ∃ x ∈ S, S.card ≤ 2*A*(S.filter (R x)).card := by
  obtain ⟨x,hx,maximal⟩ := S.exists_max_image (fun i => (S.filter (R i)).card) ne
  obtain ⟨T,sub,ind,est⟩ := manyIndependent R h _ S maximal
  refine ⟨x,hx,est.trans ?_⟩
  rw [mul_right_comm]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (pack T sub ind))

/- After n greedy selections the leftover B obeys n|B| ≤ 2A(|S|−|B|).
Every selected row covers at least |B|/(2A) previously uncovered vertices. -/
include h in
private theorem greedy (A n : ℕ) (S : Finset X)
    (pack : ∀ T : Finset X, T ⊆ S → (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ R i j) → T.card ≤ A) :
    ∃ T B : Finset X, T ⊆ S ∧ B ⊆ S ∧ T.card ≤ n ∧
      n*B.card ≤ 2*A*(S.card-B.card) ∧ ∀ j ∈ S, j ∈ B ∨ ∃ i ∈ T, R i j := by
  induction n generalizing S with
  | zero => exact ⟨∅,S,empty_subset _,Subset.rfl,by simp,by simp,fun j hj => Or.inl hj⟩
  | succ n ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨x,hx,big⟩ := largeRow R h S A ne pack
      let U := S.filter (R x)
      have sub : U ⊆ S := filter_subset _ _
      have count := card_sdiff_add_card_eq_card sub
      obtain ⟨T,B,ts,bs,tc,bc,covers⟩ := ih (S \ U) (fun I s => pack I (s.trans sdiff_subset))
      refine ⟨insert x T,B,insert_subset hx (ts.trans sdiff_subset),bs.trans sdiff_subset,
        (card_insert_le x T).trans (Nat.succ_le_succ tc),?_,?_⟩
      · have bsub := card_le_card bs
        have split : S.card-B.card = ((S \ U).card-B.card)+U.card := by omega
        rw [Nat.succ_mul, split, Nat.mul_add]
        exact Nat.add_le_add bc ((bsub.trans (card_le_card sdiff_subset)).trans big)
      · intro j hj
        by_cases ju : j ∈ U
        · exact Or.inr ⟨x,mem_insert_self _ _,(mem_filter.mp ju).2⟩
        rcases covers j (mem_sdiff.mpr ⟨hj,ju⟩) with jb|⟨i,it,r⟩
        · exact Or.inl jb
        · exact Or.inr ⟨i,mem_insert_of_mem it,r⟩
    · rw [not_nonempty_iff_eq_empty.mp ne]
      exact ⟨∅,∅,by simp⟩

include h in
theorem dominationSharp (S : Finset X) (A k : ℕ) (size : S.card < 2^k)
    (pack : ∀ T : Finset X, T ⊆ S → (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ R i j) → T.card ≤ A) :
    ∃ T : Finset X, T ⊆ S ∧ T.card ≤ 2*A*k ∧ ∀ j ∈ S, ∃ i ∈ T, R i j := by
  induction k generalizing S with
  | zero =>
    rw [pow_zero] at size
    have se := card_eq_zero.mp (show S.card = 0 by omega)
    exact ⟨∅,by simp [se]⟩
  | succ k ih =>
    by_cases ne : S.Nonempty
    · obtain ⟨x,hx⟩ := ne
      have pos : 0 < 2*A := by
        have one := pack {x} (singleton_subset_iff.mpr hx) (by simp)
        simp only [card_singleton] at one
        omega
      obtain ⟨T,B,ts,bs,tc,bc,cover⟩ := greedy R h A (2*A) S pack
      have half := Nat.le_of_mul_le_mul_left bc pos
      rw [pow_succ] at size
      obtain ⟨V,vb,vc,dom⟩ := ih B (by omega) (fun I s => pack I (s.trans bs))
      refine ⟨T ∪ V,union_subset ts (vb.trans bs),(card_union_le T V).trans ?_,?_⟩
      · rw [Nat.mul_succ]; omega
      · intro j hj
        rcases cover j hj with jb|⟨i,it,r⟩
        · obtain ⟨i,iv,r⟩ := dom j jb
          exact ⟨i,mem_union_right _ iv,r⟩
        · exact ⟨i,mem_union_left _ it,r⟩
    · exact ⟨∅,by simp [not_nonempty_iff_eq_empty.mp ne]⟩

include h in
theorem domination (S : Finset X) (A k : ℕ) (size : S.card < 2^k)
    (pack : ∀ T : Finset X, T ⊆ S → (∀ i ∈ T, ∀ j ∈ T, i ≠ j → ¬ R i j) → T.card ≤ A) :
    ∃ T : Finset X, T ⊆ S ∧ T.card ≤ 4*A*k ∧ ∀ j ∈ S, ∃ i ∈ T, R i j := by
  obtain ⟨T,sub,tc,dom⟩ := dominationSharp R h S A k size pack
  exact ⟨T,sub,tc.trans (Nat.mul_le_mul_right k (by omega)),dom⟩

end ObjectiveTransport.Triple
