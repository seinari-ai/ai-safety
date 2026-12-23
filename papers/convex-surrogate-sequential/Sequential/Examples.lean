import Sequential.Advantage

/-!
# Direct sums, shared parameters and unrestricted sequence reward tables

An additive sequence objective can share an arbitrary parameter space among
its stages. The dimension counts the joint rank, which need not add.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential

variable {Z A V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Z]

/-- Every stage can have its own linear reward table on the same signal. -/
def additive (R : Z → Scores V A) : Scores V (Z → A) := fun π => ∑ s, R s (π s)

theorem additive_tie (R : Z → Scores V A) (x : V) :
    Rewards.tied (additive R) x ↔ ∀ s, Rewards.tied (R s) x := by
  constructor
  · intro h s i j
    let π := fun t => if t = s then i else j
    have he := sub_eq_zero.mpr (h π (fun _ => j))
    simp only [additive,LinearMap.sum_apply,← Finset.sum_sub_distrib] at he
    rw [Finset.sum_eq_single s] at he
    · simpa [π,sub_eq_zero] using he
    · intro t _ ht; simp [π,ht]
    · simp
  · intro h π σ
    simp only [additive,LinearMap.sum_apply]
    exact Finset.sum_congr rfl fun s _ => h s _ _

variable [Fintype A] [FiniteDimensional ℝ V]

theorem additive_cost (R : Z → Scores V A) (a : A) :
    Cost (additive R) (finrank ℝ (LinearMap.pi (fun s => Rewards.diff (R s) a)).range) := by
  let T := LinearMap.pi (fun s => Rewards.diff (R s) a)
  have ht (x) : Rewards.tied (additive R) x ↔ T x = 0 := by
    rw [additive_tie,funext_iff]
    exact forall_congr' fun _ => (Rewards.zero_iff _ _).symm
  rw [← rank_from_kernel (fun _ => a) T ht]
  exact cost _ _

/-- Re-using identical unknown rewards at each step costs exactly one stage. -/
theorem shared (Z : Type) [Fintype Z] [Nonempty Z] (W : Scores V A) (a : A) :
    Cost (additive (fun _ : Z => W)) (rank W a) := by
  let R := fun _ : Z => W
  have ht (x) : Rewards.tied (additive R) x ↔ Rewards.diff W a x = 0 := by
    rw [additive_tie,Rewards.zero_iff]
    exact ⟨fun h => h (Classical.arbitrary Z),fun h _ => h⟩
  unfold rank
  rw [← rank_from_kernel (fun _ => a) _ ht]
  exact cost _ _

/-- Independent means each stage has its own free parameter block. No
independence of the training observations is needed. -/
def blockSum (Z : Type) [Fintype Z] (W : Scores V A) : Scores (Z → V) (Z → A) :=
  additive fun s a => (W a).comp (LinearMap.proj s)

theorem independent (Z : Type) [Fintype Z] (W : Scores V A) (a : A) :
    Cost (blockSum Z W) (Fintype.card Z * rank W a) := by
  let D := Rewards.diff W a
  let T : (Z → V) →ₗ[ℝ] (Z → D.range) := LinearMap.pi fun z =>
    D.rangeRestrict.comp (LinearMap.proj z)
  have ht (x) : Rewards.tied (blockSum Z W) x ↔ T x = 0 := by
    rw [blockSum,additive_tie]
    constructor
    · intro h
      exact funext fun s => Subtype.ext ((Rewards.zero_iff a (x s)).mpr (h s))
    · intro h s
      exact (Rewards.zero_iff a (x s)).mp (congrArg Subtype.val (congrFun h s))
  have hs : Function.Surjective T := by
    intro y
    choose x hx using fun s => (y s).property
    exact ⟨x,funext fun s => Subtype.ext (hx s)⟩
  have he := rank_from_kernel (fun _ => a) T ht
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi_fintype] at he
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  rw [← show rank (blockSum Z W) (fun _ => a) = Fintype.card Z * rank W a from he]
  exact cost _ _

/-- One free mean per action, with the common level removed. -/
theorem table_rank (a : A) : rank (LinearMap.proj : Scores (Vector A) A) a =
    Fintype.card A - 1 := by
  let R : Scores (Vector A) A := LinearMap.proj
  let T : Vector A →ₗ[ℝ] Vector (Others a) := LinearMap.pi fun i => R i.val - R a
  have ht (x) : Rewards.tied R x ↔ T x = 0 := by
    constructor
    · exact fun h => funext fun i => sub_eq_zero.mpr (h i.val a)
    · intro h
      have hi (i) : R i x = R a x := by
        by_cases he : i = a
        · rw [he]
        exact sub_eq_zero.mp (congrFun h (⟨i,he⟩ : Others a))
      exact fun i j => (hi i).trans (hi j).symm
  have hs : Function.Surjective T := by
    intro y
    refine ⟨fun i => if h : i ≠ a then y ⟨i,h⟩ else 0,funext fun i => ?_⟩
    simp [T,R,i.property]
  rw [rank_from_kernel a T ht,LinearMap.range_eq_top.mpr hs,finrank_top,others_dim]

/-- Three objectives on exactly the same H-token action set. -/
theorem horizons (H : ℕ) (hH : 0 < H) (a : A) :
    let R : Scores (Vector A) A := LinearMap.proj
    Cost (additive (fun _ : Fin H => R)) (Fintype.card A - 1) ∧
    Cost (blockSum (Fin H) R) (H * (Fintype.card A - 1)) ∧
    Cost (LinearMap.proj : Scores (Vector (Fin H → A)) (Fin H → A)) (Fintype.card A ^ H - 1) := by
  have : Nonempty (Fin H) := ⟨⟨0,hH⟩⟩
  refine ⟨?_,?_,?_⟩
  · rw [← table_rank a]; exact shared _ _ a
  · simpa [table_rank] using independent (Fin H) (LinearMap.proj : Scores (Vector A) A) a
  · simpa [table_rank,Fintype.card_fun] using cost (LinearMap.proj :
      Scores (Vector (Fin H → A)) (Fin H → A)) (fun _ => a)

end Sequential
