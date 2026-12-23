import Sequential.MDP

/-!
# The exact Bellman quotient

One advantage against a fixed baseline for each other action at each live
node. Deviations at a node keep the complete past policy, then revert to the
baseline. This isolates even nodes missed by the baseline itself.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential

variable {Z A B V : Type} [Fintype Z] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A linear statistic whose zero set is exactly the common tie locus. -/
theorem rank_from_kernel [FiniteDimensional ℝ V] [Fintype A] [AddCommGroup B] [Module ℝ B]
    {W : Scores V A} (a : A) (T : V →ₗ[ℝ] B)
    (ht : ∀ x, Rewards.tied W x ↔ T x = 0) : rank W a = finrank ℝ T.range := by
  have hk : (Rewards.diff W a).ker = T.ker := by
    ext x
    rw [LinearMap.mem_ker,LinearMap.mem_ker,Rewards.zero_iff,ht]
  have h := (Rewards.diff W a).finrank_range_add_finrank_ker
  rw [hk] at h
  exact Nat.add_right_cancel (h.trans T.finrank_range_add_finrank_ker.symm)

namespace MDP

variable (M : MDP Z A)

def baseline (a : A) (_ : Z) := a

/-- The tie directions are exactly potential changes on live nodes. -/
theorem tied_iff (a : A) (r : Vector (Z × A)) : Rewards.tied M.reward r ↔
    ∀ s, M.live s → ∀ b, M.q r (M.value (baseline a) r) s b = M.value (baseline a) r s := by
  let v := M.value (baseline a) r
  let B := ∑ s, M.start s * v s
  have base (s : Z) : M.q r v s a = v s := M.evaluate (baseline a) r s
  have he : M.reward (baseline a) r = B := by
    rw [M.telescope r v]
    exact add_eq_left.mpr (Finset.sum_eq_zero fun s _ => by rw [M.evaluate,sub_self,mul_zero])
  constructor
  · intro ht
    refine by_depth M.depth (P := fun s => M.live s → ∀ b, M.q r v s b = v s) ?_
    intro s ih hs b
    obtain ⟨π,hπ⟩ := hs
    let σ (t : Z) := if M.depth t < M.depth s then π t else if t = s then b else a
    have occ : 0 < M.occ σ s := hπ.trans_eq (M.past π σ s (fun t h => by simp [σ,h]))
    have hσ := ht σ (baseline a)
    rw [he,M.telescope r v] at hσ
    have hh : ∑ t, M.occ σ t * (M.q r v t (σ t) - v t) = 0 := add_eq_left.mp hσ
    rw [Finset.sum_eq_single s] at hh
    · have h := sub_eq_zero.mp ((mul_eq_zero.mp hh).resolve_left occ.ne')
      simpa [σ] using h
    · intro t _ hts
      rcases (M.nonneg σ t).eq_or_lt with ho|ho
      · rw [← ho,zero_mul]
      by_cases h : M.depth t < M.depth s
      · rw [ih t h ⟨σ,ho⟩,sub_self,mul_zero]
      simp [σ,h,hts,base]
    · simp
  · intro h
    have hall (π : Z → A) : M.reward π r = B := by
      rw [M.telescope r v]
      refine add_eq_left.mpr (Finset.sum_eq_zero fun s _ => ?_)
      rcases (M.nonneg π s).eq_or_lt with he'|he'
      · rw [← he',zero_mul]
      rw [show M.q r v s (π s) = v s from h s ⟨π,he'⟩ _,sub_self,mul_zero]
    exact fun i j => (hall i).trans (hall j).symm

def advantage (a : A) : Vector (Z × A) →ₗ[ℝ] Vector (M.Active × Others a) :=
  let v := M.value (baseline a)
  LinearMap.pi fun p => LinearMap.proj (p.1.val,p.2.val) +
    (∑ t, M.move p.1.val p.2.val t • ((LinearMap.proj t).comp v)) -
    (LinearMap.proj p.1.val).comp v

theorem advantage_apply (a : A) (r : Vector (Z × A)) (s : M.Active) (b : Others a) :
    M.advantage a r (s,b) =
      M.q r (M.value (baseline a) r) s.val b.val - M.value (baseline a) r s.val := by
  simp [advantage,q,LinearMap.sum_apply]

theorem ker (a : A) (r : Vector (Z × A)) : Rewards.tied M.reward r ↔ M.advantage a r = 0 := by
  rw [M.tied_iff a]
  constructor
  · intro h
    ext ⟨s,b⟩
    rw [M.advantage_apply,h _ s.property,sub_self]; rfl
  · intro h s hs b
    by_cases hb : b = a
    · subst b; exact M.evaluate (baseline a) r s
    have he := congrFun h ((⟨s,hs⟩ : M.Active),(⟨b,hb⟩ : Others a))
    rw [M.advantage_apply,Pi.zero_apply,sub_eq_zero] at he
    exact he

/-- Any desired advantage table is realized by zeroing baseline rewards and
writing the other entries directly. -/
theorem onto (a : A) : Function.Surjective (M.advantage a) := by
  intro z
  let r := fun p : Z × A => if h : M.live p.1 ∧ p.2 ≠ a then z (⟨p.1,h.1⟩,⟨p.2,h.2⟩) else 0
  have he : M.value (baseline a) r = 0 := by
    unfold value
    rw [LinearMap.comp_apply]
    have ht : (LinearMap.pi fun s => (LinearMap.proj (s,baseline a s) :
        Vector (Z × A) →ₗ[ℝ] ℝ)) r = 0 := by ext; simp [r,baseline]
    rw [ht,map_zero]
  refine ⟨r,?_⟩
  ext ⟨s,b⟩
  rw [M.advantage_apply,he]
  simp [q,r,s.property,b.property]

variable [Fintype A]

theorem dimension (a : A) : rank M.reward (baseline a) =
    Fintype.card M.Active * (Fintype.card A - 1) := by
  rw [rank_from_kernel _ _ (M.ker a),LinearMap.range_eq_top.mpr (M.onto a),
    finrank_top,finrank_pi,Fintype.card_prod]
  rw [show Fintype.card (Others a) = Fintype.card A - 1 from by
    simp [Others]]

theorem cost (a : A) : Cost M.reward (Fintype.card M.Active * (Fintype.card A - 1)) := by
  rw [← M.dimension a]
  exact Sequential.cost _ _

theorem all_live (a : A) (h : ∀ s, M.live s) :
    Cost M.reward (Fintype.card Z * (Fintype.card A - 1)) := by
  have he : Fintype.card M.Active = Fintype.card Z := Fintype.card_congr
    (⟨Subtype.val,fun s => ⟨s,h s⟩,fun _ => rfl,fun _ => rfl⟩ : M.Active ≃ Z)
  rw [← he]
  exact M.cost a

/-- For structured rewards the exact cost is the image rank, so sharing
parameters across states or time can strictly reduce the tabular answer. -/
theorem features [FiniteDimensional ℝ V] (a : A) (T : V →ₗ[ℝ] Vector (Z × A)) :
    Cost (fun π => (M.reward π).comp T) (finrank ℝ ((M.advantage a).comp T).range) := by
  let W : Scores V (Z → A) := fun π => (M.reward π).comp T
  have h (x : V) : Rewards.tied W x ↔ ((M.advantage a).comp T) x = 0 := M.ker a (T x)
  rw [← rank_from_kernel (baseline a) _ h]
  exact Sequential.cost W _

end MDP
end Sequential
