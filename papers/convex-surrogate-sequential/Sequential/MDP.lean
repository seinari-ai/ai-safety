import Sequential.Horizon

/-!
# Known acyclic dynamics, unrestricted state-action rewards

Start mass need not be normalized. Missing transition mass means termination.
Each decision node can have several predecessors; reachability is from the
specified start under some policy. No full-support exploration is assumed.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential

variable {Z A : Type} [Fintype Z]

/-- An induction principle for any acyclic order exhibited by a depth. -/
theorem by_depth {T : Type} (d : T → ℕ) {P : T → Prop}
    (step : ∀ s, (∀ t, d t < d s → P t) → P s) (s : T) : P s := by
  suffices h : ∀ n, ∀ t, d t = n → P t from h _ s rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih => exact fun t he => step t fun u hu => ih (d u) (hu.trans_eq he) u rfl

private theorem fixed (d : Z → ℕ) (f : Vector Z → Vector Z)
    (h : ∀ s x y, (∀ z, d z < d s → x z = y z) → f x s = f y s) :
    ∃ x, ∀ s, x s = f x s := by
  let n := ∑ s, (d s + 1)
  have hn (s : Z) : d s < n := (Nat.lt_succ_self _).trans_le
    (Finset.single_le_sum (f := fun t => d t + 1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ s))
  have aux (k : ℕ) : ∀ s, d s < k → (f^[k] 0) s = f (f^[k] 0) s := by
    induction k with
    | zero => exact fun s hs => False.elim (Nat.not_lt_zero _ hs)
    | succ k ih =>
      intro s hs
      rw [Function.iterate_succ_apply']
      exact h s _ _ fun z hz => ih z (by omega)
  exact ⟨_,fun s => aux n s (hn s)⟩

structure MDP (Z A : Type) [Fintype Z] where
  depth : Z → ℕ
  start : Vector Z
  move : Z → A → Z → ℝ
  initial : ∀ s, 0 ≤ start s
  positive : ∀ s a t, 0 ≤ move s a t
  budget : ∀ s a, ∑ t, move s a t ≤ 1
  later : ∀ s a t, move s a t ≠ 0 → depth s < depth t

namespace MDP

variable (M : MDP Z A)

private theorem occupancy_exists (π : Z → A) :
    ∃ μ : Vector Z, ∀ s, μ s = M.start s + ∑ t, μ t * M.move t (π t) s := by
  apply fixed M.depth (fun μ s => M.start s + ∑ t, μ t * M.move t (π t) s)
  intro s x y h
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : M.move t (π t) s = 0
  · rw [he,mul_zero,mul_zero]
  rw [h t (M.later _ _ _ he)]

def occ (π : Z → A) := (M.occupancy_exists π).choose

theorem flow (π : Z → A) (s : Z) :
    M.occ π s = M.start s + ∑ t, M.occ π t * M.move t (π t) s :=
  (M.occupancy_exists π).choose_spec s

theorem nonneg (π : Z → A) : ∀ s, 0 ≤ M.occ π s := by
  refine by_depth M.depth (P := fun s => 0 ≤ M.occ π s) ?_
  intro s ih
  rw [M.flow]
  refine add_nonneg (M.initial s) (Finset.sum_nonneg fun t _ => ?_)
  by_cases he : M.move t (π t) s = 0
  · simp [he]
  exact mul_nonneg (ih t (M.later _ _ _ he)) (M.positive _ _ _)

def live (s : Z) := ∃ π, 0 < M.occ π s

abbrev Active := {s : Z // M.live s}

/-- Later policy choices cannot influence earlier occupancies. -/
theorem past (π σ : Z → A) : ∀ s,
    (∀ t, M.depth t < M.depth s → π t = σ t) → M.occ π s = M.occ σ s := by
  refine by_depth M.depth (P := fun s => (∀ t, M.depth t < M.depth s → π t = σ t) →
    M.occ π s = M.occ σ s) ?_
  intro s ih h
  rw [M.flow π s,M.flow σ s]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : M.depth t < M.depth s
  · rw [h t ht,ih t ht (fun z hz => h z (hz.trans ht))]
  rw [show M.move t (π t) s = 0 from by_contra fun e => ht (M.later _ _ _ e),
      show M.move t (σ t) s = 0 from by_contra fun e => ht (M.later _ _ _ e),mul_zero,mul_zero]

def reward : (Z → A) → Vector (Z × A) →ₗ[ℝ] ℝ := fun π =>
  ∑ s, M.occ π s • (LinearMap.proj (s,π s) : Vector (Z × A) →ₗ[ℝ] ℝ)

theorem reward_apply (π : Z → A) (r : Vector (Z × A)) :
    M.reward π r = ∑ s, M.occ π s * r (s,π s) := by simp [reward,LinearMap.sum_apply]

def q (r : Vector (Z × A)) (v : Vector Z) (s : Z) (a : A) :=
  r (s,a) + ∑ t, M.move s a t * v t

/-- Potential cancellation for every policy, including policies that never
visit most of the nodes. -/
theorem telescope (r : Vector (Z × A)) (v : Vector Z) (π : Z → A) :
    M.reward π r = (∑ s, M.start s * v s) + ∑ s, M.occ π s * (M.q r v s (π s) - v s) := by
  have h : ∑ s, M.occ π s * v s = (∑ s, M.start s * v s) +
      ∑ s, M.occ π s * (∑ t, M.move s (π s) t * v t) := by
    calc
      _ = ∑ s, (M.start s + ∑ t, M.occ π t * M.move t (π t) s) * v s :=
        Finset.sum_congr rfl fun s _ => congrArg (· * v s) (M.flow π s)
      _ = _ := by
        simp only [add_mul,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum,mul_assoc]
        rw [Finset.sum_comm (f := fun s t => M.occ π t * (M.move t (π t) s * v s))]
  simp only [reward_apply,q,mul_sub,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  linarith

/-- Reverse temporal order, also on a DAG with edges that skip layers. -/
def back (s : Z) := (∑ t, M.depth t) - M.depth s

theorem earlier {s t : Z} {a : A} (he : M.move s a t ≠ 0) : M.back t < M.back s := by
  unfold back
  have h := M.later _ _ _ he
  have ht := Finset.single_le_sum (f := M.depth) (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
  omega

theorem q_past (r : Vector (Z × A)) (s : Z) (x y : Vector Z)
    (h : ∀ t, M.back t < M.back s → x t = y t) (a : A) : M.q r x s a = M.q r y s a := by
  unfold q
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  by_cases he : M.move s a t = 0
  · simp [he]
  rw [h t (M.earlier he)]

/-- Policy evaluation is an invertible triangular linear system. -/
def shift (π : Z → A) : Vector Z →ₗ[ℝ] Vector Z := LinearMap.pi fun s =>
  LinearMap.proj s - ∑ t, M.move s (π s) t • (LinearMap.proj t : Vector Z →ₗ[ℝ] ℝ)

theorem shift_bijective (π : Z → A) : Function.Bijective (M.shift π) := by
  have hi : Function.Injective (M.shift π) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have h (s : Z) : v s = ∑ t, M.move s (π s) t * v t := by
      simpa [shift,LinearMap.sum_apply,sub_eq_zero] using congrFun hv s
    ext s
    refine by_depth M.back (P := fun t => v t = 0) ?_ s
    intro t ih
    rw [h]
    apply Finset.sum_eq_zero
    intro w _
    by_cases he : M.move t (π t) w = 0
    · simp [he]
    rw [ih w (M.earlier he),mul_zero]
  exact ⟨hi,LinearMap.injective_iff_surjective.mp hi⟩

def value (π : Z → A) : Vector (Z × A) →ₗ[ℝ] Vector Z :=
  (LinearEquiv.ofBijective _ (M.shift_bijective π)).symm.toLinearMap.comp
    (LinearMap.pi fun s => LinearMap.proj (s,π s))

theorem evaluate (π : Z → A) (r : Vector (Z × A)) (s : Z) :
    M.q r (M.value π r) s (π s) = M.value π r s := by
  let e := LinearEquiv.ofBijective _ (M.shift_bijective π)
  have h : M.shift π (M.value π r) = fun t => r (t,π t) := e.apply_symm_apply _
  have hh : M.value π r s - ∑ t, M.move s (π s) t * M.value π r t = r (s,π s) := by
    simpa [shift,LinearMap.sum_apply] using congrFun h s
  unfold q
  linarith

variable [Fintype A] [Nonempty A]

/-- Existence of the optimal value and a maximizing contingent policy. -/
theorem bellman (r : Vector (Z × A)) : ∃ v : Vector Z, ∃ π : Z → A,
    (∀ s a, M.q r v s a ≤ v s) ∧ (∀ s, M.q r v s (π s) = v s) ∧
    ∀ σ, σ ∈ Rewards.optimal M.reward r ↔ ∀ s, 0 < M.occ σ s → M.q r v s (σ s) = v s := by
  choose f _ hf using fun (v : Vector Z) (s : Z) =>
    Finset.univ.exists_max_image (M.q r v s) Finset.univ_nonempty
  have hc (s) (x y : Vector Z) (h : ∀ z, M.back z < M.back s → x z = y z) :
      M.q r x s (f x s) = M.q r y s (f y s) := by
    apply le_antisymm
    · rw [M.q_past r s x y h]; exact hf _ _ _ (Finset.mem_univ _)
    · rw [← M.q_past r s x y h]; exact hf _ _ _ (Finset.mem_univ _)
  obtain ⟨v,hv⟩ := fixed M.back (fun x s => M.q r x s (f x s)) hc
  have hmax (s a) : M.q r v s a ≤ v s := (hf v s a (Finset.mem_univ _)).trans_eq (hv s).symm
  let B := ∑ s, M.start s * v s
  have tight (σ : Z → A) : B - M.reward σ r =
      ∑ s, M.occ σ s * (v s - M.q r v s (σ s)) := by
    rw [M.telescope r v σ]
    change B - (B + _) = _
    simp [← Finset.sum_neg_distrib,← mul_neg]
  have pos (σ : Z → A) (s) : 0 ≤ M.occ σ s * (v s - M.q r v s (σ s)) :=
    mul_nonneg (M.nonneg σ s) (sub_nonneg.mpr (hmax s _))
  have bound (σ) : M.reward σ r ≤ B := sub_nonneg.mp ((tight σ).symm ▸
    Finset.sum_nonneg fun s _ => pos σ s)
  have best : M.reward (f v) r = B := by
    have he := tight (f v)
    rw [Finset.sum_eq_zero (fun s _ => by rw [← hv s,sub_self,mul_zero])] at he
    exact (sub_eq_zero.mp he).symm
  refine ⟨v,f v,hmax,fun s => (hv s).symm,fun σ => ?_⟩
  constructor
  · intro h s hs
    have he : B - M.reward σ r = 0 := sub_eq_zero.mpr (le_antisymm
      (best ▸ (show M.reward (f v) r ≤ M.reward σ r from h _)) (bound σ))
    rw [tight] at he
    have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => pos σ t)).mp he s (Finset.mem_univ _)
    exact (sub_eq_zero.mp (mul_eq_zero.mp hz |>.resolve_left hs.ne')).symm
  · intro h τ
    refine (bound τ).trans (sub_nonpos.mp ?_)
    rw [tight]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro s _
    rcases (M.nonneg σ s).eq_or_lt with he|he
    · rw [← he,zero_mul]
    rw [h _ he,sub_self,mul_zero]

end MDP
end Sequential
