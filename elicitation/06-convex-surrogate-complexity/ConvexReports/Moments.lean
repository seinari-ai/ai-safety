import ConvexReports.Ranking

/-!
# Interactions of binary relevance vectors

The weighted containment moments include E[1{T ⊆ Y}/|Y|] for nonempty T.
The full transform is invertible. Restricting the order set keeps it onto.
A prefix contributes an explicit sum of binomial coefficients in the number
of hits so far. Neither independence of relevances nor uniqueness of a best
permutation is assumed.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Chain

variable {X I : Type*} [DecidableEq X] [Fintype X] {P : I → Vector (Finset X)}
    {J : Finset ℕ} {w u : ℕ → ℝ}

def weight (u : ℕ → ℝ) : Vector (Finset X) →ₗ[ℝ] Vector (Finset X) :=
  LinearMap.pi fun s => u #sᶜ • LinearMap.proj sᶜ

def contain (u : ℕ → ℝ) : Vector (Finset X) →ₗ[ℝ] Vector (Finset X) :=
  LinearMap.pi fun s => ∑ t ∈ sᶜ.powerset, (LinearMap.proj t).comp (weight u)

theorem contain_apply (s : Finset X) (p : Vector (Finset X)) :
    contain u p s = zeta (weight u p) sᶜ := by
  simp [contain,zeta,LinearMap.sum_apply]

theorem contain_onto (hu : ∀ k, u k ≠ 0) : Function.Surjective (contain (X := X) u) := by
  apply LinearMap.surjective_of_injective
  intro p q he
  have h : weight u p = weight u q := by
    apply zeta_inj
    ext s
    simpa only [contain_apply,compl_compl] using congrFun he sᶜ
  ext s
  apply mul_left_cancel₀ (hu #s)
  simpa [weight] using congrFun h sᶜ

theorem contain_level (u : ℕ → ℝ) : level (contain (X := X) u (fun _ => 1)) := by
  simp_rw [show contain (X := X) u (fun _ => 1) = fun s =>
    zeta (weight u (fun _ => 1)) sᶜ from funext fun s => contain_apply s _]
  rw [compl_level,zeta_level]
  intro s t he
  simp [weight,card_compl,he]

/-- A single nonzero term in the transformed point mass. -/
theorem contain_atom (u : ℕ → ℝ) (s y : Finset X) :
    contain u (Pi.single y 1) s = if s ⊆ y then u #y else 0 := by
  rw [contain_apply]
  have hf (t : Finset X) : weight u (Pi.single y 1) t = if t = yᶜ then u #y else 0 := by
    by_cases ht : t = yᶜ
    · simp [weight,ht]
    have hn : tᶜ ≠ y := fun e => ht (by rw [← e,compl_compl])
    simp [weight,ht,hn]
  simp [zeta,hf,mem_powerset,compl_le_compl_iff_le]

/-- Select a set of orders. -/
def project (J : Finset ℕ) : Vector (Finset X) →ₗ[ℝ] Vector (Active X J) :=
  LinearMap.pi fun s => LinearMap.proj s.val

omit [DecidableEq X] [Fintype X] in
theorem project_onto : Function.Surjective (project (X := X) J) := by
  intro x
  refine ⟨fun s => fill J s x,?_⟩
  ext ⟨s,hs⟩
  simp [project,fill,hs]

def moments (J : Finset ℕ) (u : ℕ → ℝ) : Vector (Finset X) →ₗ[ℝ] Vector (Active X J) :=
  (project J).comp (contain u)

def binary (J : Finset ℕ) (u w : ℕ → ℝ) (a : Order X) := score (moments J u) w a

theorem binary_sharp (hw : ∀ k, w k ≠ 0) (hJ : ∀ j ∈ J, j ≤ Fintype.card X)
    (hu : ∀ k, u k ≠ 0) (hr : Rewards.Rich P (binary J u w)) :
    Exact P (fun i => Rewards.optimal (binary J u w) (P i)) (count (Fintype.card X) J) := by
  refine sharp hw hJ (T := moments J u) (project_onto.comp (contain_onto hu))
    (p := fun _ => 1) (fun _ => one_pos) (fun b c he => ?_) hr
  exact contain_level u b.val c.val (congrArg Subtype.val he)

/-- Score as a polynomial of the number of relevant items in the prefix. -/
def polynomial (J : Finset ℕ) (u : ℕ → ℝ) (y s : Finset X) : ℝ :=
  (∑ j ∈ J, ((#(s ∩ y)).choose j : ℝ)) * u #y

theorem features (J : Finset ℕ) (u : ℕ → ℝ) (y s : Finset X) :
    ∑ t ∈ s.powerset, fill J t (moments J u (Pi.single y 1)) = polynomial J u y s := by
  let A := (s ∩ y).powerset.filter fun t => #t ∈ J
  have he : A = s.powerset.filter (fun t => #t ∈ J ∧ t ⊆ y) := by
    ext t
    simp only [A,mem_filter,mem_powerset,Finset.subset_inter_iff]
    tauto
  have hc : #A = ∑ j ∈ J, (#(s ∩ y)).choose j := by
    unfold A
    rw [← sum_card_fiberwise_eq_card_filter _ J card]
    refine sum_congr rfl fun j _ => ?_
    rw [← card_powersetCard]
    congr 1
    ext t
    simp
  have ht (t : Finset X) : fill J t (moments J u (Pi.single y 1)) =
      if #t ∈ J ∧ t ⊆ y then u #y else 0 := by
    by_cases h : #t ∈ J
    · simp [fill,h,moments,project,contain_atom]
    simp [fill,h]
  simp_rw [ht]
  rw [← sum_filter,← he,sum_const,hc]
  simp [polynomial]

theorem binary_atom (a : Order X) (y : Finset X) :
    binary J u w a (Pi.single y 1) = walk (fun s => w #s * polynomial J u y s) ∅ a.val := by
  unfold binary
  rw [on_atom]
  simp_rw [features]

end ConvexReports.Chain
