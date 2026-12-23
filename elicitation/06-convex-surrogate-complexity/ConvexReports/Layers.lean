import ConvexReports.Chain

/-!
# A layer contributes one fewer dimension than its cardinality

The zeta transform both preserves and reflects constancy by size. The kernel
of a ranking decision on free set features therefore consists exactly of one
constant per active order. The proof also works with missing orders.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports

namespace Rewards

variable {A B Y K : Type*} [Fintype Y] [Fintype B] [Fintype K]

/-- Transfer rank through any surjective feature map, given an explicit
kernel parametrization on features. -/
theorem kernel_rank {R : A → Vector Y →ₗ[ℝ] ℝ} {W : A → Vector B →ₗ[ℝ] ℝ}
    (a : A) (T : Vector Y →ₗ[ℝ] Vector B) (hT : Function.Surjective T)
    (hw : ∀ i x, R i x = W i (T x)) (U : Vector K →ₗ[ℝ] Vector B)
    (hu : Function.Injective U) (he : ∀ z, tied W z ↔ z ∈ U.range) :
    rank R a = Fintype.card B - Fintype.card K := by
  have hd : diff R a = (diff W a).comp T := by
    ext x j
    simp [diff,hw]
  have hk : (diff W a).ker = U.range := by
    ext x
    rw [LinearMap.mem_ker,zero_iff,he]
  unfold rank
  rw [hd,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hT)]
  have h := LinearMap.finrank_range_add_finrank_ker (diff W a)
  rw [hk,LinearMap.finrank_range_of_inj hu,finrank_pi,finrank_pi] at h
  exact (Nat.sub_eq_of_eq_add h.symm).symm

end Rewards

namespace Chain

variable {X : Type*} [DecidableEq X]

def zeta (v : Vector (Finset X)) (s : Finset X) : ℝ := ∑ t ∈ s.powerset, v t

omit [DecidableEq X] in
theorem by_size {v : Vector (Finset X)} (hv : level v) : ∃ a : ℕ → ℝ, ∀ s, v s = a #s := by
  let a (k : ℕ) := if h : ∃ s : Finset X, #s = k then v h.choose else 0
  refine ⟨a,fun s => ?_⟩
  have hs : ∃ t : Finset X, #t = #s := ⟨s,rfl⟩
  simp only [a,dif_pos hs]
  exact hv _ _ hs.choose_spec.symm

theorem zeta_level {v : Vector (Finset X)} : level (zeta v) ↔ level v := by
  constructor
  · intro h
    apply level_of_step
    intro s
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      intro i j hi hj
      have he := h (insert i s) (insert j s) (by rw [card_insert_of_notMem hi,
        card_insert_of_notMem hj])
      unfold zeta at he
      rw [sum_powerset_insert hi,sum_powerset_insert hj,add_right_inj] at he
      have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.refl s)
      rw [← add_sum_erase _ _ hs,← add_sum_erase _ (fun t => v (insert j t)) hs] at he
      refine add_right_cancel (b := ∑ t ∈ s.powerset.erase s, v (insert i t)) ?_
      refine he.trans (congrArg (v (insert j s) + ·) (sum_congr rfl ?_))
      intro t ht
      obtain ⟨hne,ht'⟩ := mem_erase.mp ht
      have hsub := mem_powerset.mp ht'
      exact ih t (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,hne⟩) j i
        (fun h' => hj (hsub h')) (fun h' => hi (hsub h'))
  · intro hv s t he
    obtain ⟨a,ha⟩ := by_size hv
    simp only [zeta,sum_powerset,ha,sum_powersetCard,he]

/-- Möbius inversion needs no coefficients for a zero test. -/
theorem zeta_inj : Function.Injective (zeta (X := X)) := by
  intro u v he
  ext s
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have h := congrFun he s
    have hs : s ∈ s.powerset := mem_powerset.mpr (Subset.refl s)
    unfold zeta at h
    rw [← add_sum_erase _ u hs,← add_sum_erase _ v hs] at h
    have ht : ∑ t ∈ s.powerset.erase s, u t = ∑ t ∈ s.powerset.erase s, v t := by
      refine sum_congr rfl fun t ht => ?_
      obtain ⟨hn,h'⟩ := mem_erase.mp ht
      exact ih _ (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp h',hn⟩)
    rw [ht] at h
    exact add_right_cancel h

variable [Fintype X]

theorem compl_level {v : Vector (Finset X)} : level (fun s => v sᶜ) ↔ level v := by
  constructor
  · intro h s t he
    simpa using h sᶜ tᶜ (by rw [card_compl,card_compl,he])
  exact fun h s t he => h _ _ (by rw [card_compl,card_compl,he])

omit [DecidableEq X] [Fintype X] in
/-- Relative weights may have either sign. -/
theorem rescale_level {v : Vector (Finset X)} {w : ℕ → ℝ} (hw : ∀ k, w k ≠ 0) :
    level (fun s => w #s * v s) ↔ level v := by
  constructor
  · intro h s t he
    have hu := h s t he
    dsimp only at hu
    rw [he] at hu
    exact mul_left_cancel₀ (hw _) hu
  exact fun h s t he => by dsimp only; rw [he,h _ _ he]

/-- A constant for each active feature layer. -/
def liftSize (κ : B → K) : Vector K →ₗ[ℝ] Vector B := LinearMap.pi fun b => LinearMap.proj (κ b)

theorem size_range (κ : B → K) (hκ : Function.Surjective κ) (x : Vector B) :
    x ∈ (liftSize κ).range ↔ ∀ b c, κ b = κ c → x b = x c := by
  constructor
  · rintro ⟨y,rfl⟩ b c h
    exact congrArg y h
  choose sec hsec using hκ
  exact fun h => ⟨x ∘ sec,funext fun b => h _ _ (hsec (κ b))⟩

theorem size_inj {κ : B → K} (hκ : Function.Surjective κ) : Function.Injective (liftSize κ) := by
  intro x y h
  ext k
  obtain ⟨b,rfl⟩ := hκ k
  exact congrFun h b

abbrev Active (X : Type*) (J : Finset ℕ) := {s : Finset X // #s ∈ J}

def index (J : Finset ℕ) (s : Active X J) : ↥J := ⟨#s.val,s.property⟩

variable {J : Finset ℕ}

omit [DecidableEq X] in
theorem index_onto (hJ : ∀ j ∈ J, j ≤ Fintype.card X) :
    Function.Surjective (index (X := X) J) := by
  rintro ⟨j,hj⟩
  obtain ⟨s,_,hs⟩ := exists_subset_card_eq (show j ≤ #(univ : Finset X) by
    rw [card_univ]; exact hJ _ hj)
  exact ⟨⟨s,by rwa [hs]⟩,Subtype.ext hs⟩

theorem active_card (X : Type*) [DecidableEq X] [Fintype X] (J : Finset ℕ) :
    Fintype.card (Active X J) = ∑ j ∈ J, (Fintype.card X).choose j := by
  rw [Fintype.card_subtype,← sum_card_fiberwise_eq_card_filter univ J card]
  exact sum_congr rfl fun j _ => (Fintype.card_subtype (α := Finset X) (fun s => #s = j)).symm.trans
    (Fintype.card_finset_len j)

/-- Insert zeroes in the missing layers. -/
def fill (J : Finset ℕ) (s : Finset X) : Vector (Active X J) →ₗ[ℝ] ℝ :=
  if h : #s ∈ J then LinearMap.proj ⟨s,h⟩ else 0

omit [Fintype X] [DecidableEq X] in
theorem fill_level (x : Vector (Active X J)) :
    level (fun s => fill J s x) ↔ ∀ b c, index J b = index J c → x b = x c := by
  constructor
  · rintro h ⟨b,hb⟩ ⟨c,hc⟩ he
    simpa [fill,hb,hc] using h b c (congrArg Subtype.val he)
  intro h s t he
  by_cases hs : #s ∈ J
  · have ht : #t ∈ J := he ▸ hs
    simpa only [fill,dif_pos hs,dif_pos ht,LinearMap.proj_apply] using
      h ⟨s,hs⟩ ⟨t,ht⟩ (Subtype.ext he)
  have ht : #t ∉ J := he ▸ hs
  simp [fill,hs,ht]

end Chain
end ConvexReports
