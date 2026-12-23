import ConvexReports.Feedback
import ConvexReports.Layers

/-!
# Preference winners on a comparison graph

For weighted net wins the exact dimension is the number of vertices minus
the number of connected components, including isolated vertices. On a
complete graph with a uniform query design this is the Borda winner.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Paired

variable {X B : Type*} [Fintype X] [Fintype B] (u v : B → X)

/-- Identify endpoints of each question. The quotient takes the equivalence
closure, so edge orientation does not change the number. -/
def edge (i j : X) := ∃ b, i = u b ∧ j = v b

abbrev Parts := Quot (edge u v)

instance parts_finite : Fintype (Parts u v) := Fintype.ofSurjective _ Quot.mk_surjective

def flow : Vector B →ₗ[ℝ] Vector X :=
  ∑ b, (LinearMap.proj b : Vector B →ₗ[ℝ] ℝ).smulRight (Pi.single (u b) 1 - Pi.single (v b) 1)

def net (i : X) : Vector B →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (flow u v)

omit [Fintype X] in
theorem net_apply (i : X) (x : Vector B) :
    net u v i x = ∑ b, x b * ((if u b = i then 1 else 0) - (if v b = i then 1 else 0)) := by
  simp [net,flow,Finset.sum_apply,Pi.single_apply,eq_comm]

theorem total (x : Vector B) : ∑ i, net u v i x = 0 := by
  simp_rw [net_apply]
  rw [sum_comm]
  simp [mul_sub,sum_sub_distrib]

theorem net_ker (a : X) : (Rewards.diff (net u v) a).ker = (flow u v).ker := by
  have : Nonempty X := ⟨a⟩
  ext x
  rw [LinearMap.mem_ker,Rewards.zero_iff,LinearMap.mem_ker]
  constructor
  · intro h
    have ht := total u v x
    simp_rw [fun i => h i a,sum_const,card_univ,nsmul_eq_mul] at ht
    have hz := (mul_eq_zero.mp ht).resolve_left (by positivity)
    exact funext fun i => (h i a).trans hz
  intro h i j
  change flow u v x i = flow u v x j
  rw [h]; rfl

def dual (X : Type*) [Fintype X] : Vector X →ₗ[ℝ] Dual ℝ (Vector X) :=
  ∑ i, (LinearMap.proj i : Vector X →ₗ[ℝ] ℝ).smulRight (LinearMap.proj i)

theorem dual_apply (x p : Vector X) : dual X x p = ∑ i, x i * p i := by
  simp [dual,LinearMap.sum_apply]

theorem onto : Function.Surjective (dual X) := by
  intro f
  refine ⟨fun i => f (Pi.single i 1),?_⟩
  apply LinearMap.ext; intro p
  rw [dual_apply]
  simpa only [mul_comm] using sum_basis p f

theorem gradient (x : Vector X) (b : B) :
    (flow u v).dualMap (dual X x) (Pi.single b 1) = x (u b) - x (v b) := by
  rw [LinearMap.dualMap_apply,dual_apply]
  have h : flow u v (Pi.single b 1) = Pi.single (u b) 1 - Pi.single (v b) 1 := by
    simp only [flow,LinearMap.sum_apply,LinearMap.smulRight_apply,LinearMap.proj_apply]
    rw [Fintype.sum_eq_single b]
    · simp
    intro j hj; rw [Pi.single_eq_of_ne hj,zero_smul]
  rw [h]
  simp [Pi.single_apply,mul_sub,sum_sub_distrib]

theorem gradient_ker : ((flow u v).dualMap.comp (dual X)).ker =
    (Chain.liftSize (Quot.mk (edge u v))).range := by
  ext x
  rw [LinearMap.mem_ker,LinearMap.comp_apply]
  constructor
  · intro h
    have desc (i j : X) (he : edge u v i j) : x i = x j := by
      obtain ⟨b,rfl,rfl⟩ := he
      rw [← sub_eq_zero,← gradient,h]; rfl
    exact ⟨Quot.lift x desc,rfl⟩
  · rintro ⟨z,rfl⟩
    apply LinearMap.ext; intro p
    rw [← sum_basis]
    refine sum_eq_zero fun b _ => ?_
    rw [gradient]
    have h : Quot.mk (edge u v) (u b) = Quot.mk (edge u v) (v b) :=
      Quot.sound ⟨b,rfl,rfl⟩
    simp [Chain.liftSize,h]

/-- Linear dependence comes exactly from one offset per component. -/
theorem net_rank (a : X) : Rewards.rank (net u v) a = Fintype.card X - Fintype.card (Parts u v) := by
  have hk := LinearMap.finrank_range_add_finrank_ker ((flow u v).dualMap.comp (dual X))
  rw [LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr onto),
    gradient_ker,LinearMap.finrank_range_dualMap_eq_finrank_range,
    LinearMap.finrank_range_of_inj (Chain.size_inj Quot.mk_surjective),
    finrank_pi,finrank_pi] at hk
  have hd := LinearMap.finrank_range_add_finrank_ker (Rewards.diff (net u v) a)
  rw [net_ker] at hd
  have hf := LinearMap.finrank_range_add_finrank_ker (flow u v)
  unfold Rewards.rank
  unfold Parts
  omega

/-- Arbitrary positive edge masses, each restricted to an arbitrarily small
neighborhood of fair preference. -/
theorem choice [Nonempty B] (a : X) {m ρ : Vector B} (hp : ∀ b, 0 < ρ b) (hm : ∀ b, ρ b ≤ m b) :
    Exact (fun x : Feedback.Box ρ => Feedback.law m x.val)
      (fun x => Rewards.optimal (net u v) x.val) (Fintype.card X - Fintype.card (Parts u v)) := by
  rw [← net_rank u v a]
  exact Feedback.fixed a _ hp hm

end ConvexReports.Paired
