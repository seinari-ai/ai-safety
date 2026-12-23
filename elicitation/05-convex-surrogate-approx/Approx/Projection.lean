import Approx.Interior

/-! # Compressing one dimension by projection of the action hull

Translate the body by a point of small spread so that all outcome vectors
are on one side of a linear hyperplane. Project a mixture of actions to
its expectation restricted to this hyperplane. The sign determines which
height to choose in the last dimension. `Roof.certify` gives a strict conditional
calibration gap, including at the first drop.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Inball
open Rewards Targets Roof

variable {A Y : Type*} [Fintype A] [Fintype Y] {R : A → Vector Y →ₗ[ℝ] ℝ} {o : A} {ε : ℝ}

/-- A mixture becomes a linear form on the space of score vectors. -/
def evaluate (W : Submodule ℝ (Vector A)) : Vector A →ₗ[ℝ] Dual ℝ W :=
  (∑ i, (LinearMap.proj i).smulRight ((LinearMap.proj i).comp W.subtype))

theorem expected (W : Submodule ℝ (Vector A)) (w : Vector A) (v : W) :
    evaluate W w v = expect v.val w := by
  simp [evaluate,eval,LinearMap.sum_apply,mul_comm]

omit [Fintype Y] in
/-- Restricting to the kernel determines the mixture along each level set of `f`. -/
theorem project (W : Submodule ℝ (Vector A)) (f : Dual ℝ W) (hf : f ≠ 0)
    (B : Y → W) (hb : ∀ y, f (B y) ≤ 0) :
    ∃ (d : ℕ) (T : Vector A →ₗ[ℝ] Coord d) (h : Vector A →ₗ[ℝ] ℝ),
      aligned T h (fun y => (B y).val) ∧ d < finrank ℝ W := by
  obtain ⟨z,hz⟩ := LinearMap.surjective_of_ne_zero hf 1
  let e := (finBasis ℝ (Dual ℝ f.ker)).equivFun
  let T := e.toLinearMap.comp ((f.ker.subtype.dualMap).comp (evaluate W))
  refine ⟨_,T,-expect z.val,?_,?_⟩
  · intro w _ u _ ht hh y
    let x := B y - (f (B y)) • z
    have hx : x ∈ f.ker := by simp [x,LinearMap.mem_ker,hz]
    have he : f.ker.subtype.dualMap (evaluate W w) = f.ker.subtype.dualMap (evaluate W u) :=
      e.injective ht
    have hr : evaluate W w x = evaluate W u x := LinearMap.congr_fun he ⟨x,hx⟩
    change -expect z.val w ≤ -expect z.val u at hh
    have hz' := mul_le_mul_of_nonpos_left (neg_le_neg_iff.mp hh) (hb y)
    simp only [x,map_sub,map_smul,smul_eq_mul,expected] at hr
    linarith
  refine lt_of_eq_of_lt (Subspace.dual_finrank_eq (K := ℝ) (V := ↥f.ker)) ?_
  exact Submodule.finrank_lt (mt LinearMap.ker_eq_top.mp hf)

/-- Translating by the cut exchanges at most ε between any two scores. -/
theorem drop [Nonempty A] (hε : 0 ≤ ε) (hc : cut R o ε) : dim R hε < rank R o := by
  obtain ⟨v,hv,f,hf,he⟩ := hc
  let B (y : Y) := (diff R o).rangeRestrict (Pi.single y 1) - v
  have hb (y) : f (B y) ≤ 0 := by
    unfold B; rw [map_sub,sub_nonpos]
    exact he _ ⟨_,(Reject.point y).property,rfl⟩
  obtain ⟨d,T,h,ha,hd⟩ := project (V R o) f hf B hb
  refine lt_of_le_of_lt (minimal hε (certify ha ?_)) hd
  intro p a hw b
  have eq (j : A) : reward (fun y => (B y).val) p j = R j p.val - R o p.val - v.val j := by
    change (∑ y, p.val y * (R j (Pi.single y 1) - R o (Pi.single y 1) - v.val j)) = _
    simp only [mul_sub,sum_sub_distrib,sum_basis,← sum_mul,p.property.2,one_mul]
  have hh := hw b
  rw [eq,eq] at hh
  linarith [hv b a]

theorem smaller [Nonempty A] [Nonempty Y] (hε : 0 ≤ ε) (h : ¬ inside R o ε) :
    dim R hε < rank R o := drop hε (boundary hε h)

/-- The two polytope tests differ by at most a factor two in regret. -/
theorem sandwich [Nonempty A] [Nonempty Y] (hε : 0 ≤ ε) (o : A) (R : A → Vector Y →ₗ[ℝ] ℝ) :
    (inside R o (2*ε) → dim R hε = rank R o) ∧ (dim R hε = rank R o → inside R o ε) :=
  ⟨full hε,fun he => by_contra fun hn => (smaller hε hn).ne he⟩

end ConvexReports.Approx.Inball
