import Unlearning.Envelope

/-! From actual mixed questions to the residual count bound. The private space
is arbitrary. We track a containing affine fiber on any set of successes, so
we never need to choose coordinates for a kernel or enumerate its solutions. -/
noncomputable section
namespace Unlearning.Envelope
open Finset Module LinearMap
open scoped Classical

variable {X A K Y : Type} [Field K] [AddCommGroup X] [Module K X]
  [AddCommGroup A] [Module K A]

/-- Every node asks one scalar linear question on the original pair `(x,a)`.
`F` specifies the utility forms on `x`. A free question has zero private part. -/
inductive Mixed (A Y : Type) [AddCommGroup A] [Module K A]
    (F : Set (X →ₗ[K] K)) : ℕ → ℕ → Type
  | guess {m} (y : Y) (a : A) : Mixed A Y F 0 m
  | ask {n m} (u : Bool) (f : X →ₗ[K] K) (g : A →ₗ[K] K)
      (ok : u = false → f ∈ F ∧ g = 0) (k : K → Mixed A Y F n m) :
      Mixed A Y F (n+1) (m+u.toNat)

namespace Mixed
variable {n m : ℕ} {F : Set (X →ₗ[K] K)}

def run : {n m : ℕ} → Mixed A Y F n m → X × A → Y × A
  | _, _, .guess y a, _ => (y,a)
  | _, _, .ask _ f g _ k, z => (k (f z.1 + g z.2)).run z

def forms (S : Set (X →ₗ[K] K)) : Set (X → K) := {h | ∃ f ∈ S, ⇑f = h}

variable [Fintype K] [FiniteDimensional K A] (H : X → Y)
local notation "R" => Tree X K Y H (forms F) (forms Set.univ)

private theorem partition {Z I : Type} [Fintype I] (S : Finset Z) (f : Z → I) :
    S.card = ∑ i, (S.filter fun z => f z = i).card := by
  simpa using (sum_fiberwise S f (fun _ => 1 : Z → ℕ)).symm

/-- The `x`-dependent center is `L x + b`. At a pivot we translate along
`w ∈ V` with `g w = 1` to put the center on the child's hyperplane. -/
theorem eliminate (p : Mixed A Y F n m) (D : Finset X) (S : Finset (X × A))
    (V : Submodule K A) (L : X →ₗ[K] A) (b : A)
    (ok : ∀ z ∈ S, z.1 ∈ D ∧ z.2 - (L z.1 + b) ∈ V ∧ p.run z = (H z.1, z.2)) :
    ∃ t : R n m (finrank K V), S.card ≤ t.score D := by
  induction p generalizing D S V L b with
  | guess y a =>
    refine ⟨.guess y, card_le_card_of_injOn Prod.fst ?_ ?_⟩
    · intro z hz
      exact mem_filter.mpr ⟨(ok z hz).1, (congrArg Prod.fst (ok z hz).2.2).symm⟩
    · intro z hz w hw eq
      exact Prod.ext eq ((congrArg Prod.snd (ok z hz).2.2).symm.trans
        (congrArg Prod.snd (ok w hw).2.2))
  | @ask n m u f g cost k ih =>
    let h := f + g.comp L
    by_cases hv : ∀ a ∈ V, g a = 0
    · have legal : ⇑h ∈ (if u then forms (Set.univ : Set (X →ₗ[K] K)) else forms F) := by
        cases u
        · obtain ⟨hf,hg⟩ := cost rfl
          exact ⟨f, hf, by simp [h, hg]⟩
        · exact ⟨h, Set.mem_univ _, rfl⟩
      have branch (i : K) := ih (i + g b) (D.filter fun x => h x = i)
        (S.filter fun z => h z.1 = i) V L b (by
          intro z hz
          obtain ⟨hz,hi⟩ := mem_filter.mp hz
          obtain ⟨hd,ha,hit⟩ := ok z hz
          have e := hv _ ha
          rw [map_sub, map_add, sub_eq_zero] at e
          have reply : f z.1 + g z.2 = i + g b := by
            rw [e, ← add_assoc, ← hi]; rfl
          rw [run, reply] at hit
          exact ⟨mem_filter.mpr ⟨hd,hi⟩, ha, hit⟩)
      choose t ht using branch
      refine ⟨.test u h legal t, ?_⟩
      rw [partition S (fun z => h z.1), Tree.score]
      exact sum_le_sum fun i _ => ht i
    · push Not at hv
      obtain ⟨a,ha,ne⟩ := hv
      have hu : u = true := by
        cases u
        · exact (ne (by rw [(cost rfl).2]; rfl)).elim
        · rfl
      subst u
      let w := (g a)⁻¹ • a
      have hw : w ∈ V := V.smul_mem _ ha
      have gw : g w = 1 := by simp [w, ne]
      have full : V.map g = ⊤ := by
        refine top_unique fun i _ => ⟨i • w, V.smul_mem _ hw, ?_⟩
        simp [gw]
      have dim := rank_split g V
      rw [full, finrank_top, finrank_self, add_comm] at dim
      let reply (z : X × A) := f z.1 + g z.2
      have branch (i : K) := ih i D (S.filter fun z => reply z = i) (V ⊓ g.ker)
        (L - h.smulRight w) (b + (i - g b) • w) (by
          intro z hz
          obtain ⟨hz,hi⟩ := mem_filter.mp hz
          obtain ⟨hd,ha',hit⟩ := ok z hz
          unfold reply at hi
          rw [run, hi] at hit
          refine ⟨hd, ⟨?_, ?_⟩, hit⟩
          · rw [LinearMap.sub_apply, smulRight_apply, show z.2 - (L z.1 - h z.1 • w +
                (b + (i - g b) • w)) = z.2 - (L z.1 + b) + h z.1 • w - (i - g b) • w by abel]
            exact V.sub_mem (V.add_mem ha' (V.smul_mem _ hw)) (V.smul_mem _ hw)
          · apply LinearMap.mem_ker.mpr
            simp only [LinearMap.sub_apply, smulRight_apply, map_sub, map_add, map_smul,
              gw, smul_eq_mul, mul_one, h, LinearMap.add_apply, comp_apply, ← hi]
            ring)
      choose t ht using branch
      rw [← dim]
      refine ⟨.pivot t, ?_⟩
      rw [partition S reply, Tree.score]
      exact sum_le_sum fun i _ => ht i

/-- Actual correct joint guesses on a full product, bounded by a tree with
zero private dimension and both budgets reduced. `D` can be nonlinear. -/
theorem product [Fintype A] (p : Mixed A Y F n m) (D : Finset X) :
    let r := Tree.rank n m (finrank K A)
    ∃ t : R (n-r) (m-r) 0,
      ((D ×ˢ (univ : Finset A)).filter fun z => p.run z = (H z.1,z.2)).card ≤
        Fintype.card K ^ r * t.score D := by
  let S := (D ×ˢ (univ : Finset A)).filter fun z => p.run z = (H z.1,z.2)
  have step := eliminate H p D S ⊤ 0 0 (fun z hz =>
    ⟨(mem_product.mp (mem_filter.mp hz).1).1, Submodule.mem_top, (mem_filter.mp hz).2⟩)
  rw [finrank_top] at step
  obtain ⟨t,ht⟩ := step
  obtain ⟨q,hq⟩ := t.compress D
  exact ⟨q, ht.trans hq⟩
end Mixed
end Unlearning.Envelope
