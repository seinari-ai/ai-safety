import Sequential.Forest

/-!
# An unbounded advantage from a single nonattained report

Height h+1 has 2^(h+1) leaf channels. The minimum total width for uniform
calibration is 2^(h+1)+1. The minimum for attained pointwise calibration is
(h+3)·2^h. Both are achieved with scalar slots and the same feedback laws.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential.Tower

structure Network where
  V : Type
  Q : Type
  X : Type
  J : Type
  [normed : NormedAddCommGroup V]
  [space : NormedSpace ℝ V]
  [fd : FiniteDimensional ℝ V]
  [fq : Fintype Q]
  [fx : Fintype X]
  [fj : Fintype J]
  [nq : Nonempty Q]
  [nx : Nonempty X]
  [nj : Nonempty J]
  C : Q → V →ₗ[ℝ] Vector X
  D : V →ₗ[ℝ] Vector J
  U : Vector J →ₗ[ℝ] V
  sectionLaw : Section D U
  rigid : Rigid C D
  full : Exact C
  approx : Limit C D

attribute [instance] Network.normed Network.space Network.fd Network.fq Network.fx Network.fj
  Network.nq Network.nx Network.nj

namespace Network

def seed : Network where
  V := Vector Unit
  Q := Unit
  X := Unit
  J := Unit
  C _ := LinearMap.id
  D := LinearMap.id
  U := LinearMap.id
  sectionLaw := fun _ => ⟨rfl,le_rfl⟩
  rigid := fun _ _ hk _ hv => hk hv
  full := by
    refine ⟨[((),LinearMap.proj ())],by simp,fun v h => ?_⟩
    exact funext fun i => h ((),LinearMap.proj i) (by simp)
  approx := by
    intro ε _
    refine ⟨[((),LinearMap.proj ())],by simp,fun v h => ?_⟩
    have hv : v = 0 := funext fun i => h ((),LinearMap.proj i) (by simp)
    simp [hv]

def grow (N : Network) : Network where
  V := Twin N.V N.J
  Q := Bool × N.Q
  X := N.X ⊕ N.J
  J := N.J ⊕ N.J
  C := pair N.C N.J
  D := plus N.D
  U := embed N.U
  sectionLaw := N.sectionLaw.pair
  rigid := N.rigid.pair
  full := N.full.pair N.J
  approx := N.approx.pair N.sectionLaw

def stage : ℕ → Network
  | 0 => seed
  | h + 1 => (stage h).grow

def rankCost (N : Network) := Fintype.card N.J

def stateCost (N : Network) := finrank ℝ N.V

theorem grow_rank (N : Network) : N.grow.rankCost = N.rankCost + N.rankCost :=
  Fintype.card_sum

theorem grow_state (N : Network) : N.grow.stateCost = 2 * N.stateCost + N.rankCost := by
  change finrank ℝ ((N.V × N.V) × Vector N.J) = _
  rw [finrank_prod,finrank_prod,finrank_pi,two_mul]; rfl

theorem ranks (h : ℕ) : (stage h).rankCost = 2^h := by
  induction h with
  | zero => change Fintype.card Unit = _; simp
  | succ h ih => rw [stage,grow_rank,ih,pow_succ,mul_two]

theorem channels (h : ℕ) : Fintype.card (stage h).Q = 2^h := by
  induction h with
  | zero => change Fintype.card Unit = _; simp
  | succ h ih =>
    change Fintype.card (Bool × (stage h).Q) = _
    rw [Fintype.card_prod,ih,Fintype.card_bool,pow_succ']

theorem states (h : ℕ) : (stage (h+1)).stateCost = (h+3)*2^h := by
  induction h with
  | zero =>
    rw [stage,grow_state,ranks]
    change 2 * finrank ℝ (Vector Unit) + _ = _
    simp
  | succ h ih => rw [stage,grow_state,ih,ranks,pow_succ]; ring

def uniform (N : Network) (ss : List (Slot N.Q)) :=
  ∃ p : Plan (binary N.C).law (Option N.J) ss, p.uniform (score N.D)

def attained (N : Network) (ss : List (Slot N.Q)) :=
  ∃ p : Plan (binary N.C).law (Option N.J) ss,
    p.attainedOnPath (origin N.V) ∧ p.calibrates (target (score N.D))

def elicits (N : Network) (ss : List (Slot N.Q)) :=
  ∃ p : Plan (binary N.C).law (Option N.J) ss, p.elicits (target (score N.D))

def attainedUniform (N : Network) (ss : List (Slot N.Q)) :=
  ∃ p : Plan (binary N.C).law (Option N.J) ss,
    (∀ i, p.attained i) ∧ p.uniform (score N.D)

def totals (N : Network) (f : List (Slot N.Q) → Prop) : Set ℕ :=
  {d | ∃ ss, total ss = d ∧ f ss}

theorem exact_cost (N : Network) : IsLeast (N.totals N.attained) N.stateCost := by
  refine ⟨⟨_,total_slots _ _,attained_iff.mpr (N.full.upper N.D)⟩,?_⟩
  rintro _ ⟨ss,rfl,h⟩
  exact N.rigid.lower (attained_iff.mp h)

theorem exact_elicits (N : Network) : IsLeast (N.totals N.elicits) N.stateCost := by
  have heq : N.elicits = N.attained := funext fun ss => propext (elicitation_iff.trans attained_iff.symm)
  rw [heq]; exact N.exact_cost

theorem exact_attainedUniform (N : Network) :
    IsLeast (N.totals N.attainedUniform) N.stateCost := by
  have heq : N.attainedUniform = N.attained := funext fun ss => propext <|
    ⟨fun ⟨p,hp,hu⟩ => ⟨p,(hp _).onPath,hu.calibrates⟩,
     fun h => (attained_iff.mp h).protocol⟩
  rw [heq]; exact N.exact_cost

theorem uniform_cost (N : Network) :
    IsLeast (N.grow.totals N.grow.uniform) (N.grow.rankCost+1) := by
  have hu := N.grow.approx.approaches.clocked (Classical.arbitrary N.grow.Q)
  refine ⟨⟨_,?_,hu⟩,?_⟩
  · rw [total_cons,total_slots,Nat.add_comm]; rfl
  rintro _ ⟨ss,rfl,p,hp⟩
  exact N.sectionLaw.lower (C := N.C) (tail := ss) (p := p) hp

/-- Sharp optima with no bound on depth or query adaptivity. -/
theorem separation (h : ℕ) :
    let N := stage (h+1)
    IsLeast (N.totals N.uniform) (2^(h+1)+1) ∧
    IsLeast (N.totals N.attained) ((h+3)*2^h) := by
  rw [← ranks,← states]
  exact ⟨(stage h).uniform_cost,(stage (h+1)).exact_cost⟩

/-- No constant factor relates the costs, even with finite query menus and
binary verdicts at each sampled index. -/
theorem unbounded (k : ℕ) : ∃ (N : Network) (a b : ℕ),
    IsLeast (N.totals N.uniform) a ∧ IsLeast (N.totals N.attained) b ∧ k*a < b := by
  let h := 3*k
  have hs := separation h
  refine ⟨stage (h+1),_,_,hs.1,hs.2,?_⟩
  have hp : 0 < 2^h := by positivity
  calc
    k * (2^(h+1)+1) ≤ k * (2^(h+1)+2^h) := Nat.mul_le_mul_left _ (by omega)
    _ = h * 2^h := by rw [pow_succ]; unfold h; ring
    _ < (h+3)*2^h := Nat.mul_lt_mul_of_pos_right (by omega) hp

end Network
end Sequential.Tower
