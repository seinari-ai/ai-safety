import Causal

/-! Explicit graph and parameter loss. Eliminate the relaxation to arbitrary
triangle-compatible leaves, preserving queries, randomization and both risks. -/
noncomputable section
namespace Recovery.Regime
open Finset

structure Estimate where
  correctGraph : Bool
  root : ℝ
  child₀ : ℝ
  child₁ : ℝ
  valid : root ∈ Set.Icc (1/8:ℝ) (7/8) ∧ child₀ ∈ Set.Icc (1/8:ℝ) (7/8) ∧
    child₁ ∈ Set.Icc (1/8:ℝ) (7/8)

variable (R : Regime)
def distance (e : Estimate) (i : Bool) := if e.correctGraph then
  max |e.root-R.root i| (max |e.child₀-child false| |e.child₁-child true|) else 1
lemma distance_nn (e : Estimate) (i : Bool) : 0 ≤ R.distance e i := by
  unfold distance; split
  · exact (abs_nonneg _).trans (le_max_left _ _)
  · exact zero_le_one

/-- Every reported graph and parameter vector satisfies the leaf constraints. -/
def losses (e : Estimate) : Leaf where
  m := R.distance e false / R.s
  p := R.distance e true / R.s
  hm := div_nonneg (R.distance_nn _ _) R.hs.le
  hp := div_nonneg (R.distance_nn _ _) R.hs.le
  triangle := by
    rw [← add_div,le_div_iff₀ R.hs]
    unfold distance
    split
    · have a := (le_abs_self (e.root-R.root false)).trans (le_max_left _
        (max |e.child₀-child false| |e.child₁-child true|))
      have b := (neg_le_abs (e.root-R.root true)).trans (le_max_left _
        (max |e.child₀-child false| |e.child₁-child true|))
      simp only [root,Bool.false_eq_true,↓reduceIte] at *; linarith
    · linarith [R.small]

/-- A report on the segment dominates any abstract pair of normalized costs. -/
def project (L : Leaf) : Estimate where
  correctGraph := true
  root := R.root false + R.s*min 1 L.m
  child₀ := child false
  child₁ := child true
  valid := by
    have l := mul_nonneg R.hs.le (le_min zero_le_one L.hm)
    have h := mul_le_mul_of_nonneg_left (min_le_left 1 L.m) R.hs.le
    norm_num [Set.mem_Icc,root,child]
    constructor <;> linarith [R.small]

lemma project_le (L : Leaf) :
    (R.losses (R.project L)).m ≤ L.m ∧ (R.losses (R.project L)).p ≤ L.p := by
  have l := mul_nonneg R.hs.le (le_min zero_le_one L.hm)
  have h := mul_le_mul_of_nonneg_left (min_le_left 1 L.m) R.hs.le
  have a := mul_le_mul_of_nonneg_left (min_le_right 1 L.m) R.hs.le
  have b := mul_le_mul_of_nonneg_left (show 1-L.p ≤ min 1 L.m from
    le_min (sub_le_self _ L.hp) (by linarith [L.triangle])) R.hs.le
  simp only [losses,distance,project,root,↓reduceIte,Bool.false_eq_true,sub_self,abs_zero,
    max_self,max_eq_left (abs_nonneg (_:ℝ))]
  constructor <;> rw [div_le_iff₀ R.hs] <;> rw [abs_le] <;> constructor <;> linarith

def deployB (b : Branch Query) : Branch Query :=
  ⟨b.query,R.losses (R.project b.zero),R.losses (R.project b.one)⟩
def deploy (S : Strategy Query) : Strategy Query := {S with
  t := fun i => ⟨(S.t i).query,R.deployB (S.t i).zero,R.deployB (S.t i).one⟩}

def realizable (b : Branch Query) : Prop :=
  ∃ e f, b.zero = R.losses e ∧ b.one = R.losses f
lemma deployed (b : Branch Query) : R.realizable (R.deployB b) :=
  ⟨R.project b.zero,R.project b.one,rfl,rfl⟩

lemma monotone_mix {r a b c d : ℝ} (h : 0 ≤ r ∧ r ≤ 1) (i : a ≤ c) (j : b ≤ d) :
    mix r a b ≤ mix r c d :=
  add_le_add (mul_le_mul_of_nonneg_left i (sub_nonneg.mpr h.2)) (mul_le_mul_of_nonneg_left j h.1)

lemma probability {r : Query → ℝ} {i : Bool} (h : r ∈ R.raw i) (q : Query) :
    0 ≤ r q ∧ r q ≤ 1 := by
  obtain ⟨w,⟨a,b,_⟩,e⟩ := (R.raw_iff i r).mp h q
  have c : 0 ≤ 1-2*R.ζ := by linarith [R.noise]
  rw [e,channel]
  constructor <;> linarith [R.hz,mul_nonneg c a,mul_le_mul_of_nonneg_left b c]

/-- Use oriented observations of real pre-noise action probabilities; impose
any restriction D on the two second queries (e.g. equality for fixed lists). -/
def feasibleRisk (D : Query → Query → Prop) : Set ℝ := {z | ∃ S : Strategy Query,
  (∀ i, D (S.t i).zero.query (S.t i).one.query) ∧
  (∀ i, R.realizable (S.t i).zero ∧ R.realizable (S.t i).one) ∧
  (∀ r ∈ R.raw false, ∑ i, S.w i * minus r (S.t i) ≤ z) ∧
  (∀ r ∈ R.raw true, ∑ i, S.w i * plus r (S.t i) ≤ z)}

lemma exact_relaxation (D : Query → Query → Prop) : R.feasibleRisk D =
    {z | ∃ S : Strategy Query, (∀ i, D (S.t i).zero.query (S.t i).one.query) ∧
      (∀ r ∈ R.causal.minusSet, ∑ i, S.w i * minus r (S.t i) ≤ z) ∧
      (∀ r ∈ R.causal.plusSet, ∑ i, S.w i * plus r (S.t i) ≤ z)} := by
  ext z
  constructor
  · rintro ⟨S,d,_,l,r⟩; exact ⟨S,d,l,r⟩
  rintro ⟨S,d,l,r⟩
  refine ⟨R.deploy S,d,fun i => ⟨R.deployed _,R.deployed _⟩,?_,?_⟩
  · intro t ht
    have p := R.probability ht
    have b (B : Branch Query) : neg t (R.deployB B) ≤ neg t B :=
      monotone_mix (p B.query) (R.project_le B.zero).1 (R.project_le B.one).1
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (monotone_mix (p (S.t i).query)
      (b (S.t i).zero) (b (S.t i).one)) (S.nonneg i)).trans (l t ht)
  · intro t ht
    have p := R.probability ht
    have b (B : Branch Query) : pos t (R.deployB B) ≤ pos t B :=
      monotone_mix (p B.query) (R.project_le B.one).2 (R.project_le B.zero).2
    exact (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (monotone_mix (p (S.t i).query)
      (b (S.t i).one) (b (S.t i).zero)) (S.nonneg i)).trans (r t ht)

def adaptiveRisk := R.s * sInf (R.feasibleRisk (fun _ _ => True))
def fixedRisk := R.s * sInf (R.feasibleRisk Eq)
lemma physical : R.adaptiveRisk = R.s * value R.params := by
  rw [adaptiveRisk,R.exact_relaxation,← R.causal_value]
  simp [guarantees]

theorem exact_adaptive : R.adaptiveRisk = R.s *
    (R.p - R.d/2 * (1-R.s*R.γ-Real.sqrt ((1-R.s^2)*(1-R.γ^2)))) := by
  rw [R.physical,R.gain_value]

theorem price : R.adaptiveRisk < R.adaptiveRisk + R.s * margin R.params / 2 ∧
    R.adaptiveRisk + R.s * margin R.params / 2 ≤ R.fixedRisk := by
  rw [R.physical,fixedRisk,R.exact_relaxation]
  constructor
  · exact lt_add_of_pos_right _ (half_pos (mul_pos R.hs (margin_pos R.params R.strict_k)))
  · have h := le_csInf R.fixed_possible (fixed_bound R.causal)
    rw [show R.s*value R.params + R.s*margin R.params/2 =
      R.s*(value R.params+margin R.params/2) by ring]
    exact mul_le_mul_of_nonneg_left h R.hs.le
end Recovery.Regime
#print axioms Recovery.Regime.exact_adaptive
#print axioms Recovery.Regime.price
