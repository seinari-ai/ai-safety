import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Data.Real.Basic

/-! Finite tests of controlled output laws. The linear argument works over
any field, with arbitrary alphabets and without stochastic assumptions. -/
namespace Controlled
open Module Submodule
noncomputable section

section Linear
variable {K X V : Type} [Field K] [AddCommGroup V] [Module K V]
  (T : X → Module.End K V) (v : V)

def column : List X → V
  | [] => v
  | x :: w => T x (column w)

def level (k : ℕ) : Submodule K V :=
  span K {a | ∃ w : List X, w.length ≤ k ∧ column T v w = a}

def observable := span K (Set.range (column T v))

theorem mem_level {w : List X} {k : ℕ} (h : w.length ≤ k) : column T v w ∈ level T v k :=
  subset_span ⟨w,h,rfl⟩

theorem level_mono : Monotone (level T v) := by
  intro i j h
  apply span_le.mpr
  rintro _ ⟨w,hw,rfl⟩; exact mem_level T v (hw.trans h)

/-- One stalled level suffices, even for all longer words. -/
theorem stable {k : ℕ} (h : level T v (k+1) ≤ level T v k) : observable T v ≤ level T v k := by
  have step (x : X) : level T v k ≤ (level T v k).comap (T x) := by
    apply span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    exact h (mem_level T v (w := x::w) (Nat.succ_le_succ hw))
  apply span_le.mpr
  rintro _ ⟨w,rfl⟩
  induction w with
  | nil => exact mem_level T v (Nat.zero_le _)
  | cons x w ih => exact step x ih

variable [FiniteDimensional K V]

/-- A shortest nonzero evaluation needs strictly fewer letters than the
observable dimension. Its earlier levels all grow strictly. -/
theorem shortest_rank (r : V →ₗ[K] K) {w : List X} (hw : r (column T v w) ≠ 0)
    (short : ∀ u : List X, u.length < w.length → r (column T v u) = 0) :
    w.length < finrank K (observable T v) := by
  have nv : v ≠ 0 := by
    intro h
    have z (u) : column T v u = 0 := by
      induction u with
      | nil => exact h
      | cons x u ih => rw [column,ih,map_zero]
    exact hw (by rw [z,map_zero])
  have grow (i : ℕ) (hi : i < w.length) : level T v i < level T v (i+1) := by
    refine lt_of_le_not_ge (level_mono T v (Nat.le_succ _)) fun e => hw ?_
    have kill : level T v i ≤ LinearMap.ker r := by
      apply span_le.mpr
      rintro _ ⟨u,hu,rfl⟩; exact short u (hu.trans_lt hi)
    exact kill (stable T v e (subset_span ⟨w,rfl⟩))
  have dim (i : ℕ) (hi : i ≤ w.length) : i+1 ≤ finrank K (level T v i) := by
    induction i with
    | zero =>
      have mem : v ∈ level T v 0 := mem_level T v (w := []) le_rfl
      exact finrank_pos_iff.mpr ⟨⟨⟨v,mem⟩,0,fun eq => nv (congrArg Subtype.val eq)⟩⟩
    | succ i ih => exact Nat.succ_le_of_lt ((ih (by omega)).trans_lt (finrank_lt_finrank_of_lt (grow i hi)))
  have sub : level T v w.length ≤ observable T v := by
    apply span_le.mpr
    rintro _ ⟨u,_,rfl⟩; exact subset_span ⟨u,rfl⟩
  exact le_trans (dim _ le_rfl) (finrank_mono sub)

theorem short_witness (r : V →ₗ[K] K) {w : List X} (h : r (column T v w) ≠ 0) :
    ∃ u : List X, u.length ≤ w.length ∧ u.length < finrank K (observable T v) ∧ r (column T v u) ≠ 0 := by
  classical
  have ex : ∃ n, ∃ u : List X, u.length = n ∧ r (column T v u) ≠ 0 := ⟨_,w,rfl,h⟩
  obtain ⟨u,hu,e⟩ := Nat.find_spec ex
  refine ⟨u,hu.le.trans (Nat.find_min' ex ⟨w,rfl,h⟩),shortest_rank T v r e ?_,e⟩
  exact fun a ha => by_contra fun ne => Nat.find_min ex (ha.trans_eq hu) ⟨a,rfl,ne⟩
end Linear

variable {A B S U : Type} [Fintype B] [Fintype S] [Fintype U]

/-- An intervention chooses a row-stochastic sum of response-labelled matrices. -/
structure Machine (A B S : Type) [Fintype B] [Fintype S] where
  initial : S → ℝ
  edge : A → B → Matrix S S ℝ
  initial_nn : ∀ s, 0 ≤ initial s
  initial_sum : ∑ s, initial s = 1
  edge_nn : ∀ a b s t, 0 ≤ edge a b s t
  edge_sum : ∀ a s, ∑ b, ∑ t, edge a b s t = 1

namespace Machine
variable (P : Machine A B S) (Q : Machine A B U)

def act (x : A × B) := (P.edge x.1 x.2).mulVecLin

def row (p : S → ℝ) : (S → ℝ) →ₗ[ℝ] ℝ where
  toFun v := p ⬝ᵥ v
  map_add' := dotProduct_add p
  map_smul' c v := dotProduct_smul c p v

def law (w : List (A × B)) := row P.initial (column P.act 1 w)

def jointAct (x : A × B) := (P.act x).prodMap (Q.act x)

def rank := finrank ℝ (observable (jointAct P Q) (1,1))

theorem rank_le : rank P Q ≤ Fintype.card S + Fintype.card U := by
  simpa only [rank,finrank_prod,finrank_fintype_fun_eq_card] using
    (observable (jointAct P Q) (1,1)).finrank_le

theorem joint_column (w : List (A × B)) : column (jointAct P Q) (1,1) w =
    (column P.act 1 w,column Q.act 1 w) := by
  induction w with
  | nil => rfl
  | cons x w ih => rw [column,ih]; rfl

theorem distinguish {w : List (A × B)} (h : P.law w ≠ Q.law w) :
    ∃ u : List (A × B), u.length ≤ w.length ∧ u.length < rank P Q ∧ P.law u ≠ Q.law u := by
  let r := (row P.initial).coprod (-row Q.initial)
  have e (u) : r (column (jointAct P Q) (1,1) u) ≠ 0 ↔ P.law u ≠ Q.law u := by
    rw [joint_column]; simp only [r,LinearMap.coprod_apply,LinearMap.neg_apply,← sub_eq_add_neg,law,sub_ne_zero]
  obtain ⟨u,hu,hr,hne⟩ := short_witness _ _ r ((e w).mpr h)
  exact ⟨u,hu,hr,(e u).mp hne⟩

theorem horizon : P.law = Q.law ↔ ∀ w : List (A × B),
    w.length < Fintype.card S + Fintype.card U → P.law w = Q.law w := by
  refine ⟨fun h w _ => congrFun h w,fun he => funext fun w => ?_⟩
  by_contra ne
  obtain ⟨u,_,hr,hn⟩ := distinguish P Q ne
  exact hn (he u (hr.trans_le (rank_le P Q)))

/-- Comparing two starts on one kernel costs one copy of its state space. -/
theorem same_kernel (R : Machine A B S) (he : P.edge = R.edge) :
    P.law = R.law ↔ ∀ w : List (A × B), w.length < Fintype.card S → P.law w = R.law w := by
  have actEq : P.act = R.act := by unfold act; rw [he]
  have e (u) : (row P.initial - row R.initial) (column P.act 1 u) ≠ 0 ↔ P.law u ≠ R.law u := by
    simp only [law,actEq,LinearMap.sub_apply,sub_ne_zero]
  refine ⟨fun h w _ => congrFun h w,fun h => funext fun w => ?_⟩
  by_contra ne
  obtain ⟨u,_,hr,hn⟩ := short_witness _ _ _ ((e w).mpr ne)
  have b := (observable P.act 1).finrank_le
  rw [finrank_fintype_fun_eq_card] at b
  exact (e u).mp hn (h u (hr.trans_le b))

#print axioms distinguish
#print axioms horizon
#print axioms same_kernel
end Machine
end
end Controlled
