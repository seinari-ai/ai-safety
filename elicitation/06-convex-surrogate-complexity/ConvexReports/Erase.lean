import ConvexReports.Hit

/-!
# Erasing outcomes with no action information

If two outcomes tie every action, either atom may absorb all the mass of
the other. This gives the same exact dimensions on the face excluding the
empty relevance set, the convention used for average precision in JMLR 2016.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports

namespace Rewards
variable {A Y : Type*} [Fintype Y] [DecidableEq Y] {a b : Y}

abbrev Face (a : Y) := {q : Simplex Y // q.val a = 0}

def redirect (a b y : Y) : Vector Y := Pi.single (if y = a then b else y) 1

omit [Fintype Y] in
theorem redirect_nonneg (a b y z : Y) : 0 ≤ redirect a b y z := by
  simp only [redirect,Pi.single_apply]; split_ifs <;> norm_num

def push (a b : Y) (p : Simplex Y) : Simplex Y :=
  ⟨fun z => ∑ y, p.val y * redirect a b y z,fun _ => sum_nonneg fun y _ =>
    mul_nonneg (p.property.1 y) (redirect_nonneg _ _ _ _),by
    rw [sum_comm]; simpa [← mul_sum,redirect,Pi.single_apply] using p.property.2⟩

theorem pushed (h : a ≠ b) (p : Simplex Y) : (push a b p).val a = 0 := by
  refine sum_eq_zero fun y _ => ?_
  by_cases hy : y = a <;> simp [redirect,hy,h,Ne.symm]

theorem push_eval (f : Vector Y →ₗ[ℝ] ℝ) (p : Simplex Y) (a b : Y) :
    f (push a b p).val = ∑ y, p.val y * f (redirect a b y) := by
  have e : (push a b p).val = ∑ y, p.val y • redirect a b y := by
    ext z; simp [push,Finset.sum_apply]
  rw [e,map_sum]; simp

theorem same {R : A → Vector Y →ₗ[ℝ] ℝ}
    (ha : tied R (Pi.single a 1)) (hb : tied R (Pi.single b 1)) (p : Simplex Y) :
    optimal R (push a b p).val = optimal R p.val := by
  have h (i j : A) : R i (push a b p).val - R j (push a b p).val = R i p.val - R j p.val := by
    rw [push_eval,push_eval,← sum_basis p.val (R i),← sum_basis p.val (R j),
      ← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun y _ => ?_
    by_cases hy : y = a
    · subst y; simp only [redirect,if_true,ha i j,hb i j,sub_self]
    simp [redirect,hy]
  ext i
  exact forall_congr' fun j => by rw [← sub_nonpos, h,sub_nonpos]

/-- The decision on the face is evaluated on the original outcome space.
Restricting a loss to supported outcomes or extending by zero has the same effect. -/
theorem face {R : A → Vector Y →ₗ[ℝ] ℝ} {d : ℕ} (h : a ≠ b)
    (ha : tied R (Pi.single a 1)) (hb : tied R (Pi.single b 1))
    (he : Exact (fun p : Simplex Y => p.val) (fun p => optimal R p.val) d) :
    Exact (fun p : Face a => p.val.val) (fun p => optimal R p.val.val) d := by
  obtain ⟨L,ψ,hL,hi,hc⟩ := he.upper
  refine ⟨⟨L,ψ,hL,fun p => hi p.val,fun p => hc p.val⟩,fun k hh => he.lower k ?_⟩
  let f (p : Simplex Y) : Face a := ⟨push a b p,pushed h p⟩
  have e := (hh.restrict f).channel (Q := fun p : Simplex Y => p.val)
    (redirect a b) (redirect_nonneg _ _) (fun _ _ => rfl)
  simpa only [f,same ha hb] using e

end Rewards

namespace Chain
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem neutral {y : Finset X} (hy : y = ∅ ∨ y = univ) :
    level (Pi.single y 1 : Vector (Finset X)) := by
  intro s t he
  have h : s = y ↔ t = y := by
    rcases hy with rfl|rfl
    · rw [← card_eq_zero,← card_eq_zero,he]
    rw [← card_eq_iff_eq_univ,← card_eq_iff_eq_univ,he]
  simp [Pi.single_apply,h]

theorem tied_binary {J : Finset ℕ} {w : ℕ → ℝ} (hw : ∀ k, w k ≠ 0) (u : ℕ → ℝ)
    {y : Finset X} (hy : y = ∅ ∨ y = univ) :
    Rewards.tied (binary J u w) (Pi.single y 1) := by
  apply (score_tie hw _).mpr
  intro s t he
  simp only [moments,LinearMap.comp_apply,project,LinearMap.pi_apply,LinearMap.proj_apply,contain_atom]
  rcases hy with rfl|rfl
  · have h : #s.val = #t.val := congrArg Subtype.val he
    simp [← card_eq_zero,h]
  simp

abbrev Relevant (X : Type*) [Fintype X] := Rewards.Face (∅ : Finset X)

theorem dcg_nonempty (hn : 1 ≤ Fintype.card X) {u d : ℕ → ℝ}
    (hd : ∀ k, d (k+1) < d k) (hu : ∀ k, u k ≠ 0) :
    Exact (fun p : Relevant X => p.val.val) (fun p => best (DCG u d) p.val.val)
      (Fintype.card X - 1) := by
  have hu' : (∅ : Finset X) ≠ univ := fun h => by
    have e := congrArg card h; simp only [card_empty,card_univ] at e; omega
  have he := dcg_exact hn hd hu (Rewards.full _)
  simp_rw [dcg_decision] at he ⊢
  exact Rewards.face hu' (tied_binary (drop_ne hd) _ (.inl rfl))
    (tied_binary (drop_ne hd) _ (.inr rfl)) he

theorem map_nonempty (hn : 2 ≤ Fintype.card X) :
    Exact (fun p : Relevant X => p.val.val) (fun p => best AP p.val.val)
      (Fintype.card X + (Fintype.card X).choose 2 - 2) := by
  have hu : (∅ : Finset X) ≠ univ := fun h => by
    have e := congrArg card h; simp only [card_empty,card_univ] at e; omega
  have he := map_exact hn (Rewards.full _)
  simp_rw [map_decision] at he ⊢
  exact Rewards.face hu (tied_binary (drop_ne reciprocal_dec) _ (.inl rfl))
    (tied_binary (drop_ne reciprocal_dec) _ (.inr rfl)) he

theorem mrr_nonempty [Nonempty X] :
    Exact (fun p : Relevant X => p.val.val) (fun p => best (first reciprocal) p.val.val)
      (2^Fintype.card X - (Fintype.card X + 1)) := by
  have he := mrr X
  simp_rw [hit_decision] at he ⊢
  exact Rewards.face (Ne.symm univ_nonempty.ne_empty)
    ((hit_tie reciprocal_dec _).mpr (neutral (.inl rfl)))
    ((hit_tie reciprocal_dec _).mpr (neutral (.inr rfl))) he

end Chain
end ConvexReports
