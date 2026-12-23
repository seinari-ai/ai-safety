import Unlearning.Information

/-! Anchored projection for irregular release cells. Condition on two distinct
symbols; each other collision has conditional probability at most 1/q. -/
noncomputable section
namespace Unlearning.Envelope
open Finset
open scoped Classical
variable {K ι : Type} [Field K] [Fintype K] [Fintype ι]
abbrev Form (K ι : Type) [Field K] := (ι → K) →ₗ[K] K

omit [Fintype K] [Fintype ι] in
private theorem one {a b : ι → K} (ne : a ≠ b) : ∃ f : Form K ι, f (a-b) = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ne
  exact ⟨(a i - b i)⁻¹ • LinearMap.proj i, inv_mul_cancel₀ (sub_ne_zero.mpr hi)⟩

local instance : Fintype (Form K ι) := Fintype.ofInjective (fun f => ⇑f) DFunLike.coe_injective

def tests (v : ι → K) : Finset (Form K ι) := univ.filter fun f => f v = 1

def hit (x y : K) : ℕ := if x = y then 1 else 0

theorem collision (v : ι → K) {a b : ι → K} (ne : a ≠ b) :
    Fintype.card K * (∑ f ∈ tests v, hit (f a) (f b)) ≤ (tests v).card := by
  let S := (tests v).filter fun f => f a = f b
  have eq : (∑ f ∈ tests v, hit (f a) (f b)) = S.card := by
    simp [S, hit]
  rw [eq]
  by_cases hs : S.Nonempty
  · obtain ⟨p, hp⟩ := hs
    obtain ⟨g, hg⟩ := one ne
    let h := g - g v • p
    have hv : h v = 0 := by simp [h, (mem_filter.mp (mem_filter.mp hp).1).2]
    have hw : h (a-b) = 1 := by simp [h, hg, map_sub p, (mem_filter.mp hp).2]
    let inject : K × ↥S → ↥(tests v) := fun z => ⟨z.2.val + z.1 • h, by
      have hy := (mem_filter.mp (mem_filter.mp z.2.property).1).2
      simp [tests, hv, hy]⟩
    have val (z : K × ↥S) : (inject z).val (a-b) = z.1 := by
      have hz : z.2.val (a-b) = 0 := by simp [map_sub, (mem_filter.mp z.2.property).2]
      simp [inject, hw, hz]
    have hi : Function.Injective inject := by
      rintro ⟨c,x⟩ ⟨d,y⟩ he
      have hcd : c = d := (val (c,x)).symm.trans ((congrArg
        (fun z : ↥(tests v) => z.val (a-b)) he).trans (val (d,y)))
      subst d
      exact Prod.ext rfl (Subtype.ext (add_right_cancel (congrArg Subtype.val he)))
    simpa using Fintype.card_le_of_injective inject hi
  simp [not_nonempty_iff_eq_empty.mp hs]

/-- Except for the two anchors, at most one pair among the five points collides.
The exceptional pair can be repaired by omitting a non-anchor. -/
theorem anchored (q : Fintype.card K = 5) (a b c d e : ι → K)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (ae : a ≠ e) (bc : b ≠ c)
    (bd : b ≠ d) (be : b ≠ e) (cd : c ≠ d) (ce : c ≠ e) (de : d ≠ e) :
    ∃ f : Form K ι, f a ≠ f b ∧
      hit (f a) (f c) + hit (f a) (f d) + hit (f a) (f e) + hit (f b) (f c) +
      hit (f b) (f d) + hit (f b) (f e) + hit (f c) (f d) + hit (f c) (f e) +
      hit (f d) (f e) ≤ 1 := by
  let v := a-b
  obtain ⟨g, hg⟩ := one ab
  have pos : 0 < (tests v).card := card_pos.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, hg⟩⟩
  by_contra! bad
  have total := sum_le_sum (s := tests v) (fun f hf => Nat.succ_le_of_lt
    (bad f (by
      have h := (mem_filter.mp hf).2
      rw [show v = a-b from rfl, map_sub] at h
      exact sub_ne_zero.mp (h.trans_ne one_ne_zero))))
  simp only [sum_const, smul_eq_mul, sum_add_distrib] at total
  have p1 := collision v ac
  have p2 := collision v ad
  have p3 := collision v ae
  have p4 := collision v bc
  have p5 := collision v bd
  have p6 := collision v be
  have p7 := collision v cd
  have p8 := collision v ce
  have p9 := collision v de
  rw [q] at p1 p2 p3 p4 p5 p6 p7 p8 p9
  omega

section Trees
/-- Residual states X may include nuisance features. Each residual test costs
zero or one premium unit. `pivot` reads an independent private coordinate;
it uses one premium unit but branches without filtering the residual cell. -/
inductive Tree (X K Y : Type) (H : X → Y) (free paid : Set (X → K)) : ℕ → ℕ → ℕ → Type
  | guess {m d} (y : Y) : Tree X K Y H free paid 0 m d
  | test {n m d} (u : Bool) (f : X → K) (ok : f ∈ if u then paid else free)
      (k : K → Tree X K Y H free paid n m d) : Tree X K Y H free paid (n+1) (m+u.toNat) d
  | pivot {n m d} (k : K → Tree X K Y H free paid n m d) :
      Tree X K Y H free paid (n+1) (m+1) (d+1)

namespace Tree
variable {X K Y : Type} [Fintype K] {H : X → Y} {free paid : Set (X → K)}
  {n m d : ℕ}
local notation "T" => Tree X K Y H free paid

def score : {n m d : ℕ} → T n m d → Finset X → ℕ
  | _,_,_, .guess y, S => (S.filter fun x => H x = y).card
  | _,_,_, .test _ f _ k, S => ∑ i, (k i).score (S.filter fun x => f x = i)
  | _,_,_, .pivot k, S => ∑ i, (k i).score S

theorem mono (t : T n m d) {S R : Finset X} (h : S ⊆ R) : t.score S ≤ t.score R := by
  induction t generalizing S R with
  | guess => exact card_le_card (filter_subset_filter _ h)
  | test u f ok k ih => exact sum_le_sum fun i _ => ih i (filter_subset_filter _ h)
  | pivot k ih => exact sum_le_sum fun i _ => ih i h

def rank (n m d : ℕ) := min n (min m d)

private theorem pick [Nonempty K] (v : K → ℕ) : ∃ i, ∑ j, v j ≤ Fintype.card K * v i := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ v univ_nonempty
  exact ⟨i, (sum_le_sum hi).trans (by simp)⟩

/-- Compress an arbitrary interleaving into a bank of private observations
followed by a residual adaptive tree. Each leaf guesses the unread suffix. -/
theorem compress [Nonempty K] (t : T n m d) (S : Finset X) :
    ∃ p : T (n-rank n m d) (m-rank n m d) 0,
      t.score S ≤ Fintype.card K ^ rank n m d * p.score S := by
  induction t generalizing S with
  | guess y => exact ⟨.guess y, by simp [score, rank]⟩
  | @pivot n m d k ih =>
    rw [show rank (n+1) (m+1) (d+1) = rank n m d + 1 by unfold rank; omega,
      Nat.succ_sub_succ_eq_sub, Nat.succ_sub_succ_eq_sub, pow_succ']
    obtain ⟨i, hi⟩ := pick fun i => (k i).score S
    obtain ⟨p,hp⟩ := ih i S
    refine ⟨p, ?_⟩
    rw [mul_assoc]
    exact hi.trans (Nat.mul_le_mul_left _ hp)
  | @test n m d u f ok k ih =>
    have hu : u.toNat ≤ 1 := by cases u <;> decide
    have split : rank (n+1) (m+u.toNat) d = rank n m d ∨
        rank (n+1) (m+u.toNat) d = rank n m d + 1 := by unfold rank; omega
    rcases split with he|he
    · have hr : rank n m d ≤ m ∧ rank n m d ≤ n := by unfold rank; omega
      rw [he, show n+1-rank n m d = n-rank n m d + 1 by omega,
        show m+u.toNat-rank n m d = m-rank n m d + u.toNat by omega]
      choose p hp using fun i => ih i (S.filter fun x => f x = i)
      refine ⟨.test u f ok p, ?_⟩
      rw [score, score, mul_sum]
      exact sum_le_sum fun i _ => hp i
    · rw [he, Nat.succ_sub_succ_eq_sub, pow_succ']
      obtain ⟨i, hi⟩ := pick fun i => (k i).score S
      obtain ⟨p,hp⟩ := ih i S
      have changeCost : ∀ {a b c : ℕ}, a = 0 ∨ b = c → ∀ t : T a b 0,
          ∃ t' : T a c 0, t'.score S = t.score S := by
        rintro a b c (rfl|rfl) t
        · cases t with | guess y => exact ⟨.guess y, rfl⟩
        exact ⟨t, rfl⟩
      have hu' : n-rank n m d = 0 ∨ m-rank n m d = m+u.toNat-(rank n m d+1) := by
        unfold rank at he ⊢
        omega
      obtain ⟨p',eq⟩ := changeCost hu' p
      refine ⟨p', ?_⟩
      rw [eq, mul_assoc, score]
      exact (sum_le_sum (fun j _ => (k j).mono (filter_subset _ S))).trans
        (hi.trans (Nat.mul_le_mul_left _ hp))

private theorem pad (t : T n m d) (a : ℕ) (S : Finset X) :
    ∃ p : T n m (a+d), p.score S = t.score S := by
  induction t generalizing S with
  | guess y => exact ⟨.guess y, rfl⟩
  | test u f ok k ih =>
    choose p hp using fun i => ih i (S.filter fun x => f x = i)
    exact ⟨.test u f ok p, sum_congr rfl fun i _ => hp i⟩
  | pivot k ih =>
    choose p hp using fun i => ih i S
    exact ⟨.pivot p, sum_congr rfl fun i _ => hp i⟩

/-- Realize the multiplicative factor for every residual tree. -/
theorem expand (t : T n m 0) (r d : ℕ) (S : Finset X) :
    ∃ p : T (n+r) (m+r) (d+r), p.score S = Fintype.card K ^ r * t.score S := by
  induction r with
  | zero => simpa using pad t d S
  | succ r ih =>
    obtain ⟨p,hp⟩ := ih
    exact ⟨.pivot fun _ => p, by simp [score, hp, pow_succ', mul_assoc]⟩
end Tree
end Trees
end Unlearning.Envelope
