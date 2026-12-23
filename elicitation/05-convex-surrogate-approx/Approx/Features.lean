import Approx.Law
import ConvexReports.Hit

/-!
# One-sided perturbations and low-order moments

Work with the annihilator of the proposed feature map. Under multiplication,
orders add since a product of two containment tests is the test of the union.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx
open Rewards Chain

variable {A Y : Type*} [Fintype Y] [Fintype A] [DecidableEq Y]
    {R W : A → Vector Y →ₗ[ℝ] ℝ} {ε : ℝ} {k l : ℕ}

/-- The surrogate for a proxy may err on every action. A common offset on
an outcome cancels. We charge the range of its residual over decisions. -/
theorem proxy (a : A) (c : Vector Y) (h : ∀ b y,
    c y ≤ R b (Pi.single y 1) - W b (Pi.single y 1) ∧
    R b (Pi.single y 1) - W b (Pi.single y 1) ≤ c y + ε) : can R ε (rank W a) := by
  refine can_of_both (Rewards.upper one_pos (fun i : Simplex Y => i.property.2) a ?_) (dim_coord _)
  intro p i hi j
  have hs := sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left
    (show R j (Pi.single y 1) - W j (Pi.single y 1) -
        (R i (Pi.single y 1) - W i (Pi.single y 1)) ≤ ε by
      linarith [(h j y).2,(h i y).1]) (p.property.1 y))
  simp only [mul_sub,sum_sub_distrib,sum_basis,← sum_mul,p.property.2,one_mul] at hs
  linarith [show W j p.val ≤ W i p.val from hi j]

/-- Worst-case loss of a fixed action, attained on point masses. -/
theorem zero_iff [Nonempty Y] (hε : 0 ≤ ε) [Nonempty A] : dim R hε = 0 ↔
    ∃ a, ∀ b y, R b (Pi.single y 1) - R a (Pi.single y 1) ≤ ε := by
  constructor
  · intro h
    have he := spec R hε
    rw [h] at he
    obtain ⟨S,L,ψ,hL,hc⟩ := he
    obtain ⟨u⟩ := hL.inhabited.to_subtype
    refine ⟨ψ u,fun b y => ?_⟩
    let p : Simplex Y := ⟨Pi.single y 1,fun j => by simp [Pi.single_apply]; split <;> simp,
      by simp [Pi.single_apply]⟩
    obtain ⟨_,v,η,hη,hg⟩ := hc p
    have ha : ψ u ∈ near R ε p.val := by
      by_contra hn
      have hs := hg u hn
      rw [Subsingleton.elim v u] at hs
      linarith
    exact ha b
  · rintro ⟨a,ha⟩
    apply Nat.eq_zero_of_le_zero
    apply minimal
    let u := (0 : Coord 0)
    have hp (p : Simplex Y) : a ∈ near R ε p.val := by
      intro b
      have hs := sum_le_sum (s := univ) fun y _ =>
        mul_le_mul_of_nonneg_left (ha b y) (p.property.1 y)
      simpa only [mul_sub,sum_sub_distrib,sum_basis,← sum_mul,p.property.2,one_mul] using hs
    refine ⟨Set.univ,fun _ _ => 0,fun _ => a,⟨Set.univ_nonempty,convex_univ,
      fun _ => convexOn_const 0 convex_univ⟩,fun p =>
      ⟨⟨0,?_⟩,⟨u,Set.mem_univ _⟩,1,one_pos,fun _ hn => (hn (hp p)).elim⟩⟩
    rintro _ ⟨v,rfl⟩; simp [risk,Domain.within]

variable {X : Type*} [DecidableEq X] [Fintype X]

def orders (n k : ℕ) : ℕ := ∑ j ∈ range (k+1), n.choose j

theorem orders_le (n k : ℕ) : orders n k ≤ (n+1)^k := by
  induction k with
  | zero => simp [orders]
  | succ k ih =>
    rw [orders,sum_range_succ,pow_succ,mul_add,mul_one,add_comm _ ((n+1)^k)]
    exact Nat.add_le_add ih ((Nat.choose_le_pow _ _).trans (by
      rw [pow_succ]; exact Nat.mul_le_mul_right n (Nat.pow_le_pow_left (by omega) k)))

def mon (s y : Finset X) : ℝ := if s ⊆ y then 1 else 0

def low (k : ℕ) (f : Finset X → ℝ) :=
  ∀ p : Vector (Finset X), (∀ t : Finset X, #t ≤ k → ∑ y, p y * mon t y = 0) →
    ∑ y, p y * f y = 0

namespace low
variable {f g : Finset X → ℝ}

theorem lift (hf : low k f) (h : k ≤ l) : low l f :=
  fun p hp => hf p (fun t ht => hp t (ht.trans h))

theorem const (c : ℝ) : low k (fun _ : Finset X => c) := by
  intro p hp
  have h : ∑ y, p y = 0 := by simpa [mon] using hp ∅ (by simp)
  rw [← sum_mul,h,zero_mul]

theorem add (hf : low k f) (hg : low k g) : low k (fun y => f y + g y) := by
  intro p hp
  simp only [mul_add,sum_add_distrib,hf p hp,hg p hp,add_zero]

theorem scale (c : ℝ) (hf : low k f) : low k (fun y => c * f y) := by
  intro p hp
  simp_rw [mul_left_comm (p _) c,← mul_sum,hf p hp,mul_zero]

theorem sub (hf : low k f) (hg : low k g) : low k (fun y => f y - g y) := by
  simpa [sub_eq_add_neg] using hf.add (hg.scale (-1))

theorem mul (hf : low k f) (hg : low l g) : low (k+l) (fun y => f y * g y) := by
  intro p hp
  simp only [← mul_assoc]
  refine hg (fun y => p y * f y) (fun t ht => ?_)
  simp_rw [mul_right_comm (p _) (f _) (mon t _)]
  refine hf (fun y => p y * mon t y) (fun u hu => ?_)
  have he (y : Finset X) : mon t y * mon u y = mon (u ∪ t) y := by
    simp only [mon,Finset.union_subset_iff]; split_ifs <;> first | norm_num; done | tauto
  simpa only [mul_assoc,he] using hp (u ∪ t) ((card_union_le _ _).trans (Nat.add_le_add hu ht))

theorem hits (s : Finset X) : low 1 (fun y => (#(s ∩ y) : ℝ)) := by
  have he (y : Finset X) : (#(s ∩ y) : ℝ) = ∑ i ∈ s, mon {i} y := by
    simp [mon]
  intro p hp
  simp_rw [he,mul_sum]
  rw [sum_comm]
  exact sum_eq_zero fun i _ => hp _ (by simp)

theorem miss (s : Finset X) : low #s (missed · s) := by
  induction s using Finset.induction_on with
  | empty => simpa [missed] using (const (X := X) (k := 0) (-1))
  | @insert i s hi ih =>
    have he : (missed · (insert i s)) = fun y => missed y s * (1 - mon {i} y) := by
      ext y
      by_cases hy : i ∈ y <;> simp [hy,missed,disjoint_insert_left,mon]
    rw [he,card_insert_of_notMem hi]
    exact ih.mul ((const 1).sub (fun p hp => hp {i} (by simp)))

end low

def test (f : Finset X → ℝ) : Vector (Finset X) →ₗ[ℝ] ℝ :=
  ∑ y, f y • LinearMap.proj y

omit [DecidableEq X] in
theorem test_apply (f : Finset X → ℝ) (p : Vector (Finset X)) :
    test f p = ∑ y, p y * f y := by simp [test,LinearMap.sum_apply,mul_comm]

theorem test_atom (f : Finset X → ℝ) (y : Finset X) : test f (Pi.single y 1) = f y := by
  simp [test_apply,Pi.single_apply]

omit [Fintype A] in
theorem rank_le {W : A → Vector (Finset X) →ₗ[ℝ] ℝ}
    (a : A) (h : ∀ b, low k (fun y => W b (Pi.single y 1))) :
    rank W a ≤ orders (Fintype.card X) k := by
  let T := LinearMap.pi (fun t : Active X (range (k+1)) => test (mon t.val))
  have hk : T.ker ≤ (diff W a).ker := by
    intro p hp
    have he (t : Finset X) (ht : #t ≤ k) : ∑ y, p y * mon t y = 0 := by
      rw [← test_apply]
      exact congrFun (LinearMap.mem_ker.mp hp) (⟨t,mem_range.mpr (Nat.lt_succ_of_le ht)⟩ : Active X (range (k+1)))
    have hw (b : A) : W b p = 0 := by simpa only [sum_basis] using h b p he
    rw [LinearMap.mem_ker,Rewards.zero_iff]
    exact fun i j => (hw i).trans (hw j).symm
  have h₁ := Submodule.finrank_mono hk
  have h₂ := T.range.finrank_le
  rw [finrank_pi,active_card] at h₂
  have h₃ := T.finrank_range_add_finrank_ker
  have h₄ := (diff W a).finrank_range_add_finrank_ker
  unfold rank orders
  omega

end ConvexReports.Approx
