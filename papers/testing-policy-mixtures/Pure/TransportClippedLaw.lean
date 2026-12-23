import Pure.TransportTruncate
import Pure.TransportHistogram

/-! A clipped row interaction is a bounded function of h independent pairs.
On every visit consume the next pair and inspect the requested coordinate. -/
namespace TransportGame.Pool
open Finset Controlled Categorical
open scoped Classical
noncomputable section
variable {X G D : Type} [Fintype D] {k h : ℕ}

theorem iid_cons (p : D → ℝ) (f : (Fin (h+1) → D) → ℝ) :
    avg (iid p (h+1)) f = avg p (fun d => avg (iid p h) (fun u => f (Fin.cons d u))) := by
  unfold avg; rw [← (Fin.consEquiv (fun _ : Fin (h+1) => D)).sum_comp,Fintype.sum_prod_type]
  simp only [mul_sum]; refine sum_congr rfl fun d _ => sum_congr rfl fun u _ => ?_
  unfold iid joint; rw [Fin.prod_univ_succ]; simp [Fin.consEquiv_apply,mul_assoc]; exact Or.inl (Or.inl rfl)

theorem Unequal.zip_law (p q : D → ℝ) (f : (Fin h → D × D) → ℝ) :
    avg (iid p h) (fun a => avg (iid q h) (fun b => f (fun j => (a j,b j)))) =
    avg (iid (pair p q) h) f := by
  rw [← pair_avg (iid p h) (iid q h) (fun z => f (fun j => (z.1 j,z.2 j)))]
  symm; refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin h) (fun _ => D) (fun _ => D)) _ _ fun u => ?_
  simp only [iid,joint,pair,prod_mul_distrib]; rfl

def coord (g : Option G) (a : D × D) : D := if g.isSome then a.1 else a.2

def answer (p q : D → ℝ) (g : Option G) : D → ℝ := if g.isSome then p else q

theorem observe_pair {p q : D → ℝ} (hp : p ∈ stdSimplex ℝ D) (hq : q ∈ stdSimplex ℝ D)
    (g : Option G) (f : D → ℝ) : avg (pair p q) (fun a => f (coord g a)) = avg (answer p q g) f := by
  rw [pair_avg]; cases g <;> simp [coord,answer,avg_const hp,avg_const hq]

theorem clipped_law (x : X) (z : X × Option G → D → ℝ) (hz : ∀ a, z a ∈ stdSimplex ℝ D)
    (t : Test (X × Option G) D k) (h : ℕ) :
    ∃ f : (Fin h → D × D) → ℝ, (∀ u, f u ∈ Set.Icc (0:ℝ) 1) ∧
      ∀ p q, p ∈ stdSimplex ℝ D → q ∈ stdSimplex ℝ D →
      ∀ w : X × Option G → D → ℝ, (∀ a, w a = if a.1 = x then answer p q a.2 else z a) →
        clipped w x t h = avg (iid (pair p q) h) f := by
  induction t generalizing h with
  | stop b =>
    refine ⟨fun _ => if b then 1 else 0,fun _ => by cases b <;> simp,fun _ _ hp hq _ _ => ?_⟩
    rw [clipped,iid,avg_const (joint_mem fun _ => pair_mem hp hq)]
  | ask a k ih =>
    by_cases eq : a.1 = x
    · cases h with
      | zero =>
        refine ⟨fun _ => 0,fun _ => by simp,fun _ _ hp hq _ _ => ?_⟩
        simp [clipped,eq,avg_const (w := iid _ _) (joint_mem fun _ => pair_mem hp hq)]
      | succ h =>
        choose F m r using fun d => ih d h
        refine ⟨fun u => F (coord a.2 (u 0)) (fun j => u j.succ),fun _ => m _ _,fun p q hp hq w hw => ?_⟩
        simp only [clipped,eq,true_and,Nat.succ_ne_zero,if_false,if_true,Nat.add_sub_cancel,hw a,
          fun d => r d p q hp hq w hw,iid_cons,Fin.cons_zero,Fin.cons_succ]
        exact (observe_pair hp hq a.2 (fun d => avg (iid (pair p q) h) (F d))).symm
    · choose F m r using fun d => ih d h
      refine ⟨fun u => ∑ d, z a d * F d u,fun u => ⟨?_,?_⟩,fun p q hp hq w hw => ?_⟩
      · exact sum_nonneg fun d _ => mul_nonneg ((hz a).1 d) (m d u).1
      · simpa [(hz a).2] using sum_le_sum (s := univ) fun d _ => mul_le_mul_of_nonneg_left (m d u).2 ((hz a).1 d)
      · simp only [clipped,eq,false_and,if_false,hw a,fun d => r d p q hp hq w hw,avg_sum,avg_scale]

/-- Finite-prior interface constructed by `Pool.hard_prior`. For any
bounded test of h ordered pairs, the average null-minus-far gap is ≤τ. -/
structure TwoSample {I : Type} [Fintype I] (w : I → ℝ) (p q r : I → D → ℝ) (h : ℕ) (ε τ : ℝ) : Prop where
  prior : w ∈ stdSimplex ℝ I
  equal : ∀ i, p i ∈ stdSimplex ℝ D
  first : ∀ i, q i ∈ stdSimplex ℝ D
  second : ∀ i, r i ∈ stdSimplex ℝ D
  far : ∀ i, ε ≤ tv (q i) (r i)
  indist : ∀ f : (Fin h → D × D) → ℝ, (∀ u, f u ∈ Set.Icc (0:ℝ) 1) →
    avg w (fun i => avg (iid (pair (p i) (p i)) h) f - avg (iid (pair (q i) (r i)) h) f) ≤ τ

#print axioms clipped_law
end
end TransportGame.Pool
