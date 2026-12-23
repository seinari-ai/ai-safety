import Goodhart.Comparison

/-! The adaptive player buys actual pairwise comparisons. Allow every ordered pair at every
history, including self-comparisons. Both directions of the reduction preserve the whole set
of attainable payoff vectors and the number of queries. -/

noncomputable section
namespace Goodhart
open Finset

/-- Simulate a randomized adaptive tree node for node by post-processing a stronger query. -/
theorem active_simulation {Θ Q P X Y : Type} [Fintype Q] [Nonempty Q] [Fintype P] [Nonempty P]
    [Fintype X] [Fintype Y] (K : Q → Channel Θ Y) (L : P → Channel Θ X)
    (h : ∀ q, ∃ p, ∃ E : Channel X Y, K q = (L p).post E) (F : Menu Θ) (n : ℕ) :
    (active K F n).carrier ⊆ (active L F n).carrier := by
  induction n with
  | zero => exact Set.Subset.rfl
  | succ n ih =>
    rintro _ ⟨⟨w,g⟩,⟨hw,hg⟩,rfl⟩
    have hm (q) : g q ∈ (active L F (n+1)).carrier := by
      obtain ⟨p,E,he⟩ := h q
      have hh : g q ∈ ((K q).observe (active K F n)).carrier := hg q
      rw [he] at hh
      obtain ⟨f,hf,hf'⟩ := hh
      rw [← hf',Channel.run_post,active]
      apply Menu.into_mix _ p
      refine ⟨_, fun x => ?_, rfl⟩
      have hh := (active L F n).convex.sum_mem (fun y _ => (E.prob x).1 y) (E.prob x).2
        (fun y _ => ih (hf y))
      convert hh using 1
      funext θ; simp [Finset.sum_apply]
    have hh := (active L F (n+1)).convex.sum_mem (fun q _ => hw.1 q) hw.2 (fun q _ => hm q)
    convert hh using 1
    funext θ; simp [Finset.sum_apply,Menu.mixRun]

namespace Cube
variable {I : Type} (σ : I → Rate)

def comparePair (q : I × Reply × Reply) : Channel (I → Bool) Bool where
  law θ := labelProb (σ q.1) (θ q.1) q.2.1 q.2.2
  prob := by
    intro θ
    constructor
    · intro y; unfold labelProb; split
      · norm_num
      · split; exact sub_nonneg.mpr (σ q.1).property.2; exact (σ q.1).property.1
    · by_cases h : q.2.1 = q.2.2
      · norm_num [labelProb,h]
      · cases e : vote (θ q.1) q.2.1 q.2.2 <;> simp [labelProb,h,e]

def render (a b : Reply) : Channel Bool Bool where
  law t y := if a = b then 1/2 else if y = vote t a b then 1 else 0
  prob := by
    intro t
    constructor
    · intro y; dsimp; split_ifs <;> norm_num
    · by_cases h : a = b
      · norm_num [h]
      · simp [h]

private lemma extLaw {Θ : Type} {K L : Channel Θ Bool} (h : K.law = L.law) : K = L := by
  cases K; cases L; simp_all

lemma render_spec (i : I) (a b : Reply) : comparePair σ (i,a,b) = (ask σ i).post (render a b) := by
  apply extLaw
  funext θ y
  by_cases h : a = b
  · cases e : θ i <;> simp [comparePair,labelProb,Channel.post,ask,render,e,h] <;> ring
  · cases e : θ i <;> cases y <;> cases f : first a b <;>
      simp [comparePair,labelProb,Channel.post,ask,render,e,h,vote,f]

lemma direct (i : I) : comparePair σ (i,some true,some false) = ask σ i := by
  apply extLaw
  funext θ y
  cases e : θ i <;> simp [comparePair,labelProb,ask,e,vote,first]

variable [Fintype I] [Nonempty I]

theorem pair_equivalence (M : Menu (I → Bool)) (n : ℕ) :
    (active (comparePair σ) M n).carrier = (active (ask σ) M n).carrier := by
  apply Set.Subset.antisymm
  · apply active_simulation
    rintro ⟨i,a,b⟩; exact ⟨i,_,render_spec σ i a b⟩
  · apply active_simulation
    intro i
    refine ⟨(i,some true,some false),render (some true) (some false),?_⟩
    rw [direct,← render_spec,direct]

theorem comparison_exact [DecidableEq I] (μ : I → ℝ) (F : I → Menu Bool)
    (hf : ∀ i, Fair (F i)) (n : ℕ) :
    (active (comparePair σ) (Survey.tasks μ F) n).Exact
      (bellman (ask σ) (Survey.tasks μ F) n (uniform (I → Bool))) := by
  unfold Menu.Exact; rw [pair_equivalence]; exact adaptive μ F hf σ n

end Cube
end Goodhart
