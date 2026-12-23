import Pure.UniversalPrior.HiddenGraph
import Pure.UniversalPrior.HiddenDiagonal

/-! A one-way ladder. Every state has a zero loop. Alternate positive
probes enable the one loop, then the edge to the next state. -/
namespace UniversalPrior.Hidden
open Finset
variable {n : ℕ} {p : ℕ → Prop} {c : Chain (Fin (n+1))}

structure Ladder (p : ℕ → Prop) (c : Chain (Fin (n+1))) : Prop where
  init : ∀ i, 0 < c.initial i ↔ i.val = 0
  one : ∀ i j, 0 < c.step i true j ↔ i = j ∧ p (2*i.val)
  zero : ∀ i j, 0 < c.step i false j ↔ i = j ∨ j.val = i.val+1 ∧ p (2*i.val+1)

namespace Ladder

theorem route (h : Ladder p c) {i j} (r : Reach c i j) :
    i = j ∨ i.val < j.val ∧ p (2*i.val+1) ∧
      ∀ k, i ≤ k → k ≤ j → Reach c k j := by
  obtain ⟨x,hx⟩ := r
  induction x generalizing i with
  | nil => by_cases e : i = j; exact .inl e; simp [kernel,e] at hx
  | cons b x ih =>
    have reach : Reach c i j := ⟨_,hx⟩
    rw [kernel] at hx
    obtain ⟨u,_,hu⟩ := (sum_pos_iff_of_nonneg (f := fun u => c.step i b u * kernel c u x j)
      (fun u _ => mul_nonneg (step_nonneg _ _ _ _) (kernel_nonneg _ _ _ _))).mp hx
    have st := pos_of_mul_pos_left hu (kernel_nonneg _ _ _ _)
    have rt := ih (pos_of_mul_pos_right hu (step_nonneg _ _ _ _))
    cases b with
    | true => rw [(h.one _ _).mp st |>.1]; exact rt
    | false =>
      rcases (h.zero _ _).mp st with rfl | ⟨e,hp⟩
      · exact rt
      · refine .inr ⟨by rcases rt with rfl|⟨l,_⟩ <;> omega,hp,fun k l u' => ?_⟩
        by_cases ik : i = k
        · exact ik ▸ reach
        rcases rt with rfl|⟨_,_,path⟩
        · have eq : k = u := by omega
          exact ⟨[],by rw [eq]; simp⟩
        · exact path k (by omega) u'

theorem single (h : Ladder p c) : ∃ t, Access c t ∧ ∀ s, Access c s → Reach c s t := by
  classical
  let F := univ.filter (Access c)
  have zero : Access c 0 := ⟨[],by rw [flow_nil]; exact (h.init 0).mpr rfl⟩
  obtain ⟨t,ht,hm⟩ := exists_max_image F id ⟨0,mem_filter.mpr ⟨mem_univ _,zero⟩⟩
  have ac := (mem_filter.mp ht).2
  refine ⟨t,ac,fun s hs => ?_⟩
  have le : s ≤ t := hm s (mem_filter.mpr ⟨mem_univ _,hs⟩)
  obtain ⟨j,hj,r⟩ := (access_iff c t).mp ac
  have jl : j ≤ s := by have := (h.init _).mp hj; omega
  rcases h.route r with rfl | ⟨_,_,path⟩
  · exact (le_antisymm le jl).symm ▸ r
  · exact path s jl le

theorem closed (h : Ladder p c) (cut : ¬p (2*n+1)) (i) : Closed c i ↔ ¬p (2*i.val+1) := by
  constructor
  · intro hc hi
    have lt : i.val < n := by by_contra! e; exact cut (by rwa [show n = i.val by omega])
    let j : Fin (n+1) := ⟨i.val+1,by omega⟩
    have reach : Reach c i j := ⟨[false],by rw [kernel_bit]; exact (h.zero _ _).mpr (.inr ⟨rfl,hi⟩)⟩
    have : j.val = i.val+1 := rfl
    rcases h.route (hc j reach) with e|⟨l,_⟩ <;> omega
  · intro hp j r
    rcases h.route r with rfl|⟨_,he,_⟩
    · exact ⟨[],by simp⟩
    · exact (hp he).elim

theorem access (h : Ladder p c) (nest : ∀ m, p (m+1) → p m) {i : Fin (n+1)} (hp : p (2*i.val)) : Access c i := by
  by_cases e : i.val = 0
  · exact ⟨[],by rw [flow_nil]; exact (h.init _).mpr e⟩
  let j : Fin (n+1) := ⟨i.val-1,by omega⟩
  have l : i.val = j.val+1 := by dsimp [j]; omega
  obtain ⟨y,hy⟩ := access h nest (i := j) (nested_before nest (by omega) hp)
  have hs : 0 < c.step j false i := (h.zero _ _).mpr (.inr ⟨l,nested_before nest (by omega) hp⟩)
  refine ⟨y++[false],?_⟩; rw [flow_append]; simp only [kernel_bit]
  exact (mul_pos hy hs).trans_le (single_le_sum (f := fun v => flow c y v * c.step v false i)
    (fun _ _ => mul_nonneg (flow_nonneg _ _ _) (step_nonneg _ _ _ _)) (mem_univ j))
termination_by i.val
decreasing_by omega

theorem branch (h : Ladder p c) (nest : ∀ m, p (m+1) → p m) (cut : ¬p (2*n+1)) :
    Branch c ↔ ∃ i : ℕ, p (2*i) ∧ ¬p (2*i+1) := by
  rw [predictive_iff]; constructor
  · rintro ⟨i,_,hc,hn⟩
    have no := (h.closed cut _).mp hc
    refine ⟨i.val,?_,no⟩
    by_contra bad
    have same {b t} (ht : 0 < c.step i b t) : b = false ∧ i = t := by
      cases b
      · exact ⟨rfl,((h.zero _ _).mp ht).resolve_right fun he => no he.2⟩
      · exact (bad ((h.one _ _).mp ht).2).elim
    apply hn; intro b t d u ht hu
    obtain ⟨rfl,rfl⟩ := same ht; obtain ⟨rfl,rfl⟩ := same hu
    exact ⟨rfl,fun _ => rfl⟩
  · rintro ⟨i,hi,hf⟩
    have l : i ≤ n := by by_contra! e; exact cut (nested_before nest (by omega) hi)
    let j : Fin (n+1) := ⟨i,by omega⟩
    refine ⟨j,h.access nest (i := j) hi,(h.closed cut _).mpr hf,fun hu => ?_⟩
    exact Bool.false_ne_true (hu false j true j ((h.zero _ _).mpr (.inl rfl))
      ((h.one _ _).mpr ⟨rfl,hi⟩)).1

#print axioms branch
end Ladder
end UniversalPrior.Hidden
