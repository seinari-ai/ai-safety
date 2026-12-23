import Pure.UniversalPrior.HiddenRefine
import Mathlib.Logic.Relation

/-! Support suffices. A shortest route to a violating edge takes at most
n−1 steps. Distinguishing its two continuations takes at most n more. -/
namespace UniversalPrior.Hidden
open Finset Relation
open scoped Classical

section Closure
variable {A : Type} (E : A → A → Prop)

def within (a b : A) : ℕ → Prop
  | 0 => a = b
  | n+1 => within a b n ∨ ∃ t, within a t n ∧ E t b

private theorem bounded [Fintype A] (a b : A) : ReflTransGen E a b ↔ within E a b (Fintype.card A-1) := by
  constructor
  · intro path
    let U (n) := univ.filter (fun t => within E a t n)
    have mem (n t) : t ∈ U n ↔ within E a t n := by simp [U]
    have sub (n) : U n ⊆ U (n+1) := fun t h => (mem _ _).mpr (Or.inl ((mem _ _).mp h))
    have inc : Monotone U := monotone_nat_of_le_succ sub
    have self : a ∈ U 0 := (mem _ _).mpr rfl
    by_contra bad
    have grow (n) (hn : n < Fintype.card A-1) : U n ⊂ U (n+1) := by
      refine ⟨sub n,fun h => bad ((mem _ _).mp (inc hn.le ?_))⟩
      clear bad
      induction path with
      | refl => exact inc (Nat.zero_le _) self
      | tail _ e ih => exact h ((mem _ _).mpr (Or.inr ⟨_,(mem _ _).mp ih,e⟩))
    have card (n) (hn : n ≤ Fintype.card A-1) : n+1 ≤ (U n).card := by
      induction n with
      | zero => exact card_pos.mpr ⟨_,self⟩
      | succ n ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) (card_lt_card (grow n hn)))
    have eq : U (Fintype.card A-1) = univ := eq_of_subset_of_card_le (subset_univ _) (by
      rw [card_univ]; have h := card _ le_rfl; omega)
    exact bad ((mem _ _).mp (eq.symm ▸ mem_univ b))
  · generalize Fintype.card A-1 = n
    induction n generalizing b with
    | zero => intro h; rw [show a = b from h]
    | succ n ih => rintro (h|⟨t,h,e⟩); exact ih _ h; exact (ih t h).tail e
end Closure

variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)
def Edge (s t : S) := ∃ b, 0 < c.step s b t

theorem reach_iff (s t : S) : Reach c s t ↔ within (Edge c) s t (Fintype.card S-1) := by
  rw [← bounded]
  constructor
  · rintro ⟨x,h⟩
    induction x generalizing s with
    | nil =>
      by_cases e : s = t
      · rw [e]
      · simp [kernel,e] at h
    | cons b x ih =>
      rw [kernel] at h
      obtain ⟨u,_,he⟩ := (sum_pos_iff_of_nonneg (f := fun u => c.step s b u * kernel c u x t)
        (fun _ _ => mul_nonneg (step_nonneg _ _ _ _) (kernel_nonneg _ _ _ _))).mp h
      exact .head ⟨b,pos_of_mul_pos_left he (kernel_nonneg _ _ _ _)⟩ (ih u (pos_of_mul_pos_right he (step_nonneg _ _ _ _)))
  · intro h; induction h with
    | refl => exact ⟨[],by simp⟩
    | tail _ e ih => obtain ⟨b,hb⟩ := e; exact onward c ih ⟨[b],by simpa using hb⟩

theorem access_iff (s : S) : Access c s ↔ ∃ t, 0 < c.initial t ∧ Reach c t s := by
  constructor
  · rintro ⟨y,h⟩
    obtain ⟨t,_,he⟩ := (sum_pos_iff_of_nonneg (f := fun t => c.initial t * kernel c t y s)
      (fun _ _ => mul_nonneg (init_nonneg _ _) (kernel_nonneg _ _ _ _))).mp h
    exact ⟨t,pos_of_mul_pos_left he (kernel_nonneg _ _ _ _),y,pos_of_mul_pos_right he (init_nonneg _ _)⟩
  · rintro ⟨t,h,y,hk⟩
    exact ⟨y,(mul_pos h hk).trans_le (single_le_sum (f := fun t => c.initial t * kernel c t y s)
      (fun _ _ => mul_nonneg (init_nonneg _ _) (kernel_nonneg _ _ _ _)) (mem_univ t))⟩

theorem mono_reach (d : Chain S) (he : ∀ s b t, 0 < c.step s b t → 0 < d.step s b t)
    {s t : S} : Reach c s t → Reach d s t := by
  rw [reach_iff,reach_iff,← bounded,← bounded]
  exact ReflTransGen.mono (r := Edge c) (p := Edge d) (fun _ _ ⟨b,h⟩ => ⟨b,he _ _ _ h⟩) _ _

theorem mono_access (d : Chain S) (hi : ∀ t, 0 < c.initial t → 0 < d.initial t)
    (he : ∀ s b t, 0 < c.step s b t → 0 < d.step s b t) {s : S} : Access c s → Access d s := by
  rw [access_iff,access_iff]; exact fun ⟨t,h,r⟩ => ⟨t,hi _ h,mono_reach c d he r⟩

private theorem short_path {s t : S} {k : ℕ} (h : within (Edge c) s t k) {m : ℕ}
    (hs : Short c t m) : Short c s (k+m) := by
  induction k generalizing t m with
  | zero => rw [show s = t from h,zero_add]; exact hs
  | succ k ih =>
    rcases h with h|⟨u,h,b,hb⟩
    · obtain ⟨x,y,le,e,ne,p,q⟩ := ih h hs
      exact ⟨x,y,by omega,e,ne,p,q⟩
    · obtain ⟨x,y,le,e,ne,p,q⟩ := hs
      rw [Nat.succ_add]; exact ih h (m := m+1) ⟨b::x,b::y,by simp [le],by simp [e],by simp [ne],push c hb p,push c hb q⟩

theorem split_iff (s : S) : Split c s ↔ Short c s (2*Fintype.card S-1) := by
  constructor
  · intro h
    obtain ⟨t,ht,hs⟩ := short_origin c h
    have n : 0 < Fintype.card S := Fintype.card_pos_iff.mpr ⟨s⟩
    rw [show 2*Fintype.card S-1 = Fintype.card S-1 + Fintype.card S by omega]
    exact short_path c ((reach_iff c s t).mp ht) hs
  · rintro ⟨x,y,_,e,ne,p,q⟩; exact ⟨x,y,e,ne,p,q⟩

theorem branch_short : Branch c ↔ ∃ t, Access c t ∧ Closed c t ∧ Short c t (Fintype.card S) := by
  constructor
  · rintro ⟨s,ha,hc,hs⟩
    obtain ⟨t,ht,h⟩ := short_origin c hs
    obtain ⟨u,hu,r⟩ := (access_iff c s).mp ha
    exact ⟨t,(access_iff c t).mpr ⟨u,hu,onward c r ht⟩,fun v g => onward c (hc v (onward c ht g)) ht,h⟩
  · rintro ⟨s,a,h,x,y,_,e,ne,p,q⟩; exact ⟨s,a,h,x,y,e,ne,p,q⟩

theorem mono_future (d : Chain S) (he : ∀ s b t, 0 < c.step s b t → 0 < d.step s b t)
    {s : S} {x : Word} (h : 0 < future c s x) : 0 < future d s x := by
  induction x generalizing s with
  | nil => simp
  | cons b x ih => obtain ⟨t,hb,hx⟩ := pop c h; exact push d (he s b t hb) (ih hx)

theorem mono_split (d : Chain S) (he : ∀ s b t, 0 < c.step s b t → 0 < d.step s b t)
    {s : S} : Split c s → Split d s := by
  rintro ⟨x,y,e,ne,p,q⟩; exact ⟨x,y,e,ne,mono_future c d he p,mono_future c d he q⟩

theorem same_branch (d : Chain S) (hi : ∀ t, 0 < c.initial t ↔ 0 < d.initial t)
    (he : ∀ s b t, 0 < c.step s b t ↔ 0 < d.step s b t) : Branch c ↔ Branch d := by
  have e : Edge c = Edge d := by ext; simp only [Edge,he]
  have f (t) : Split c t ↔ Split d t := ⟨mono_split c d (fun _ _ _ => (he _ _ _).mp),mono_split d c (fun _ _ _ => (he _ _ _).mpr)⟩
  simp only [Branch,Closed,access_iff,reach_iff,e,f,hi]

#print axioms reach_iff
#print axioms split_iff
#print axioms branch_short
#print axioms same_branch
end UniversalPrior.Hidden
