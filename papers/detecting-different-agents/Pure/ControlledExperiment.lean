import Pure.ControlledHorizon

/-! A bounded event test can choose each intervention from the previous
responses, stop early, and report one bit. Randomness is a common law on
deterministic trees, i.e. the independent random tape is drawn in advance.
We work with unnormalized prefix probabilities throughout. -/
namespace Controlled
open Finset
noncomputable section
variable {A B S U : Type} [Fintype B] [Fintype S] [Fintype U]

inductive Test (A B : Type) : ℕ → Type where
  | stop {k : ℕ} : Bool → Test A B k
  | ask {k : ℕ} : A → (B → Test A B k) → Test A B (k+1)

/-- Positive normalized averaging includes arbitrary correlations between
random choices at different nodes of the experiment. -/
structure Experiment (A B : Type) (k : ℕ) where
  avg : (Test A B k → ℝ) →ₗ[ℝ] ℝ
  pos : ∀ f, (∀ t, 0 ≤ f t) → 0 ≤ avg f
  total : avg 1 = 1

variable {k : ℕ}

def Test.pure (t : Test A B k) : Experiment A B k :=
  ⟨LinearMap.proj t,fun _ h => h _,rfl⟩

namespace Machine
variable (P : Machine A B S) (Q : Machine A B U)

@[simp] theorem law_nil : P.law [] = 1 := by
  change P.initial ⬝ᵥ (1 : S → ℝ) = 1
  simpa [dotProduct] using P.initial_sum

theorem law_nonneg (w) : 0 ≤ P.law w := by
  have nn (s) : 0 ≤ column P.act 1 w s := by
    induction w generalizing s with
    | nil => exact zero_le_one
    | cons x w ih => exact sum_nonneg fun t _ => mul_nonneg (P.edge_nn _ _ _ _) (ih t)
  exact sum_nonneg fun s _ => mul_nonneg (P.initial_nn s) (nn s)

theorem law_step (u : List (A × B)) (a : A) : ∑ b, P.law (u++[(a,b)]) = P.law u := by
  have mass : ∑ b, column P.act 1 (u++[(a,b)]) = column P.act 1 u := by
    induction u with
    | nil =>
      funext s; rw [sum_apply]
      change ∑ b, ∑ t, P.edge a b s t * (1:ℝ) = 1
      simp only [mul_one,P.edge_sum]
    | cons x u ih =>
      simp only [List.cons_append,column,← map_sum,ih]
  unfold law; rw [← map_sum,mass]

theorem law_le (u : List (A × B)) (x : A × B) : P.law (u++[x]) ≤ P.law u := by
  have h := single_le_sum (f := fun b => P.law (u++[(x.1,b)])) (fun _ _ => P.law_nonneg _) (mem_univ x.2)
  exact h.trans_eq (P.law_step u x.1)

/-- Probability of the reporting event within the subtree, already
multiplied by the chance of the transcript leading to that subtree. -/
def accept : {n : ℕ} → Test A B n → List (A × B) → ℝ
  | _, .stop yes, u => if yes then P.law u else 0
  | _, .ask a next, u => ∑ b, accept (next b) (u++[(a,b)])

def report (e : Experiment A B k) := e.avg (fun t => P.accept t [])

theorem accept_bounds (t : Test A B k) (u) : 0 ≤ P.accept t u ∧ P.accept t u ≤ P.law u := by
  induction t generalizing u with
  | stop y => cases y <;> simp [accept,P.law_nonneg]
  | ask a next ih =>
    rw [accept]
    exact ⟨sum_nonneg fun b _ => (ih b _).1,(sum_le_sum fun b _ => (ih b _).2).trans_eq (P.law_step u a)⟩

theorem report_bounds (e : Experiment A B k) : 0 ≤ P.report e ∧ P.report e ≤ 1 := by
  refine ⟨e.pos _ (fun t => (P.accept_bounds t []).1),?_⟩
  have h := e.pos (1 - (fun t => P.accept t [])) (fun t => sub_nonneg.mpr
    ((P.accept_bounds t []).2.trans_eq P.law_nil))
  rw [map_sub,e.total] at h; exact sub_nonneg.mp h

/-- A fixed word event can be tested by following its prescribed inputs.
After a mismatched response the event is already false. -/
theorem word_test (w : List (A × B)) (h : w.length ≤ k) : ∃ t : Test A B k,
    ∀ {V : Type} [Fintype V] (M : Machine A B V) (u), M.accept t u = M.law (u++w) := by
  classical
  induction w generalizing k with
  | nil => exact ⟨.stop true,fun _ _ => by simp [accept]⟩
  | cons x w ih =>
    cases k with
    | zero => simp at h
    | succ k =>
      obtain ⟨t,ht⟩ := ih (Nat.le_of_succ_le_succ h)
      refine ⟨.ask x.1 (fun b => if b = x.2 then t else .stop false),?_⟩
      intro V _ M u
      rw [accept,sum_eq_single x.2]
      · simp [ht]
      · intro b _ ne; simp [ne,accept]
      · simp

theorem adaptive_iff : (∃ e : Experiment A B k, P.report e ≠ Q.report e) ↔
    ∃ w : List (A × B), w.length ≤ k ∧ P.law w ≠ Q.law w := by
  constructor
  · rintro ⟨e,h⟩
    by_contra! same
    have agree {j : ℕ} (t : Test A B j) (u : List (A × B)) (hu : u.length + j ≤ k) :
        P.accept t u = Q.accept t u := by
      induction t generalizing u with
      | stop y => simp only [accept,same u (by omega)]
      | ask a next ih =>
        rw [accept,accept]; exact sum_congr rfl fun b _ => ih b _ (by simp; omega)
    exact h (congrArg e.avg (funext fun t => agree t [] (by simp)))
  · rintro ⟨w,hw,ne⟩
    obtain ⟨t,ht⟩ := word_test w hw
    refine ⟨t.pure,?_⟩
    change P.accept t [] ≠ Q.accept t []
    simpa only [ht,List.nil_append] using ne

theorem adaptive_horizon (e : Experiment A B k) (hne : P.report e ≠ Q.report e) :
    ∃ w : List (A × B), w.length ≤ k ∧ w.length < P.rank Q ∧
      w.length ≤ Fintype.card S + Fintype.card U - 1 ∧ P.law w ≠ Q.law w := by
  obtain ⟨w,hw,n⟩ := (adaptive_iff P Q).mp ⟨e,hne⟩
  obtain ⟨u,hu,hr,d⟩ := P.distinguish Q n
  exact ⟨u,hu.trans hw,hr,Nat.le_sub_one_of_lt (hr.trans_le (P.rank_le Q)),d⟩

/-- At the first distinction both histories have the same positive mass;
the new response has different conditional probability. -/
theorem first_conditional (u : List (A × B)) (x : A × B)
    (hne : P.law (u++[x]) ≠ Q.law (u++[x]))
    (h : ∀ w : List (A × B), w.length ≤ u.length → P.law w = Q.law w) :
    P.law u = Q.law u ∧ 0 < P.law u ∧
      P.law (u++[x])/P.law u ≠ Q.law (u++[x])/Q.law u := by
  have e := h u le_rfl
  have p : 0 < P.law u := by
    by_contra! z
    have a := le_antisymm ((P.law_le u x).trans z) (P.law_nonneg _)
    have b := le_antisymm ((Q.law_le u x).trans (e.ge.trans z)) (Q.law_nonneg _)
    exact hne (a.trans b.symm)
  exact ⟨e,p,by rw [← e,ne_eq,div_left_inj' p.ne']; exact hne⟩

/-- Any full-support design on length-k input strings, with the inputs
recorded. Cancelling its known positive masses recovers the length-k word
law; marginalizing one imposed input at a time recovers all shorter tests. -/
theorem design_iff (a : A) (weight : List A → ℝ)
    (pos : ∀ u : List A, u.length = k → 0 < weight u) :
    (∀ w : List (A × B), w.length = k →
      weight (w.map Prod.fst) * P.law w = weight (w.map Prod.fst) * Q.law w) ↔
      ∀ e : Experiment A B k, P.report e = Q.report e := by
  have eq : (∀ e : Experiment A B k, P.report e = Q.report e) ↔
      ∀ w : List (A × B), w.length ≤ k → P.law w = Q.law w := by
    simpa only [not_exists,not_and,not_not] using not_congr (adaptive_iff (k := k) P Q)
  rw [eq]
  refine ⟨fun h w hw => ?_,fun h w hw => by rw [h w hw.le]⟩
  suffices ∀ j, ∀ u : List (A × B), u.length+j = k → P.law u = Q.law u from
    this (k-w.length) w (by omega)
  intro j
  induction j with
  | zero =>
    intro u hu
    exact mul_left_cancel₀ (pos _ (by simpa using hu)).ne' (h u (by omega))
  | succ j ih =>
    intro u hu
    rw [← P.law_step u a,← Q.law_step u a]
    exact sum_congr rfl fun b _ => ih _ (by simp; omega)

#print axioms design_iff
#print axioms adaptive_iff
#print axioms adaptive_horizon
#print axioms first_conditional
end Machine
end
end Controlled
