import Debate.Costs

/-!
# Sampling with a hidden, persistent set of bad questions

First compile a uniform spot check into public coin flips. Then specialize
it to an arbitrary incidence design of reliable questions. A matching
one-check converse will hold for *any* balanced design, even for reviewers
who use the whole public random seed in deciding what to believe.
-/
noncomputable section
namespace Debate
open Arena Block Finset

namespace Trial
variable {W Q : Type} (truth : W → Bool) (p : Coin)

def sample : {d : ℕ} → (Word d → Trial W) → Trial W
  | 0, f => f (fun i => Fin.elim0 i)
  | _+1, f => .draw half (sample (fun u => f (prepend true u)))
                         (sample (fun u => f (prepend false u)))

lemma sample_cost {d m : ℕ} (f : Word d → Trial W) (h : ∀ u, (f u).turns ≤ m) :
    (sample f).turns ≤ d + m := by
  induction d with
  | zero => simpa [sample] using h (fun i => Fin.elim0 i)
  | succ d ih =>
    rw [sample,turns]
    have a := ih (fun u => f (prepend true u)) (fun _ => h _)
    have b := ih (fun u => f (prepend false u)) (fun _ => h _)
    omega

lemma sample_legal {D : Dispute W Q} {d : ℕ} (f : Word d → Trial W) (h : ∀ u, D.Legal (f u)) :
    D.Legal (sample f) := by
  induction d with
  | zero => exact h _
  | succ d ih => exact .draw _ (ih _ (fun _ => h _)) (ih _ (fun _ => h _))

lemma sample_mean {d : ℕ} (f : Word d → Trial W) (w : W) :
    (sample f).success truth p w = (∑ u, (f u).success truth p w) / 2^d := by
  induction d with
  | zero =>
    rw [sample,Fintype.sum_unique,pow_zero,div_one]; congr 2
  | succ d ih =>
    let e : Bool × Word d ≃ Word (d+1) := Fin.consEquiv (fun _ => Bool)
    rw [sample,success,ih,ih,← e.sum_comp (fun u => (f u).success truth p w),
      Fintype.sum_prod_type,Fintype.sum_bool]
    change avg (1/2) _ _ = ((∑ u, (f (prepend true u)).success truth p w) +
      (∑ u, (f (prepend false u)).success truth p w)) / 2^(d+1)
    rw [pow_succ]; unfold avg; ring

/-- Charge a fixed price for abstention. The verifier can randomize between
abstaining and using the likelihood test; `q` is its participation rate. -/
lemma charged {g : Arena W} (T : Block W) (s : Plan (T.thenPlay g)) (q : Coin) (c : W → Coin) :
    ∃ t : Plan (T.thenPlay (.pick g (.pay c))), ∀ w, risk t w ≤ avg q (risk s w) (c w) := by
  induction T with
  | exit => exact ⟨.mix q s .done,fun _ => le_rfl⟩
  | choose l r ih jh =>
    revert s; rw [thenPlay,thenPlay]; intro s; cases s with | mix a u v =>
    obtain ⟨y,hy⟩ := ih u
    obtain ⟨z,hz⟩ := jh v
    exact ⟨.mix a y z,fun w => (avg_mono a.2 (hy w) (hz w)).trans_eq (by rw [risk]; unfold avg; ring)⟩
  | read I l r ih jh =>
    revert s; rw [thenPlay,thenPlay]; intro s; cases s with | follow u v =>
    obtain ⟨y,hy⟩ := ih u
    obtain ⟨z,hz⟩ := jh v
    refine ⟨.follow y z,fun w => ?_⟩
    obtain ⟨a,ha,e⟩ := (I w).attains (risk y w) (risk z w)
    rw [risk,← e,risk]
    refine (avg_mono ((I w).bounds ha) (hy w) (hz w)).trans ?_
    refine le_trans (le_of_eq ?_) (avg_mono q.2 ((I w).le_worst ha (risk u w) (risk v w)) le_rfl)
    unfold avg; ring

end Trial

namespace Spot
variable {d : ℕ} {H : Type} (good : H → Word d → Bool)

def task : Dispute (Bool × H) (Word d) where
  root w := w.1
  answer w u := if good w.2 u then some w.1 else none

def check : Trial (Bool × H) := Trial.sample (fun u => .inspect ((task good).oriented u true))

lemma legal : (task good).Legal (check good) := Trial.sample_legal _ fun _ => .inspect _ _

lemma turns : (check good).turns ≤ d+1 := Trial.sample_cost _ fun _ => le_rfl

def count (h : H) := (univ.filter (fun u => good h u = true)).card

def yieldAt (p : Coin) (h : H) := (count good h : ℝ) * p.val / 2^d

lemma hit (p : Coin) (w : Bool × H) :
    (check good).success Prod.fst p w = yieldAt good p w.2 := by
  rw [check,Trial.sample_mean]
  have he (u : Word d) : (Trial.inspect ((task good).oriented u true)).success Prod.fst p w =
      if good w.2 u then p.val else 0 := by
    cases h : good w.2 u <;> simp [Trial.success,task,Dispute.oriented,h]
  simp_rw [he]
  rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl

/-- False rejection and false acceptance are priced separately, even when
the judge changes behavior after seeing all previous samples. -/
theorem tests (p e : Coin) (he : 1/2 ≤ e.val) (h : ∀ z, e.val ≤ yieldAt good p z)
    (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((check good).panel Prod.fst p n).Meets (fun w => if w.1 then err e n a b else err e n b a) := by
  exact (meets_iff _ _).mpr ⟨(check good).score _ p e n a b,fun w => Trial.score_risk _ _ _ he w
    ((h _).trans_eq (hit good p w).symm) n ha hb⟩

/-- An explicit charged spot-check protocol, with n inspections at most
and d fair seed bits per check. The charge can depend on the hidden state. -/
theorem review (p e : Coin) (he : 1/2 ≤ e.val) (h : ∀ z, e.val ≤ yieldAt good p z)
    (n : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (q : Coin) (c : Bool × H → Coin) :
    ∃ T : Block (Bool × H), (task good).Access p n T ∧ T.turns ≤ n*(d+1) ∧
      (T.thenPlay (Arena.review Prod.fst c)).Meets (fun w =>
        avg q (if w.1 then err e n a b else err e n b a) (c w)) := by
  let T := series (fun _ => (check good).block Prod.fst p) 0 n
  refine ⟨T,(legal good).series_access p n 0,?_,?_⟩
  · simpa [T,turns_series,Trial.block_turns] using Nat.mul_le_mul_left n (turns good)
  have hs : (T.thenPlay (Arena.decide Prod.fst)).Meets
      (fun w => if w.1 then err e n a b else err e n b a) := by
    unfold T; rw [Trial.play_series]; exact tests good p e he h n ha hb
  obtain ⟨s,hs⟩ := (meets_iff _ _).mp hs
  obtain ⟨t,ht⟩ := Trial.charged T s q c
  exact (meets_iff _ _).mpr ⟨t,fun w => (ht w).trans (avg_mono q.2 (hs w) le_rfl)⟩

end Spot
end Debate
