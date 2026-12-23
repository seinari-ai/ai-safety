import Reflection.Examples

/-! Machine scope. Finite programs compile into `Step`. A fixed-profile factory
for the switch and an endpoint obstruction at threshold 1. -/
noncomputable section
namespace Reflection
namespace Program
variable {Q : Type*}

abbrev State (Q : Type*) := Bool ⊕ (Program Q × Bool)

/-- The flag is the output bit to return on success. -/
def machine : State Q → Step Q (State Q)
  | .inl b => .halt b
  | .inr (.coin p, b) => .toss p (.inl b) (.inl (!b))
  | .inr (.toss p y n, b) => .toss p (.inr (y,b)) (.inr (n,b))
  | .inr (.ask i y n, b) => .ask i (.inr (y,b)) (.inr (n,b))
  | .inr (.negate y, b) => .toss 1 (.inr (y,!b)) (.inr (y,!b))

def steps : Program Q → ℕ
  | .coin _ => 2
  | .toss _ y n | .ask _ y n => max y.steps n.steps + 1
  | .negate y => y.steps + 1

lemma cutoff (p : Program Q) (x : Oracle Q) (a b : Bool) (k : ℕ) (h : p.steps ≤ k) :
    Step.byTime machine x a k (.inr (p,b)) = if b = a then run x p else 1 - run x p := by
  induction p generalizing k b with
  | coin p =>
    cases k with
    | zero => simp [steps] at h
    | succ k =>
      cases k with
      | zero => simp [steps] at h
      | succ k => cases a <;> cases b <;> simp [Step.byTime, machine, mix, run]
  | negate p ih =>
    cases k with
    | zero => simp [steps] at h
    | succ k =>
      rw [Step.byTime]; simp only [machine, mix_one, ih _ k (Nat.succ_le_succ_iff.mp h), run]
      cases a <;> cases b <;> simp
  | toss _ y n iy ih | ask _ y n iy ih =>
    cases k with
    | zero => simp [steps] at h
    | succ k =>
      simp only [steps, Nat.succ_le_succ_iff, max_le_iff] at h
      rw [Step.byTime]
      simp only [machine, iy _ k h.1, ih _ k h.2, run]
      split <;> unfold mix <;> ring

/-- A law identity, for both output bits and at every oracle. -/
theorem compile (p : Program Q) (t : Prob) :
    (p.test t).law = Step.law machine (.inr (p,true)) := by
  suffices he : (p.test t).law.mass = (Step.law machine (.inr (p,true))).mass by
    generalize (p.test t).law = l at *
    generalize Step.law machine (.inr (p,true)) = r at *
    cases l; cases r; congr
  funext x a
  let s : State Q := .inr (p,true)
  have he (k : ℕ) (h : p.steps ≤ k) :
      Step.byTime machine x a k s = (p.test t).law.mass x a := by
    rw [cutoff p x a true k h]; cases a <;> rfl
  refine le_antisymm ((he _ le_rfl).symm.trans_le (le_ciSup (Step.bounded machine x a s) _)) ?_
  apply ciSup_le
  intro n
  exact (Step.monotone_byTime machine x a s (le_max_left n p.steps)).trans_eq
    (he _ (le_max_right _ _))
end Program

open Market
namespace Switch

/-- At a specified oracle x, balance an arbitrary candidate against a
constant coin. The bias is fixed once, not read from the run-time oracle. -/
def factory (P : Code Bool Unit Empty) (x : Oracle Keys) : Program Keys :=
  .toss half (P true) (.negate (.coin ⟨val P x true, (P true).valid x⟩))

theorem machine_at_tie {ε : ℝ} (hε : 0 ≤ ε) (P : Code Bool Unit Empty) (x : Oracle Keys)
    (flat : ∀ w, val P w false = val P x false) (h : |loss P x false true| ≤ 2 * ε) :
    ∃ I : Unit → Query Keys, (setup ε hε).Accurate P I ∧
      Reflective (Sum.elim I (env P)) x ∧
      (I ()).law = Step.law Program.machine (.inr (factory P x,true)) := by
  refine ⟨fun _ => (factory P x).test half, fun e => ⟨rfl, fun w => ⟨by simp [Program.test,
    Query.total], ?_⟩⟩, ?_, Program.compile _ _⟩
  · change |Program.run w (factory P x) - Program.run w ((setup ε hε).experiment P e)| ≤ _
    have hf := flat w
    rw [abs_le, loss] at h
    simp only [factory, experiment, setup, Program.run, mix, half, abs_le, val] at *
    constructor <;> linarith
  · rintro (e | b)
    · change ((factory P x).test half).Honest _ _ _
      rw [Program.honest_test]
      simp only [factory, Program.run, val, mix, half]
      constructor <;> intro <;> exfalso <;> linarith
    · exact nomatch b

theorem machine_iff {ε : ℝ} (hε : 0 ≤ ε) (q : Prob) :
    (setup ε hε).Fits env (fun _ => q) code (fun _ => q) ↔
      ∃ I : Unit → Query Keys, (setup ε hε).Accurate code I ∧
      Reflective (Sum.elim I (env code)) (fun _ => q) ∧
      (I ()).law = Step.law Program.machine (.inr (factory code (fun _ => q),true)) := by
  constructor
  · intro h
    apply machine_at_tie _ _ _ (fun _ => rfl)
    simpa only [Program.run_liar, loss, val, code, Program.run, half, show ∀ z : ℝ, 1/2 - (1-z) = z-1/2 by intro; ring]
      using (profiles hε (fun _ => q)).mp h
  · rintro ⟨I,hI,hr,_⟩
    exact (calibrated_iff _ _ _ _ _).mpr ⟨fun _ => rfl,I,hI,hr⟩
end Switch

namespace Endpoint
abbrev Q := Unit ⊕ Empty
def q : Prob := ⟨3/4, by constructor <;> norm_num⟩
def x : Oracle Q := fun _ => q
def z : Oracle Q := fun _ => 0
def M : Market Bool Unit :=
  ⟨fun _ => false, fun _ => true, fun _ => 1, fun _ => 1/4, by intro; norm_num⟩
def P : Code Bool Unit Empty
  | false => .liar (.inl ())
  | true => .negate (.liar (.inl ()))
def A : Background Bool Unit Empty := fun _ b => nomatch b

lemma y (w : Oracle Q) : (M.compare P ()).law.mass w true = (w (.inl ()) : ℝ) := by
  rw [Market.compare_probability]
  simp only [loss, val, M, P, Program.run, Program.run_liar]
  ring

theorem fits : M.Fits A (fun _ => q) P x := by
  refine ⟨fun _ => rfl, fun e => ?_, fun b => nomatch b⟩
  cases e
  rw [Query.honest_iff_of_total _ _ _ _ (M.compare_total P () x), y]
  norm_num [M, x, q, Market.compare, Market.experiment, Program.test, Query.total]

/-- Under the all-zero oracle, every finite path with positive mass still
    has positive mass under x. Quantitative version, even with real coins. -/
lemma transfer {S : Type*} (m : S → Step Q S) (n : ℕ) (s : S) :
    Step.byTime m z false n s ≤ 4^n * Step.byTime m x false n s := by
  induction n generalizing s with
  | zero => simp [Step.byTime]
  | succ n ih =>
    have h4 : (1 : ℝ) ≤ 4^(n+1) := one_le_pow₀ (by norm_num)
    simp only [Step.byTime]
    cases m s with
    | halt b => cases b <;> simp [h4]
    | toss p u v =>
      have h := mix_mono p (ih u) (ih v)
      rw [pow_succ]
      have hn := mul_nonneg (show (0:ℝ) ≤ 4^n by positivity)
        (mix_nonneg p (Step.nonneg_byTime m x false n u) (Step.nonneg_byTime m x false n v))
      unfold mix at *
      linarith
    | ask i u v =>
      have hn := mul_nonneg (show (0:ℝ) ≤ 4^n by positivity) (Step.nonneg_byTime m x false n u)
      change mix 0 _ _ ≤ 4^(n+1) * mix q _ _
      rw [mix_zero, pow_succ]
      unfold mix q
      dsimp
      linarith [ih v]

/-- Fits implies a total accurate *law* by calibrated_iff, but for this fixed
    query no total accurate instrument generated by any Step has that property. -/
theorem no_machine (I : Unit → Query Q) (h : M.Accurate P I)
    (hr : Reflective (Sum.elim I (A P)) x) {S : Type*} (m : S → Step Q S) (s : S)
    (he : (I ()).law = Step.law m s) : False := by
  obtain ⟨ht, ha⟩ := h ()
  have hz := ha z
  have hx := ha x
  have honest : (I ()).Honest x (.inl ()) 0 := hr (.inl ())
  have must : (I ()).law.mass x false ≤ 0 := by
    by_contra! hpos
    have h1 : ((I ()).threshold : ℝ) = 1 := by rw [ht]; rfl
    have eq := honest.2 (by linarith)
    have hv := congrArg Subtype.val eq
    norm_num [x, q] at hv
  rw [he] at must
  have bound : (I ()).law.mass z false ≤ 0 := by
    rw [he]
    apply ciSup_le
    intro n
    have hn := (le_ciSup (Step.bounded m x false s) n).trans must
    exact (transfer m n s).trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hn)
  rw [y] at hz
  have hc := (abs_le.mp hz.2).2
  change (I ()).law.mass z true - 0 ≤ 1/4 at hc
  linarith [hz.1]

theorem law_not_machine : ∃ I, M.Accurate P I ∧ Reflective (Sum.elim I (A P)) x ∧
    ∀ (S : Type) (m : S → Step Q S) (s : S), (I ()).law ≠ Step.law m s := by
  obtain ⟨_,I,hi,hr⟩ := (calibrated_iff _ _ _ _ _).mp fits
  exact ⟨I,hi,hr,fun _ m s => no_machine I hi hr m s⟩
end Endpoint
end Reflection
