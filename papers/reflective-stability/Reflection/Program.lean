import Reflection.Oracle

/-! Probabilistic oracle programs. A query is a name, not the well-founded
syntax of its target: in particular a program can read its own query. -/
noncomputable section
namespace Reflection
open Set
variable {Q S : Type*}

/-- Fresh Bernoulli draw, yes branch first. -/
def mix (p : Prob) (y n : ℝ) := (p : ℝ) * y + (1 - (p : ℝ)) * n

@[simp] lemma mix_same (p : Prob) (x : ℝ) : mix p x x = x := by unfold mix; ring
@[simp] lemma mix_one (y n : ℝ) : mix 1 y n = y := by simp [mix]
@[simp] lemma mix_zero (y n : ℝ) : mix 0 y n = n := by simp [mix]

lemma mix_mono (p : Prob) {y n y' n' : ℝ} (hy : y ≤ y') (hn : n ≤ n') :
    mix p y n ≤ mix p y' n' :=
  add_le_add (mul_le_mul_of_nonneg_left hy p.2.1)
    (mul_le_mul_of_nonneg_left hn (sub_nonneg.mpr p.2.2))

lemma mix_le (p : Prob) {y n b : ℝ} (hy : y ≤ b) (hn : n ≤ b) : mix p y n ≤ b :=
  (mix_mono p hy hn).trans_eq (mix_same _ _)

lemma mix_nonneg (p : Prob) {y n : ℝ} (hy : 0 ≤ y) (hn : 0 ≤ n) : 0 ≤ mix p y n :=
  (mix_same p 0).symm.trans_le (mix_mono p hy hn)

lemma mix_continuous {X : Type*} [TopologicalSpace X] {p : X → Prob} {y n : X → ℝ}
    (hp : Continuous p) (hy : Continuous y) (hn : Continuous n) :
    Continuous fun x => mix (p x) (y x) (n x) := by
  have he := continuous_subtype_val.comp hp
  exact (he.mul hy).add ((continuous_const.sub he).mul hn)

def half : Prob := ⟨1 / 2, by constructor <;> norm_num⟩

/-- Halting mass on each bit is lower semicontinuous. Missing mass can diverge.
The strict inequalities below are exactly the observable finite evidence. -/
structure Law (Q : Type*) where
  mass : Oracle Q → Bool → ℝ
  nonneg : ∀ x b, 0 ≤ mass x b
  subprob : ∀ x, mass x true + mass x false ≤ 1
  open_above : ∀ b t, IsOpen {x | t < mass x b}

structure Query (Q : Type*) where
  law : Law Q
  threshold : Prob

/-- ε measures threshold slack in probability units. A forced answer has
probability one. At an exact or approximate tie the oracle can mix. -/
def Query.Honest (q : Query Q) (x : Oracle Q) (i : Q) (ε : ℝ) : Prop :=
  ((q.threshold : ℝ) + ε < q.law.mass x true → x i = 1) ∧
  (1 - (q.threshold : ℝ) + ε < q.law.mass x false → x i = 0)

def Reflective (m : Q → Query Q) (x : Oracle Q) : Prop := ∀ i, (m i).Honest x i 0

/-- At almost-sure termination this is precisely the two strict threshold tests. -/
theorem Query.honest_iff_of_total (q : Query Q) (x : Oracle Q) (i : Q) (ε : ℝ)
    (h : q.law.mass x true + q.law.mass x false = 1) :
    q.Honest x i ε ↔
    ((q.threshold : ℝ) + ε < q.law.mass x true → x i = 1) ∧
    (q.law.mass x true < (q.threshold : ℝ) - ε → x i = 0) := by
  unfold Honest
  rw [show 1 - (q.threshold : ℝ) + ε < q.law.mass x false ↔
    q.law.mass x true < (q.threshold : ℝ) - ε by constructor <;> intro <;> linarith]

theorem Query.Honest.weaken {q : Query Q} {x : Oracle Q} {i : Q} {ε δ : ℝ}
    (h : q.Honest x i ε) (hle : ε ≤ δ) : q.Honest x i δ :=
  ⟨fun h' => h.1 (by linarith), fun h' => h.2 (by linarith)⟩

private def requests (m : Q → Query Q) : Requests Q where
  yes i := {x | (m i).threshold.val < (m i).law.mass x true}
  no i := {x | 1 - (m i).threshold.val < (m i).law.mass x false}
  yes_open i := (m i).law.open_above _ _
  no_open i := (m i).law.open_above _ _
  disjoint i x h k := by
    simp only [mem_ofPred_eq] at h k
    linarith [(m i).law.subprob x]

/-- Simultaneous existence, even for partial, mutually querying machines. -/
theorem reflective_exists (m : Q → Query Q) : ∃ x, Reflective m x := by
  obtain ⟨x, h⟩ := (requests m).exists_solution
  exact ⟨x, fun i => by simpa only [Query.Honest, add_zero, requests, mem_ofPred_eq] using h i⟩

/-- Fix an arbitrary part of the oracle externally. Every remaining query is
answered reflectively; it can still call the fixed part and itself. -/
theorem reflective_extension (m : Q → Query Q) (fixed : Set Q) (p : Oracle Q) :
    ∃ x, (∀ i ∈ fixed, x i = p i) ∧ (∀ i ∉ fixed, (m i).Honest x i 0) := by
  classical
  let r : Requests Q := {
    yes := fun i => if i ∈ fixed then {x | x i < p i} else (requests m).yes i
    no := fun i => if i ∈ fixed then {x | p i < x i} else (requests m).no i
    yes_open := fun i => by
      split
      · exact isOpen_lt (continuous_apply i) continuous_const
      · exact (requests m).yes_open i
    no_open := fun i => by
      split
      · exact isOpen_lt continuous_const (continuous_apply i)
      · exact (requests m).no_open i
    disjoint := fun i x => by
      by_cases h : i ∈ fixed
      · simp only [if_pos h, mem_ofPred_eq]; exact fun h' => lt_asymm h'
      · simp only [if_neg h]; exact (requests m).disjoint i x }
  obtain ⟨x, hx⟩ := r.exists_solution
  refine ⟨x, fun i hi => ?_, fun i hi => ?_⟩
  · have h := hx i
    simp only [r, if_pos hi, mem_ofPred_eq] at h
    apply le_antisymm
    · exact le_of_not_gt fun lt => lt.not_ge ((h.2 lt).trans_le (show 0 ≤ p i from (p i).2.1))
    · exact le_of_not_gt fun lt => lt.not_ge ((show p i ≤ 1 from (p i).2.2).trans_eq (h.1 lt).symm)
  · simpa only [r, if_neg hi, Query.Honest, add_zero, requests, mem_ofPred_eq] using hx i

/-- A transition of a possibly nonterminating oracle machine. A deterministic
transition is a coin transition with identical children. -/
inductive Step (Q S : Type*) where
  | halt (b : Bool)
  | toss (p : Prob) (yes no : S)
  | ask (i : Q) (yes no : S)

namespace Step
variable (m : S → Step Q S)

/-- Probability of halting with output b within n transitions. -/
def byTime (x : Oracle Q) (b : Bool) : ℕ → S → ℝ
  | 0, _ => 0
  | n + 1, s => match m s with
    | .halt a => if a = b then 1 else 0
    | .toss p y z => mix p (byTime x b n y) (byTime x b n z)
    | .ask i y z => mix (x i) (byTime x b n y) (byTime x b n z)

lemma continuous_byTime (b : Bool) (n : ℕ) (s : S) :
    Continuous fun x => byTime m x b n s := by
  induction n generalizing s with
  | zero => exact continuous_const
  | succ n ih =>
    simp only [byTime]
    cases m s with
    | halt a => exact continuous_const
    | toss p y z => exact mix_continuous continuous_const (ih y) (ih z)
    | ask i y z => exact mix_continuous (continuous_apply i) (ih y) (ih z)

lemma nonneg_byTime (x : Oracle Q) (b : Bool) (n : ℕ) (s : S) : 0 ≤ byTime m x b n s := by
  induction n generalizing s with
  | zero => exact le_rfl
  | succ n ih =>
    rw [byTime]
    cases m s with
    | halt a => dsimp; split <;> simp
    | toss p y z => exact mix_nonneg _ (ih y) (ih z)
    | ask i y z => exact mix_nonneg _ (ih y) (ih z)

lemma monotone_byTime (x : Oracle Q) (b : Bool) (s : S) : Monotone fun n => byTime m x b n s := by
  apply monotone_nat_of_le_succ
  intro n
  induction n generalizing s with
  | zero => exact nonneg_byTime m x b 1 s
  | succ n ih =>
    simp only [byTime]
    cases m s with
    | halt a => exact le_rfl
    | toss p y z => exact mix_mono _ (ih y) (ih z)
    | ask i y z => exact mix_mono _ (ih y) (ih z)

lemma subprob_byTime (x : Oracle Q) (n : ℕ) (s : S) :
    byTime m x true n s + byTime m x false n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp [byTime]
  | succ n ih =>
    have step (p : Prob) (y z : S) :
        mix p (byTime m x true n y) (byTime m x true n z) +
        mix p (byTime m x false n y) (byTime m x false n z) ≤ 1 := by
      have h := mix_le p (ih y) (ih z)
      unfold mix at *; linarith
    rw [byTime, byTime]
    cases m s with
    | halt a => cases a <;> simp
    | toss p y z => exact step p y z
    | ask i y z => exact step (x i) y z

lemma bounded (x : Oracle Q) (b : Bool) (s : S) : BddAbove (range fun n => byTime m x b n s) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  cases b <;> linarith [subprob_byTime m x n s, nonneg_byTime m x true n s,
    nonneg_byTime m x false n s]

/-- No convergence rate and no almost-sure termination hypothesis is needed. -/
def law (s : S) : Law Q where
  mass x b := ⨆ n, byTime m x b n s
  nonneg x b := (nonneg_byTime m x b 0 s).trans (le_ciSup (bounded m x b s) 0)
  subprob x := by
    rw [← le_sub_iff_add_le]
    apply ciSup_le
    intro n
    rw [le_sub_comm]
    apply ciSup_le
    intro k
    rw [le_sub_iff_add_le, add_comm]
    exact (add_le_add (monotone_byTime m x true s (le_max_left n k))
      (monotone_byTime m x false s (le_max_right n k))).trans (subprob_byTime m x _ s)
  open_above b t := by
    have he : {x | t < ⨆ n, byTime m x b n s} = ⋃ n, {x | t < byTime m x b n s} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion]
      constructor
      · intro h
        by_contra! hn
        exact h.not_ge (ciSup_le hn)
      · rintro ⟨n, h⟩; exact h.trans_le (le_ciSup (bounded m x b s) n)
    rw [he]
    exact isOpen_iUnion fun n => isOpen_lt continuous_const (continuous_byTime m b n s)

end Step

/-- A total binary experiment is determined by its continuous yes probability. -/
def Query.total (p : Oracle Q → ℝ) (valid : ∀ x, p x ∈ Icc (0 : ℝ) 1)
    (hc : Continuous p) (t : Prob) : Query Q where
  threshold := t
  law := {
    mass := fun x b => if b then p x else 1 - p x
    nonneg := fun x b => by cases b; exact sub_nonneg.mpr (valid x).2; exact (valid x).1
    subprob := fun x => by simp
    open_above := fun b _ => by
      cases b
      · exact isOpen_lt continuous_const (continuous_const.sub hc)
      · exact isOpen_lt continuous_const hc }

/-- Finite policy source code, with an independent oracle read at each ask. -/
inductive Program (Q : Type*) where
  | coin (p : Prob)
  | toss (p : Prob) (yes no : Program Q)
  | ask (i : Q) (yes no : Program Q)
  | negate (child : Program Q)

namespace Program

def run (x : Oracle Q) : Program Q → ℝ
  | .coin p => p
  | .toss p y n => mix p (run x y) (run x n)
  | .ask i y n => mix (x i) (run x y) (run x n)
  | .negate y => 1 - run x y

lemma valid (p : Program Q) (x : Oracle Q) : run x p ∈ Icc (0 : ℝ) 1 := by
  induction p with
  | coin p => exact p.2
  | toss p y n hy hn => exact ⟨mix_nonneg p hy.1 hn.1, mix_le p hy.2 hn.2⟩
  | ask i y n hy hn => exact ⟨mix_nonneg (x i) hy.1 hn.1, mix_le (x i) hy.2 hn.2⟩
  | negate y hy => exact ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩

lemma continuous (p : Program Q) : Continuous fun x => run x p := by
  induction p with
  | coin p => exact continuous_const
  | toss p y n hy hn => exact mix_continuous continuous_const hy hn
  | ask i y n hy hn => exact mix_continuous (continuous_apply i) hy hn
  | negate y hy => exact continuous_const.sub hy

def test (p : Program Q) (t : Prob) : Query Q :=
  Query.total (fun x => run x p) p.valid p.continuous t

lemma honest_test (p : Program Q) (t : Prob) (x : Oracle Q) (i : Q) (ε : ℝ) :
    (p.test t).Honest x i ε ↔
    ((t : ℝ) + ε < run x p → x i = 1) ∧ (run x p < (t : ℝ) - ε → x i = 0) := by
  exact Query.honest_iff_of_total _ _ _ _ (by simp [test, Query.total])

/-- The diagonal query that negates the oracle's answer to its own test. -/
def liar (i : Q) : Program Q := .ask i (.coin 0) (.coin 1)

@[simp] lemma run_liar (i : Q) (x : Oracle Q) : run x (liar i) = 1 - (x i : ℝ) := by
  simp [liar, run, mix]

theorem liar_iff (i : Q) (x : Oracle Q) (ε : ℝ) (hε : 0 ≤ ε) :
    ((liar i).test half).Honest x i ε ↔ |(x i : ℝ) - 1 / 2| ≤ ε := by
  rw [honest_test, run_liar, abs_le]
  simp only [half]
  constructor
  · rintro ⟨h, k⟩
    constructor
    · by_contra! hn
      have he : (x i : ℝ) = 1 := congrArg Subtype.val (h (by linarith))
      linarith
    · by_contra! hn
      have he : (x i : ℝ) = 0 := congrArg Subtype.val (k (by linarith))
      linarith
  · rintro ⟨h, k⟩; constructor <;> intro <;> exfalso <;> linarith

end Program
end Reflection
