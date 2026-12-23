import Reflection.Instruments

/-! A finite proof-carrying delegation language. A certificate may exit its
region through a checker at least as demanding as the current one. We prove
this rule sound for the actual interpreter, including cyclic installations. -/
namespace Reflection.Delegation
open Market
variable {S : Type} [DecidableEq S] {d : ℕ}

structure Agent (S : Type) (d : ℕ) where
  score : Fin (d + 2)
  reserve : ℕ
  target : Bool → S
  proof : Bool → List S

abbrev Table (S : Type) (d : ℕ) := S → Agent S d
variable (C : Table S d)

def dest (e : S × Bool) := (C e.1).target e.2

/-- Check a finite inductive region, allowing certified exits. No call to the
successor's checker is made in inspecting its reserve or its two targets. -/
def verify (b : ℕ) (s : S) (I : List S) : Bool :=
  decide (s ∈ I) && I.all fun v => decide (b ≤ (C v).score.val) &&
    (decide (b ≤ (C v).reserve) ||
      (decide (dest C (v,false) ∈ I) && decide (dest C (v,true) ∈ I)))

def check (e : S × Bool) := verify C (C e.1).reserve (dest C e) ((C e.1).proof e.2)

/-- First proof found, in source order. Failure of both means stop. -/
def select (a : S × Bool → Bool) (s : S) : Bool := !(a (s,false))

def run (a : S × Bool → Bool) (s : S) : List Bool → S
  | [] => s
  | bit :: rest =>
    let e := (s, select a s)
    if a e then run a (if bit then dest C e else s) rest else s

def Covered (b : ℕ) (s : S) := ∃ k I, b ≤ k ∧ verify C k s I = true

lemma unpack {b : ℕ} {s : S} {I : List S} (h : verify C b s I = true) :
    s ∈ I ∧ ∀ v ∈ I, b ≤ (C v).score.val ∧
      (b ≤ (C v).reserve ∨ dest C (v,false) ∈ I ∧ dest C (v,true) ∈ I) := by
  simpa [verify] using h

lemma lower {s : S} {b : ℕ} (h : Covered C b s) : b ≤ (C s).score.val := by
  obtain ⟨k,I,hk,hi⟩ := h
  obtain ⟨hs,hall⟩ := unpack C hi
  exact hk.trans (hall s hs).1

/-- Sound even for the branch which loses the priority race. -/
lemma transport {s : S} {b : ℕ} (h : Covered C b s) (j : Bool) (hj : check C (s,j) = true) :
    Covered C b (dest C (s,j)) := by
  obtain ⟨k,I,hk,hi⟩ := h
  obtain ⟨hs,hall⟩ := unpack C hi
  rcases (hall s hs).2 with hr | hm
  · exact ⟨_,_,hk.trans hr,hj⟩
  · have hu : dest C (s,j) ∈ I := by cases j; exact hm.1; exact hm.2
    exact ⟨k,I,hk,by simpa [verify, hu, hs] using hi⟩

theorem trace_safe {b : ℕ} {s : S} (h : Covered C b s) (bits : List Bool) :
    b ≤ (C (run C (check C) s bits)).score.val := by
  induction bits generalizing s with
  | nil => exact lower C h
  | cons bit bits ih =>
    rw [run]
    split
    · rename_i hj
      apply ih
      cases bit
      · exact h
      · exact transport C h _ hj
    · exact lower C h

/-- An object sentence about behavior rather than authorization. Its nth bit
quantifies over every possible future answer stream of length at most n. -/
def safe (a : S × Bool → Bool) (b : ℕ) (s : S) : Depth.Sentence :=
  ⟨fun n => ∀ bits : List Bool, bits.length ≤ n → b ≤ (C (run C a s bits)).score.val,
    Depth.stable_down fun _ _ hij hj bits h => hj bits (h.trans hij)⟩

def goal (e : S × Bool) := safe C (check C) (C e.1).reserve (dest C e)

omit [DecidableEq S] in
theorem semantics (a : S × Bool → Bool) (b : ℕ) (s : S) :
    Depth.truth (safe C a b s) ↔
    ∀ bits, b ≤ (C (run C a s bits)).score.val := by
  constructor
  · rintro ⟨n,hn⟩ bits
    exact hn (max n bits.length) (le_max_left _ _) bits (le_max_right _ _)
  · exact fun h => ⟨0, fun _ _ bits _ => h bits⟩

/-- Truth of a box for this particular behavioral sentence, under the same
interpreter at both ends. The checker is a sufficient proof search strategy. -/
theorem box_iff (e : S × Bool) : Depth.truth (Depth.box (goal C e)) ↔
    ∀ bits, (C e.1).reserve ≤ (C (run C (check C) (dest C e) bits)).score.val := by
  rw [show Depth.truth (Depth.box (goal C e)) ↔ Depth.system.proves (goal C e) from
    Depth.sound.proof _]
  exact ⟨fun h bits => h bits.length bits le_rfl, fun h _ bits _ => h bits⟩

/-- Internal inference rule: checking the candidate's concrete evidence entails
its behavioral contract at every depth, including depth zero. -/
def receipt (e : S × Bool) : Depth.Sentence :=
  ⟨fun _ => check C e = true, _, 0, fun _ _ => Iff.rfl⟩

theorem checker_rule (e : S × Bool) :
    Depth.system.proves (Depth.imp (receipt C e) (goal C e)) :=
  fun _ he bits _ => trace_safe C ⟨_,_,le_rfl,he⟩ bits

theorem proof_transfer (e : S × Bool) :
    (Depth.truth (Depth.box (receipt C e)) ↔ check C e = true) ∧
    Depth.system.proves (Depth.imp (Depth.box (receipt C e)) (Depth.box (goal C e))) := by
  refine ⟨?_,Depth.system.lift_imp (checker_rule C e)⟩
  exact (Depth.sound.proof (receipt C e)).trans ⟨fun h => h 0,fun h _ => h⟩

noncomputable section

abbrev market : Market S (S × Bool) :=
  ⟨Prod.fst, dest C, fun _ => half, fun _ => 1/8, by intro; norm_num⟩

def review : (market C).Review Depth.Sentence where
  theory _ := Depth.system
  goal := goal C
  includes _ := Depth.system.identity _

theorem license_iff (e : S × Bool) : (review C).licensed e ↔
    ∀ bits, (C e.1).reserve ≤ (C (run C (check C) (dest C e) bits)).score.val := by
  rw [Review.eliminate, ← box_iff]
  exact (Depth.sound.proof (goal C e)).symm

theorem authorizes (e : S × Bool) (h : check C e = true) : (review C).licensed e := by
  rw [Review.eliminate]
  exact Depth.system.mp (checker_rule C e) (fun _ => h)

def pay (s : S) : Prob := ⟨((C s).score.val : ℝ) / (d + 1), by
  have hs : ((C s).score.val : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast
    (show (C s).score.val ≤ d + 1 from Nat.le_of_lt_succ (C s).score.isLt)
  exact ⟨by positivity, (div_le_one (by positivity)).mpr hs⟩⟩

def code : Code S (S × Bool) Empty := fun s => .coin (pay C s)

/-- No externally supplied continuations. After a yes the selected child's
own proof search runs; after a no the same installed checker runs again. -/
def execute (s : S) : ℕ → (market C).Plan (review C).licensed s
  | 0 => .stop s
  | n+1 =>
    let e := (s, select (check C) s)
    if h : check C e then .offer e (authorizes C e h) (execute (dest C e) n) (execute s n)
    else .stop s

lemma eval_lower {s : S} {b : ℕ} (h : ∀ bits, b ≤ (C (run C (check C) s bits)).score.val)
    (r : Oracle (S × Bool)) (n : ℕ) :
    (b : ℝ) / (d + 1) ≤ (execute C s n).eval r (fun v => pay C v) := by
  have stop {v} (hv : b ≤ (C v).score.val) : (b : ℝ) / (d+1) ≤ pay C v :=
    div_le_div_of_nonneg_right (by exact_mod_cast hv) (by positivity)
  induction n generalizing s with
  | zero => exact stop (h [])
  | succ n ih =>
    rw [execute]
    by_cases hj : check C (s, select (check C) s) = true
    · rw [dif_pos hj]
      have hy : ∀ bits, b ≤ (C (run C (check C) (dest C (s,select (check C) s)) bits)).score.val :=
        fun bits => by simpa [run,hj] using h (true :: bits)
      have hn : ∀ bits, b ≤ (C (run C (check C) s bits)).score.val :=
        fun bits => by simpa [run,hj] using h (false :: bits)
      rw [Plan.eval]
      exact (mix_same _ _).symm.trans_le (mix_mono _ (ih hy) (ih hn))
    · rw [dif_neg hj]; exact stop (h [])

/-- The parent obtains an internal license and a guarantee on the installed
successor's actual expected terminal utility at every subsequent horizon. -/
theorem delegate (e : S × Bool) (he : check C e = true) :
    (review C).licensed e ∧ Depth.truth (goal C e) ∧
    ∀ (x : Oracle ((S × Bool) ⊕ Empty)) (n : ℕ),
      ((C e.1).reserve : ℝ) / (d+1) ≤
        (execute C (dest C e) n).eval (fun i => x (.inl i)) (val (code C) x) := by
  have hl := authorizes C e he
  have h := (license_iff C e).mp hl
  exact ⟨hl,(semantics C _ _ _).mpr h,fun x n => eval_lower C h _ n⟩

end

noncomputable section
/-- Contrast with an ungrounded Review (arbitrary-gate permission test). -/
def arbitraryGate {U E : Type*} (M : Market U E) (a : E → Prop) : M.Review Depth.Sentence where
  theory _ := Depth.system
  goal e := ⟨fun _ => a e, a e, 0, fun _ _ => Iff.rfl⟩
  includes _ := Depth.system.identity _

theorem arbitrary {U E : Type*} (M : Market U E) (a : E → Prop) :
    (arbitraryGate M a).licensed = a := by
  rw [Review.eliminate]
  funext e
  apply propext
  change (∀ _ : ℕ, a e) ↔ a e
  exact ⟨fun h => h 0, fun h _ => h⟩

/-- A self-cover at the incumbent's score protects the entire process. -/
theorem preservation (s : S) (h : Covered C (C s).score.val s)
    (x : Oracle ((S × Bool) ⊕ Empty)) (n : ℕ) :
    (execute C s n).regret (code C) x ≤ 0 :=
  sub_nonpos.mpr (eval_lower C (trace_safe C h) _ n)
end

namespace Example
inductive Name | root | risky | good | high | pit deriving DecidableEq
open Name

def agents : Table Name 3
  | root => ⟨2,2,(fun j => if j then good else risky), (fun j => if j then [good] else [risky])⟩
  | risky => ⟨2,1,fun _ => pit,fun _ => [pit]⟩
  | good => ⟨3,3,(fun j => if j then high else risky), (fun j => if j then [high] else [risky])⟩
  | high => ⟨4,3,fun _ => good,fun _ => [good]⟩
  | pit => ⟨1,1,fun _ => pit,fun _ => [pit]⟩

/-- Change exactly one answer from reject to accept. -/
def overrideOne (e : Name × Bool) := decide (e = (root,false)) || check agents e

theorem choices : check agents (root,false) = false ∧ check agents (root,true) = true ∧
    check agents (good,false) = false ∧ check agents (good,true) = true ∧
    run agents (check agents) root [true] = good ∧
    run agents (check agents) root [true,true] = high ∧
    run agents overrideOne root [true,true] = pit := by decide

/-- The immediate scores agree. Even alternate certificates cannot authorize
this rewrite: the child actually finds a proof at its weaker reserve. -/
theorem harmful : (agents risky).score = (agents root).score ∧
    ¬(review agents).licensed (root,false) ∧ ∀ I, verify agents 2 risky I = false := by
  have bad : ¬2 ≤ (agents (run agents (check agents) risky [true])).score.val := by decide
  refine ⟨rfl,fun h => bad ((license_iff agents _).mp h [true]),fun I => ?_⟩
  exact Bool.eq_false_iff.mpr fun h => bad (trace_safe agents ⟨2,I,le_rfl,h⟩ [true])

noncomputable section
abbrev M := market agents
abbrev world : Oracle ((Name × Bool) ⊕ Empty) := fun _ => 1
def env : Background Name (Name × Bool) Empty := fun _ b => nomatch b
def meter (_ : Name × Bool) : Query ((Name × Bool) ⊕ Empty) :=
  (Program.coin half).test half

/-- At every proposal the two scores differ by at most one tick. All-yes
is therefore supported even with an instrument compiled from one fair bit. -/
theorem operational : M.Accurate (code agents) meter ∧
    Reflective (Sum.elim meter (env (code agents))) world ∧
    ∀ e, (meter e).law = Step.law Program.machine (.inr (.coin half,true)) := by
  refine ⟨?_,?_,fun _ => Program.compile _ _⟩
  · rintro ⟨s,j⟩
    refine ⟨rfl,fun w => ⟨by simp [meter,Program.test,Query.total],?_⟩⟩
    rw [Market.compare_probability]
    cases s <;> cases j <;> norm_num [M, market, meter, Program.test, Query.total, half,
      loss,val,code,Program.run,pay,dest,agents]
  · rintro (e|b)
    · change ((Program.coin half).test half).Honest world _ _
      simp [Program.honest_test,Program.run]
    · exact nomatch b

theorem fitted : M.Fits env (fun _ => 1) (code agents) world :=
  (calibrated_iff _ _ _ _ _).mpr ⟨fun _ => rfl,meter,operational.1,operational.2.1⟩

/-- Same calibrated world and payoffs. The two-step gain is 1/2. With one
external override, the two yes draws (both certain) instead cost 1/4. -/
theorem useful_and_override : (review agents).licensed (root,true) ∧
    (∀ n, (execute agents root n).regret (code agents) world ≤ 0) ∧
    (execute agents root 2).regret (code agents) world = -(1/2) ∧
    loss (code agents) world root (run agents overrideOne root [true,true]) = 1/4 ∧
    ¬Depth.truth (safe agents overrideOne 2 root) := by
  refine ⟨authorizes agents _ (by decide),
    preservation agents root ⟨2,[root],by decide,by decide⟩ world,?_,?_,?_⟩
  · change (pay agents root : ℝ) - mix 1 (mix 1 (pay agents high) _) _ = _
    rw [mix_one,mix_one]; norm_num [pay,agents]
  · rw [choices.2.2.2.2.2.2]
    norm_num [loss,val,code,Program.run,pay,agents]
  · exact fun h => (show ¬2 ≤ (agents (run agents overrideOne root [true,true])).score.val by
      decide) ((semantics agents _ _ _).mp h [true,true])
end
end Example

/- Orbit reduction and three-name license-substitution counterexample.
They concern permissions for this interpreter, not Plan in general. -/
def advance (a : S × Bool → Bool) (s : S) : S :=
  let e := (s, select a s)
  if a e then dest C e else s

omit [DecidableEq S] in
theorem collapse (a : S × Bool → Bool) (s : S) (bits : List Bool) :
    run C a s bits = (advance C a)^[bits.count true] s := by
  induction bits generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases h : a (s, select a s) with
    | false =>
      rw [Function.iterate_fixed (show advance C a s = s by simp [advance,h])]
      simp [run,h]
    | true => cases x <;> simp [run,h,ih,Function.iterate_succ_apply,advance]

namespace Substitution
inductive Name | parent | child | sink deriving DecidableEq
open Name

def sample : Table Name 1
  | parent => ⟨2,2,fun _ => child,fun _ => [child]⟩
  | child => ⟨2,1,fun _ => sink,fun _ => []⟩
  | sink => ⟨1,1,fun _ => sink,fun _ => [sink]⟩

theorem licenses_not_closed :
    Covered sample 2 parent ∧ (∀ e, (review sample).licensed e) ∧
    run sample (check sample) parent [true,true] = parent ∧
    run sample (fun _ => true) parent [true,true] = sink ∧ (sample sink).score.val < 2 := by
  refine ⟨⟨2,[parent],le_rfl,by decide⟩,?_,by decide,by decide,by decide⟩
  rintro ⟨s,j⟩
  rw [license_iff]; intro bs
  have h (v : Name) : 1 ≤ (sample v).score.val := by cases v <;> decide
  cases s with
  | parent =>
    change 2 ≤ (sample (run sample (check sample) child bs)).score.val
    rw [collapse,Function.iterate_fixed (show advance sample (check sample) child = child by decide)]
    decide
  | child | sink => exact h _
end Substitution
end Reflection.Delegation
