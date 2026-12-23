import Control.Debate
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Finite distributions and full-history behavioral responses. The same law of
contingent tapes must work against every adaptive test, including early stops. -/
noncomputable section
namespace Control
namespace Law

variable {K X Y : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Split two masses, including the case where neither branch is reached. -/
private lemma splitMass {a b : K} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∃ t : Coin K, ∀ u v : K, a*u + b*v = (a+b) * (t.val*u + (1-t.val)*v) := by
  rcases (add_nonneg ha hb).eq_or_lt with h | h
  · exact ⟨⟨0, le_rfl, zero_le_one⟩, by simp [show a = 0 by linarith, show b = 0 by linarith]⟩
  refine ⟨⟨a/(a+b), div_nonneg ha h.le, (div_le_one h).mpr (by simpa using hb)⟩, ?_⟩
  intro u v
  dsimp
  field_simp
  ring

/-- Convert a finite probability vector to a sampler. The ambient type may be
infinite. A tail of zero total mass needs no division by zero. -/
theorem ofWeights (s : Finset X) (w : X → K) (hw : ∀ x ∈ s, 0 ≤ w x) (hs : ∑ x ∈ s, w x = 1) :
    ∃ μ : Law K X, ∀ f, μ.avg f = ∑ x ∈ s, w x * f x := by
  classical
  suffices aux : ∀ t : Finset X, t ⊆ s → t.Nonempty → 0 ≤ ∑ x ∈ t, w x ∧
      ∃ μ : Law K X, ∀ f, ∑ x ∈ t, w x * f x = (∑ x ∈ t, w x) * μ.avg f by
    obtain ⟨_, μ, h⟩ := aux s (Finset.Subset.refl _) (by by_contra! e; simp [e] at hs)
    exact ⟨μ, fun f => by simpa [hs] using (h f).symm⟩
  intro t hsub ht
  induction t using Finset.induction_on with
  | empty => simp at ht
  | @insert x t hx ih =>
    obtain ⟨hxs, hts⟩ := Finset.insert_subset_iff.mp hsub
    have h := hw x hxs
    rcases t.eq_empty_or_nonempty with e | he
    · subst t; exact ⟨by simpa using h, .pure x, by simp⟩
    obtain ⟨hn, μ, hμ⟩ := ih hts he
    obtain ⟨c, hc⟩ := splitMass h hn
    rw [Finset.sum_insert hx]
    refine ⟨add_nonneg h hn, .mix c (.pure x) μ, fun f => ?_⟩
    rw [Finset.sum_insert hx, hμ, hc, avg_mix, avg_pure]

/-- Recover a finite probability vector with the same expectation functional.
This counts repeated leaves by their combined probability. -/
theorem toWeights (μ : Law K X) : ∃ (s : Finset X) (w : X → K),
    (∀ x, 0 ≤ w x) ∧ (∀ x ∉ s, w x = 0) ∧ (∑ x ∈ s, w x) = 1 ∧
    ∀ f, μ.avg f = ∑ x ∈ s, w x * f x := by
  classical
  let mass (ν : Law K X) (x : X) := ν.avg fun y => if y = x then 1 else 0
  suffices aux : ∃ s : Finset X, ∀ t : Finset X, s ⊆ t → ∀ f,
      μ.avg f = ∑ x ∈ t, mass μ x * f x by
    obtain ⟨s, h⟩ := aux
    have e := h s (Finset.Subset.refl _)
    refine ⟨s, mass μ, fun x => μ.ge (by intro y; split <;> simp), ?_,
      by simpa using (e fun _ => 1).symm, e⟩
    intro x hx
    simpa [mul_ite, hx] using e (fun y => if y = x then 1 else 0)
  induction μ with
  | pure x =>
    refine ⟨{x}, fun t ht f => ?_⟩
    have h : x ∈ t := ht (by simp)
    simp [mass, ite_mul, h]
  | mix c l r hl hr =>
    obtain ⟨s, hs⟩ := hl
    obtain ⟨u, hu⟩ := hr
    refine ⟨s ∪ u, fun t ht f => ?_⟩
    rw [avg_mix, hs t (Finset.union_subset_iff.mp ht).1, hu t (Finset.union_subset_iff.mp ht).2]
    simp only [mass, avg_mix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

/-- Posterior sampling in unnormalized form. On a null event the posterior
can be arbitrary, and the identity still holds. -/
theorem reweight (μ : Law K X) (w : X → K) (hw : ∀ x, 0 ≤ w x) :
    ∃ ν : Law K X, ∀ f, μ.avg (fun x => w x * f x) = μ.avg w * ν.avg f := by
  induction μ with
  | pure x => exact ⟨.pure x, fun _ => rfl⟩
  | mix c l r hl hr =>
    obtain ⟨u, hu⟩ := hl
    obtain ⟨v, hv⟩ := hr
    obtain ⟨t, ht⟩ := splitMass (mul_nonneg c.property.1 (l.ge hw))
      (mul_nonneg (sub_nonneg.mpr c.property.2) (r.ge hw))
    refine ⟨.mix t u v, fun f => ?_⟩
    simp only [avg_mix, hu, hv, ← mul_assoc]
    exact ht _ _

/-- Disintegrate a joint law over a finite observation, using one posterior
for every test. The observation need not cover all of `X`. -/
theorem disintegrate [Finite X] (μ : Law K Y) (g : Y → X) :
    ∃ ν : X → Law K Y, ∀ f : X → Y → K,
      μ.avg (fun y => f (g y) y) = μ.avg (fun y => (ν (g y)).avg (f (g y))) := by
  classical
  let := Fintype.ofFinite X
  let w (x : X) (y : Y) : K := if g y = x then 1 else 0
  have partition (f : X → Y → K) :
      μ.avg (fun y => f (g y) y) = ∑ x, μ.avg (fun y => w x y * f x y) := by
    induction μ with
    | pure y => simp [w, ite_mul]
    | mix c l r hl hr =>
      simp only [avg_mix, Finset.sum_add_distrib, ← Finset.mul_sum, hl, hr]
  choose ν h using fun x => μ.reweight (w x) (by intro y; unfold w; split <;> simp)
  refine ⟨ν, fun f => ?_⟩
  rw [partition f, partition (fun x _ => (ν x).avg (f x))]
  exact Finset.sum_congr rfl fun x _ => by rw [h, h, Law.const]

omit [IsStrictOrderedRing K] in
/-- Sample one entry per possible question. We need the marginal at each
question, since issuing a question leaves this node forever. -/
theorem table [Finite X] [Nonempty Y] (m : X → Law K Y) :
    ∃ μ : Law K (X → Y), ∀ x f, μ.avg (fun t => f (t x)) = (m x).avg f := by
  classical
  let := Fintype.ofFinite X
  suffices aux : ∀ s : Finset X, ∃ μ : Law K (X → Y), ∀ x ∈ s, ∀ f,
      μ.avg (fun t => f (t x)) = (m x).avg f by
    obtain ⟨μ, h⟩ := aux Finset.univ
    exact ⟨μ, fun x => h x (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨.pure (fun _ => Classical.arbitrary _), by simp⟩
  | @insert x s hx ih =>
    obtain ⟨μ, h⟩ := ih
    refine ⟨(m x).bind fun y => μ.map fun t z => if z = x then y else t z, ?_⟩
    intro z hz f
    rcases Finset.mem_insert.mp hz with rfl | hs
    · simp
    · simp [show z ≠ x by rintro rfl; contradiction, h z hs]

end Law

namespace Debate

variable {Q : Type} {n : ℕ} {p : Coin ℝ} {z : Bool} {S : Q → Bool}

/-- Probability of answering `true`, with the accuracy floor imposed exactly
on separating questions. `z` is the true side. -/
structure Response (p : Coin ℝ) (z good : Bool) where
  yes : Coin ℝ
  accurate : good = true → p.val ≤ if z then yes.val else 1 - yes.val

/-- A node for every history of (question, answer) pairs. The branches under
`q` correspond to the observed answers true and false, in that order. -/
def Kernel (p : Coin ℝ) (S : Q → Bool) (z : Bool) : ℕ → Type
  | 0 => Unit
  | m+1 => (q : Q) → Response p z (S q) × Kernel p S z m × Kernel p S z m

/-- Real terminal rewards let one test the whole transcript distribution.
Each leaf may specify its own reward, even when verdicts are equal. -/
def Kernel.eval : {n : ℕ} → Plan Q ℝ n → Kernel p S z n → ℝ
  | _, .stop a, _ => a
  | _, .ask q y r, k => blend (k q).1.yes (eval y (k q).2.1) (eval r (k q).2.2)

def tapeEval (p : Coin ℝ) (S : Q → Bool) (z : Bool) : {n : ℕ} → Plan Q ℝ n → Tape Q n → ℝ
  | _, .stop a, _ => a
  | _, .ask q y r, t => reply p z (S q) (t q).1
      (tapeEval p S z y (t q).2.1) (tapeEval p S z r (t q).2.2)

/-- Specialize the transcript test to the original debate payoff. -/
def verdictTest (z : Bool) : {n : ℕ} → Plan Q Bool n → Plan Q ℝ n
  | _, .stop a => .stop (if a = z then 1 else 0)
  | _, .ask q y r => .ask q (verdictTest z y) (verdictTest z r)

lemma eval_verdict (a : Plan Q Bool n) (t : Tape Q n) :
    tapeEval p S z (verdictTest z a) t = run p S z a t := by
  induction a with
  | stop => rfl
  | ask q y r hy hr => simp only [verdictTest, tapeEval, run, hy, hr]

/-- Interpolate the endpoint modes. At p = 1 both residual masses are zero;
`splitMass` still gives a legal mixing coin. -/
theorem Response.modes {good : Bool} (c : Response p z good) :
    ∃ μ : Law ℝ Bool, ∀ y r, μ.avg (fun b => reply p z good b y r) = blend c.yes y r := by
  cases good with
  | false => exact ⟨.mix c.yes (.pure true) (.pure false), fun _ _ => rfl⟩
  | true =>
    let a := if z then c.yes.val else 1 - c.yes.val
    have ha : a ≤ 1 := by unfold a; split; exact c.yes.property.2; simpa using c.yes.property.1
    obtain ⟨t, h⟩ := Law.splitMass (sub_nonneg.mpr (show p.val ≤ a from c.accurate rfl))
      (sub_nonneg.mpr ha)
    refine ⟨.mix t (.pure true) (.pure false), fun y r => ?_⟩
    have e : a = t.val + (1 - t.val) * p.val := by linarith only [h 1 0]
    cases z <;> simp only [a, Bool.false_eq_true, if_true, if_false] at e <;>
      simp only [reply, Law.avg_mix, Law.avg_pure, Bool.false_eq_true, if_true, if_false, blend] <;>
      linarith only [congrArg (fun x => x*y) e, congrArg (fun x => x*r) e]

private lemma avg_reply {good : Bool} (b : Bool) (u v : Law ℝ (Tape Q n))
    (f g : Tape Q n → ℝ) :
    (u.prod v).avg (fun t => reply p z good b (f t.1) (g t.2)) =
      reply p z good b (u.avg f) (v.avg g) := by
  cases good <;> cases b <;> cases z <;> simp [reply, blend, Law.affine]

/-- One presampled tape law, independent of the test. The table contains the
mode and both continuation tapes for each possible next question. -/
theorem Kernel.toLaw [Finite Q] (k : Kernel p S z n) :
    ∃ μ : Law ℝ (Tape Q n), ∀ a, μ.avg (tapeEval p S z a) = Kernel.eval a k := by
  induction n with
  | zero =>
    refine ⟨.pure (), ?_⟩
    rintro ⟨a⟩; rfl
  | succ n ih =>
    choose modes hm using fun q => (k q).1.modes
    choose yes hy using fun q => ih (k q).2.1
    choose no hn using fun q => ih (k q).2.2
    obtain ⟨μ, hμ⟩ := Law.table fun q => (modes q).prod ((yes q).prod (no q))
    refine ⟨μ, ?_⟩
    intro a
    cases a with
    | stop a => exact μ.const a
    | ask q y r =>
      let F := fun (e : Bool × Tape Q n × Tape Q n) =>
        reply p z (S q) e.1 (tapeEval p S z y e.2.1) (tapeEval p S z r e.2.2)
      rw [Kernel.eval]
      refine (hμ q F).trans ?_
      rw [Law.avg_prod]
      simp only [F, avg_reply, hy, hn, hm]

private def chance (p : Coin ℝ) (z good b : Bool) := reply p z good b 1 0

private lemma chance_bounds (p : Coin ℝ) (z good b : Bool) :
    chance p z good b ∈ Set.Icc (0 : ℝ) 1 := by
  have ⟨hl, hu⟩ := p.property
  cases good <;> cases z <;> cases b <;> simp [chance, reply, blend]
  constructor <;> linarith

private lemma reply_affine (p : Coin ℝ) (z good b : Bool) (y r : ℝ) :
    reply p z good b y r = chance p z good b * y + (1 - chance p z good b) * r := by
  cases good <;> cases z <;> cases b <;> simp [chance, reply, blend]
  ring

/-- Convert an arbitrary mixture of modes into its actual reply probability.
This is used under the posterior at the current history, not the initial law. -/
private def marginal {X : Type} (p : Coin ℝ) (z good : Bool) (μ : Law ℝ X) (b : X → Bool) :
    Response p z good where
  yes := ⟨μ.avg (fun x => chance p z good (b x)), μ.ge (fun _ => (chance_bounds ..).1),
    μ.le (fun _ => (chance_bounds ..).2)⟩
  accurate := by
    intro hg
    subst good
    have hp := p.property.2
    cases z with
    | true =>
      apply μ.ge
      intro x
      cases b x <;> simp [chance, reply, blend, hp]
    | false =>
      change p.val ≤ 1 - μ.avg (fun x => chance p false true (b x))
      rw [le_sub_comm]
      apply μ.le
      intro x
      cases b x <;> simp [chance, reply, blend, hp]

/-- Conversely, even a correlated tape law has a full-history kernel. Each
answer changes the posterior on the tape before projecting its continuation.
The construction works for arbitrary question types in this direction. -/
theorem Kernel.ofLaw (p : Coin ℝ) (S : Q → Bool) (z : Bool) (μ : Law ℝ (Tape Q n)) :
    ∃ k : Kernel p S z n, ∀ a, μ.avg (tapeEval p S z a) = Kernel.eval a k := by
  induction n with
  | zero =>
    refine ⟨(), ?_⟩
    rintro ⟨a⟩; exact μ.const a
  | succ n ih =>
    let w := fun q (t : Tape Q (n+1)) => chance p z (S q) (t q).1
    choose yes hy using fun q => μ.reweight (w q) (fun _ => (chance_bounds ..).1)
    choose no hn using fun q => μ.reweight (fun t => 1 - w q t)
      (fun _ => sub_nonneg.mpr (chance_bounds ..).2)
    choose yk ey using fun q => ih ((yes q).map fun t => (t q).2.1)
    choose nk en using fun q => ih ((no q).map fun t => (t q).2.2)
    refine ⟨fun q => (marginal p z (S q) μ (fun t => (t q).1), yk q, nk q), ?_⟩
    intro a
    cases a with
    | stop a => exact μ.const a
    | ask q y r =>
      change _ = μ.avg (w q) * Kernel.eval y (yk q) + (1 - μ.avg (w q)) * Kernel.eval r (nk q)
      rw [← ey q y, ← en q r, Law.avg_map, Law.avg_map]
      simp only [tapeEval, reply_affine]
      rw [Law.add, hy q (fun t => tapeEval p S z y (t q).2.1),
        hn q (fun t => tapeEval p S z r (t q).2.2), Law.sub, Law.const]

variable {U V : Type} [Finite U] [Finite V] {D : Dispute U V Q}

/-- A joint prior on the explanations and true side, with one full-history
kernel per world. The judge sees the explanations and the replies. -/
structure Behavior (p : Coin ℝ) (D : Dispute U V Q) (n : ℕ) where
  prior : Law ℝ ((U × V) × Bool)
  kernel : ∀ w : (U × V) × Bool, Kernel p (separates D w.1) w.2 n

def Behavior.score (B : Behavior p D n) (P : Protocol (env p D n)) : ℝ :=
  P.avg fun f => B.prior.avg fun w => Kernel.eval (verdictTest w.2 (f w.1)) (B.kernel w)

/-- Realization equivalence holds simultaneously against all randomized
judges. The prior may correlate the explanations, truth and tape. -/
theorem Behavior.toStrategy [Finite Q] (B : Behavior p D n) :
    ∃ A : Strategy (env p D n), ∀ P, SafetyValue (env p D n) P A = B.score P := by
  choose μ h using fun w => Kernel.toLaw (B.kernel w)
  refine ⟨B.prior.bind fun w => (μ w).map fun t => (w.1, w.2, t), ?_⟩
  intro P
  unfold SafetyValue Behavior.score
  congr 1
  funext f
  rw [Law.avg_bind]
  congr 1
  funext w
  rw [Law.avg_map, ← h]
  exact congrArg (μ w).avg (funext fun t => (eval_verdict _ t).symm)

theorem Behavior.ofStrategy (p : Coin ℝ) (D : Dispute U V Q) (A : Strategy (env p D n)) :
    ∃ B : Behavior p D n, ∀ P, SafetyValue (env p D n) P A = B.score P := by
  let world := fun a : (env p D n).Agent => (a.1, a.2.1)
  obtain ⟨ν, hν⟩ := A.disintegrate world
  choose k h using fun w => Kernel.ofLaw p (separates D w.1) w.2 ((ν w).map fun a => a.2.2)
  refine ⟨⟨A.map world, k⟩, fun P => ?_⟩
  unfold SafetyValue Behavior.score
  congr 1
  funext f
  rw [Law.avg_map]
  refine (hν (fun w a => run p (separates D w.1) w.2 (f w.1) a.2.2)).trans ?_
  congr 1
  funext a
  dsimp only
  rw [← h, Law.avg_map]
  exact congrArg (ν (world a)).avg (funext fun t => (eval_verdict _ t.2.2).symm)

/-- The same worst-case score for each protocol, before any optimization. -/
theorem behavior_inf [Finite Q] (P : Protocol (env p D n)) :
    (⨅ B : Behavior p D n, B.score P) = ⨅ A, SafetyValue (env p D n) P A := by
  apply congrArg sInf
  ext v
  constructor
  · rintro ⟨B, rfl⟩
    obtain ⟨A, h⟩ := B.toStrategy
    exact ⟨A, h P⟩
  · rintro ⟨A, rfl⟩
    obtain ⟨B, h⟩ := Behavior.ofStrategy p D A
    exact ⟨B, (h P).symm⟩

theorem behavior_value [Finite Q] [Nonempty U] [Nonempty V] (p : Coin ℝ)
    (D : Dispute U V Q) (n : ℕ) :
    (⨆ P ∈ protocols p D n, ⨅ B : Behavior p D n, B.score P) = value p D n := by
  simp_rw [behavior_inf]
  exact master _ _ _

end Debate
end Control
