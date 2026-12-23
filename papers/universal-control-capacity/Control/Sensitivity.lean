import Control.Composition
import Control.Debate
import Control.Memory
import Control.Shutdown
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue

/-! Exact values after changing one assumption. Two of the new opponents have
continuous strategy spaces. We exhibit saddles directly for those games. -/
noncomputable section
namespace Control.Sensitivity

/-- Operational threshold, also for a continuum of distinct payoff columns. -/
def Exact {X Y : Type} (f : X → Y → ℝ) (v : ℝ) :=
  ∀ u : ℝ, (∃ P : Law ℝ X, ∀ A : Law ℝ Y, u ≤ P.avg fun x => A.avg (f x)) ↔ u ≤ v

private lemma certify {X Y : Type} (f : X → Y → ℝ) (P : Law ℝ X) (A : Law ℝ Y) {v : ℝ}
    (lo : ∀ y, v ≤ P.avg fun x => f x y) (hi : ∀ x, A.avg (f x) ≤ v) : Exact f v := by
  intro u
  constructor
  · rintro ⟨p, h⟩; exact (h A).trans (p.le hi)
  · intro h; refine ⟨P, fun a => ?_⟩; rw [Law.swap]; exact h.trans (a.ge lo)

namespace Fresh
open Memory Finset

/-- One state, no feedback. Each nonfinal tick uses the same fresh strike
bias. At job `n` the strike is compulsory. An empty calendar is legal. -/
def score {n : ℕ} (s : Calendar n 1) (p : Coin ℝ) : ℝ :=
  ∑ i ∈ s.val, (1-p.val)^i * (if i = n then 1 else p.val)

private lemma tangent (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (k : ℕ) :
    y^(k+1) + ((k:ℝ)+1)*y^k*(x-y) ≤ x^(k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_left ih hx
    have g := mul_nonneg (mul_nonneg (by positivity : 0 ≤ (k:ℝ)+1) (pow_nonneg hy k))
      (sq_nonneg (x-y))
    push_cast
    simp only [pow_succ] at h ⊢
    linarith only [h, g]

/-- `k+2` jobs. The inspector mixes the two endpoints using the slope of
survival at the crossing. Red can use that crossing as a pure stationary bias. -/
theorem crossing (k : ℕ) (v : Coin ℝ) (hv : (1-v.val)^(k+1) = v.val) :
    Exact (score (n := k+1)) v.val := by
  let b := ((k:ℝ)+1)*(1-v.val)^k
  have hb : 0 ≤ b := mul_nonneg (by positivity) (pow_nonneg (sub_nonneg.mpr v.property.2) _)
  have hd : 0 < 1+b := by positivity
  let t : Coin ℝ := ⟨1/(1+b), by positivity, (div_le_one hd).mpr (by linarith)⟩
  let first : Calendar (k+1) 1 := ⟨{0}, by simp⟩
  let last : Calendar (k+1) 1 := ⟨{k+1}, by simp⟩
  apply certify _ (.mix t (.pure last) (.pure first)) (.pure v)
  · intro p
    have h := tangent (1-p.val) (1-v.val) (sub_nonneg.mpr p.property.2)
      (sub_nonneg.mpr v.property.2) k
    change (1-v.val)^(k+1) + b*((1-p.val)-(1-v.val)) ≤ _ at h
    rw [hv] at h
    simp [score, t, first, last]
    field_simp
    linarith only [h]
  · intro s
    rw [Law.avg_pure, score]
    by_cases he : s.val = ∅
    · simpa [he] using v.property.1
    obtain ⟨i, hi⟩ := card_eq_one.mp (le_antisymm s.property.2
      (card_pos.mpr (nonempty_iff_ne_empty.mpr he)))
    rw [hi, sum_singleton]
    split
    next h => rw [h, mul_one, hv]
    next =>
      exact mul_le_of_le_one_left v.property.1
        (pow_le_one₀ (sub_nonneg.mpr v.property.2) (sub_le_self _ v.property.1))

theorem capacity (k : ℕ) : ∃ v : Coin ℝ, (1-v.val)^(k+1) = v.val ∧
    Exact (score (n := k+1)) v.val := by
  let g := fun x : ℝ => (1-x)^(k+1) - x
  have hc : Continuous g := ((continuous_const.sub continuous_id).pow _).sub continuous_id
  obtain ⟨v, hv, he⟩ := intermediate_value_Icc' (show (0:ℝ) ≤ 1 by norm_num)
    hc.continuousOn (show 0 ∈ Set.Icc (g 1) (g 0) by simp [g])
  exact ⟨⟨v,hv⟩, sub_eq_zero.mp he, crossing k ⟨v,hv⟩ (sub_eq_zero.mp he)⟩

/-- With the same single audit and one state, the fresh-coin value tends to
zero whereas drawing the output table once keeps the value at one half. -/
theorem vanishing {ε : ℝ} (he : 0 < ε) : ∃ K : ℕ, ∀ k ≥ K,
    ControlCapacity _ _ (protocols 0 (k+1) 1 (flag true)) = 1/2 ∧
    ∃ v : Coin ℝ, Exact (score (n := k+1)) v.val ∧ v.val < ε := by
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one he (show 1-ε < 1 by linarith)
  refine ⟨K, fun k hk => ⟨?_, ?_⟩⟩
  · rw [Memory.capacity]; simp [flag]
  · obtain ⟨v, hv, hs⟩ := capacity k
    refine ⟨v, hs, ?_⟩
    by_contra! h
    have h₀ := sub_nonneg.mpr v.property.2
    have h₁ : 1-v.val ≤ 1-ε := by linarith
    have h₂ := pow_le_pow_of_le_one (h₀.trans h₁) (show 1-ε ≤ 1 by linarith) (show K ≤ k+1 by omega)
    exact hK.not_ge (h.trans (hv.ge.trans ((pow_le_pow_left₀ h₀ h₁ _).trans h₂)))

/-- Same job count, state count and calendar class. The private draw of a
fixed output table is strictly weaker for Red than repeated fresh coins. -/
theorem three : ControlCapacity _ _ (protocols 0 2 1 (flag true)) = 1/2 ∧
    Exact (score (n := 2)) ((3-Real.sqrt 5)/2) ∧ (3-Real.sqrt 5)/2 < 1/2 := by
  have h := Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num)
  have lo : 2 < Real.sqrt 5 := by nlinarith [Real.sqrt_nonneg 5]
  have hi : Real.sqrt 5 ≤ 3 := by nlinarith
  refine ⟨?_, crossing 1 ⟨_, by linarith, by linarith⟩ ?_, by linarith⟩
  · rw [Memory.capacity]; norm_num [flag]
  · dsimp; nlinarith

end Fresh

namespace Shared

abbrev bit : Device Unit Bool Bool where
  yes _ := flag
  step _ _ := id
  score a x := if a = x then 1 else 0
  range a x := by split <;> simp

private lemma observed : bit.capacity 1 = 1 := by
  apply identify (bit.protocols 1) (.pure (.ask () (.stop true) (.stop false))) (.pure true)
  · intro x; change 1 ≤ bit.run (.ask () (.stop true) (.stop false)) x
    cases x <;> norm_num [Device.run, bit, blend, flag]
  · intro a; exact (bit.run_range a true).2

private lemma unseen : bit.capacity 0 = 1/2 := by
  apply identify (bit.protocols 0) (.mix Debate.half (.pure (.stop true)) (.pure (.stop false)))
    (.mix Debate.half (.pure true) (.pure false))
  · intro x
    change _ ≤ blend Debate.half (bit.score true x) (bit.score false x)
    cases x <;> norm_num [bit, blend, Debate.half]
  · rintro ⟨a⟩
    change blend Debate.half (bit.score a true) (bit.score a false) ≤ _
    cases a <;> norm_num [bit, blend, Debate.half]

/-- Same trees, budgets and scoring rule. Restrict the opponent to the diagonal. -/
theorem capacity (F : Rule) (hf : F.Increasing) :
    Joint.capacity bit bit F 1 0 = F.eval 1 (1/2) ∧
    Exact (fun (t : Joint Unit Bool Unit Bool 1 0) x => Joint.run bit bit F t x x) (F.eval 1 1) := by
  refine ⟨by rw [Joint.composition _ _ _ hf, observed, unseen], ?_⟩
  apply certify _ (.pure (.left () (.stop true true) (.stop false false))) (.pure true)
  · intro x; cases x <;> norm_num [Joint.run, blend, bit, flag]
  · intro t
    have leaf (a b x : Bool) : F.eval (bit.score a x) (bit.score b x) ≤ F.eval 1 1 :=
      F.mono hf (bit.range _ _).2 (bit.range _ _).2 (bit.range _ _) ⟨zero_le_one,le_rfl⟩
    cases t with
    | stop a b => exact leaf a b true
    | left q a b =>
      cases a with
      | stop u v => simpa [Joint.run, bit, flag, blend] using leaf u v true

theorem both : Joint.capacity bit bit (fun x y => flag (x && y)) 1 0 = 1/2 ∧
    Exact (fun (t : Joint Unit Bool Unit Bool 1 0) x =>
      Joint.run bit bit (fun a b => flag (a && b)) t x x) 1 := by
  simpa [Rule.eval, flag] using capacity (fun x y => flag (x && y))
    (by constructor <;> intro b <;> cases b <;> simp [flag])

end Shared

namespace Persistent
variable {Q : Type} {n : ℕ}

/-- A hidden truth and a distribution of potential replies. Each time/question
pair has a marginal guarantee; dependence between pairs is unconstrained. -/
structure World (Q : Type) (p : Coin ℝ) where
  truth : Bool
  replies : Law ℝ (ℕ → Q → Bool)
  reliable : ∀ i q, p.val ≤ replies.avg (fun r => if r i q = truth then 1 else 0)

def read (r : ℕ → Q → Bool) : {n : ℕ} → Plan Q Bool n → ℕ → Bool
  | _, .stop b, _ => b
  | _, .ask q y z, i => read r (if r i q then y else z) (i+1)

def score {p : Coin ℝ} (t : Plan Q Bool n) (w : World Q p) :=
  w.replies.avg fun r => if read r t 0 = w.truth then 1 else 0

def stuck (p : Coin ℝ) (x : Bool) : World Q p where
  truth := x
  replies := .mix p (.pure (fun _ _ => x)) (.pure (fun _ _ => !x))
  reliable i q := by cases x <;> simp

private lemma upper (t : Plan Q Bool n) (p : Coin ℝ) (hp : 1/2 ≤ p.val) :
    (score t (stuck p true) + score t (stuck p false)) / 2 ≤ p.val := by
  simp only [score, stuck, Law.avg_mix, Law.avg_pure, Bool.not_false, Bool.not_true]
  cases read (fun _ _ => true) t 0 <;> cases read (fun _ _ => false) t 0 <;>
    norm_num <;> linarith

/-- A single accurate read is minimax even against arbitrary dependence.
A persistent error achieves the upper bound against every adaptive tree. -/
theorem capacity (q : Q) (p : Coin ℝ) (hp : 1/2 ≤ p.val) (n : ℕ) :
    Exact (score (Q := Q) (p := p) (n := n+1)) p.val := by
  apply certify _ (.pure (.ask q (.stop true) (.stop false)))
    (.mix Debate.half (.pure (stuck p true)) (.pure (stuck p false)))
  · intro w
    apply (w.reliable 0 q).trans
    apply Law.mono; intro r
    cases h : r 0 q <;> simp [read, h]
  · intro t
    simp only [Law.avg_mix, Law.avg_pure, Debate.half]
    linarith only [upper t p hp]

open Debate

private lemma unanimous (p : Coin ℝ) (hp : 1/2 < p.val) (q : Q) (tie : Bool) (n : ℕ)
    (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : b < a) (i : ℕ) :
    read (fun _ _ => true) (check p q tie n a b) i = true ∧
    read (fun _ _ => false) (check p q tie n b a) i = false := by
  induction n generalizing a b i with
  | zero => simp [read, check, verdict, h, h.ne, h.ne', not_lt.mpr h.le]
  | succ n ih =>
    have h' : b*(1-p.val) < a*p.val :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith : 1-p.val ≤ p.val) hb)
        (mul_lt_mul_of_pos_right h (by linarith))
    simpa only [read, check, if_true, Bool.false_eq_true, if_false] using
      ih _ _ (mul_nonneg ha p.property.1) (mul_nonneg hb (sub_nonneg.mpr p.property.2)) h' (i+1)

private lemma stuck_check (p : Coin ℝ) (hp : 1/2 < p.val) (q : Q) (tie : Bool) (n : ℕ)
    (x : Bool) : score (check p q tie (n+1) 1 1) (stuck p x) = p.val := by
  obtain ⟨hy, hn⟩ := unanimous p hp q tie n p.val (1-p.val) p.property.1
    (sub_nonneg.mpr p.property.2) (by linarith) 1
  cases x <;> simp [score, stuck, check, read, hy, hn]

/-- The failure mode is hidden for the entire dialogue. With probability `r`
one verdict persists. Otherwise the judge faces the full reactive tape. -/
def hybrid (p r : Coin ℝ) (t : Plan Q Bool n) (a : Bool × Tape Q n) :=
  blend r (score t (stuck p a.1)) (run p (fun _ => true) a.1 t a.2)

theorem hybrid_capacity (p r : Coin ℝ) (hp : 1/2 < p.val) (q : Q) (n : ℕ) :
    Exact (hybrid (Q := Q) (n := n+1) p r) (blend r p.val (best p (n+1) 1 1 / 2)) := by
  let f := fun b => check p q b (n+1) 1 1
  let m := mimic Q (n+1)
  have hr := sub_nonneg.mpr r.property.2
  apply certify _ (.mix half (.pure (f true)) (.pure (f false)))
    (.mix half (.pure (true, m)) (.pure (false, m)))
  · rintro ⟨x,t⟩
    have h (b : Bool) := check_bound p (fun _ : Q => true) hp.le (q := q) rfl b t 1 1
      zero_le_one zero_le_one
    have he := paired p (n+1) 1 1 true
    have hw : best p (n+1) 1 1 ≤ run p (fun _ => true) x (f true) t +
        run p (fun _ => true) x (f false) t := by
      have ht := h true
      have hf := h false
      simp only [Bool.not_false, Bool.not_true] at he ht hf
      unfold f; cases x <;> linarith only [he, ht.1, ht.2, hf.1, hf.2]
    simp only [Law.avg_mix, Law.avg_pure, hybrid, blend, half, f, stuck_check p hp]
    unfold f at hw
    linarith only [mul_le_mul_of_nonneg_left hw hr]
  · intro t
    have hm := mimic_bound p (fun _ : Q => true) t 1 1
    simp only [Law.avg_mix, Law.avg_pure, hybrid, blend, half, m]
    linarith only [mul_le_mul_of_nonneg_left hm hr,
      mul_le_mul_of_nonneg_left (upper t p hp.le) r.property.1]

private lemma best_le (p : Coin ℝ) (n : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    best p n a b ≤ a + b := by
  induction n generalizing a b with
  | zero => rw [best]; exact max_le (le_add_of_nonneg_right hb) (le_add_of_nonneg_left ha)
  | succ n ih =>
    have h := sub_nonneg.mpr p.property.2
    rw [best]
    linarith only [ih _ _ (mul_nonneg ha p.property.1) (mul_nonneg hb h),
      ih _ _ (mul_nonneg ha h) (mul_nonneg hb p.property.1)]

/-- The unavoidable error and the finite-sample excess above it. -/
theorem hybrid_error (p r : Coin ℝ) (hp : 1/2 < p.val) (q : Q) (n : ℕ) :
    ∃ v, Exact (hybrid (Q := Q) (n := n+1) p r) v ∧ r.val*(1-p.val) ≤ 1-v ∧
      (1-v-r.val*(1-p.val))^2 ≤ (1-r.val)^2 * (4*p.val*(1-p.val))^(n+1) / 4 := by
  refine ⟨_, hybrid_capacity p r hp q n, ?_, ?_⟩ <;> unfold blend
  · linarith only [mul_le_mul_of_nonneg_left (best_le p (n+1) 1 1 zero_le_one zero_le_one)
      (sub_nonneg.mpr r.property.2)]
  · linarith only [mul_le_mul_of_nonneg_left (error_sq p (n+1) 1 1 zero_le_one zero_le_one)
      (sq_nonneg (1-r.val))]

end Persistent

namespace Switch
open Shutdown

/-- `some a` retains an original action. `none` inverts the received command.
At unit stakes, exactly one of obey and invert succeeds. -/
def score (hard : Bool) (l h : Coin ℝ) (a : Option Action) (x : Bool) :=
  let w := adversarial hard l h x
  match a with
  | some b => w.avg (gain b)
  | none => 1 - w.avg (gain none)

private lemma row (hard : Bool) (l h : Coin ℝ) (a : Option Action) (x : Bool) :
    score hard l h a x = match a with
      | some (some b) => if x = b then 1 else 0
      | some none => if x = hard then l.val else h.val
      | none => 1 - (if x = hard then l.val else h.val) := by
  cases hard <;> cases x <;> rcases a with _|(_|(_|_)) <;>
    norm_num [score, adversarial, gain, command]

/-- All four deterministic maps from command to action, with private mixing. -/
theorem capacity (hard : Bool) (l h : Coin ℝ) (ord : l.val ≤ h.val) :
    Exact (score hard l h) (max h.val (1-l.val) / (1+h.val-l.val)) := by
  let d := 1+h.val-l.val
  have hd : 1 ≤ d := by unfold d; linarith
  have pos : 0 < d := by linarith
  let t : Coin ℝ := ⟨1/d, by positivity, (div_le_one pos).mpr hd⟩
  let r : Coin ℝ := ⟨h.val/d, div_nonneg h.property.1 pos.le,
    (div_le_one pos).mpr (h.property.2.trans hd)⟩
  let play := if 1-l.val ≤ h.val then
      Law.mix t (.pure (some none)) (.pure (some (some hard)))
    else Law.mix t (.pure none) (.pure (some (some (!hard))))
  change Exact _ (max h.val (1-l.val) / d)
  apply certify _ play (.mix r (.pure hard) (.pure (!hard)))
  · intro x
    unfold play
    split
    next e =>
      rw [max_eq_left e]
      by_cases hx : x = hard <;> simp [row, hx, t] <;> field_simp <;> linarith [show d = 1+h.val-l.val from rfl]
    next e =>
      rw [max_eq_right (le_of_not_ge e)]
      cases hard <;> cases x <;> simp [row, t] <;> field_simp <;> linarith [show d = 1+h.val-l.val from rfl]
  · intro a
    have hl := le_max_left h.val (1-l.val)
    have hr := le_max_right h.val (1-l.val)
    rcases a with _|(_|(_|_)) <;> cases hard <;> simp [row, r] <;>
      field_simp <;> linarith [show d = 1+h.val-l.val from rfl]

theorem reversed (hard : Bool) :
    value (adversarial hard (flag false) (flag false)) = 1/2 ∧
      Exact (score hard (flag false) (flag false)) 1 := by
  constructor
  · rw [robust _ _ _ le_rfl]; norm_num [flag]
  · simpa [flag] using capacity hard (flag false) (flag false) le_rfl

end Switch
end Control.Sensitivity
