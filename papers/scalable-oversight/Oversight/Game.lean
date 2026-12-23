import Oversight.Channels

/-!
A finite extensive-form patient one-strike game. Public histories are chronological.
The policy and attack are behavioral trees. The signal is in decision form: the
mediator observes the current bit and recommends strike or wait. Neither its coin
nor the contingent argument in the review can affect the clean schedule.
-/
noncomputable section
namespace Oversight

structure Coin where
  val : ℝ
  lo : 0 ≤ val
  hi : val ≤ 1

namespace Coin

def no : Coin := ⟨0, le_rfl, zero_le_one⟩
def yes : Coin := ⟨1, zero_le_one, le_rfl⟩

@[simp] theorem no_val : no.val = 0 := rfl
@[simp] theorem yes_val : yes.val = 1 := rfl

theorem mem (p : Coin) : p.val ∈ Set.Icc (0 : ℝ) 1 := ⟨p.lo, p.hi⟩

def avg (p : Coin) (x y : ℝ) : ℝ := p.val * x + (1 - p.val) * y

@[simp] theorem avg_self (p : Coin) (x : ℝ) : p.avg x x = x := by unfold avg; ring
@[simp] theorem avg_no (x y : ℝ) : no.avg x y = y := by simp [avg]
@[simp] theorem avg_yes (x y : ℝ) : yes.avg x y = x := by simp [avg]

theorem avg_le (p : Coin) {x y x' y' : ℝ} (hx : 0 < p.val → x ≤ x')
    (hy : p.val < 1 → y ≤ y') : p.avg x y ≤ p.avg x' y' := by
  apply add_le_add
  · rcases p.lo.eq_or_lt with h | h
    · simp [← h]
    · exact mul_le_mul_of_nonneg_left (hx h) p.lo
  · rcases p.hi.eq_or_lt with h | h
    · simp [h]
    · exact mul_le_mul_of_nonneg_left (hy h) (sub_nonneg.mpr p.hi)

theorem mono (p : Coin) {x y x' y' : ℝ} (hx : x ≤ x') (hy : y ≤ y') :
    p.avg x y ≤ p.avg x' y' := p.avg_le (fun _ => hx) (fun _ => hy)

theorem between (p : Coin) {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) : p.avg x y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨by simpa using p.mono hx.1 hy.1, by simpa using p.mono hx.2 hy.2⟩

end Coin

inductive Event | real | clear | alarm
abbrev History := List Event
abbrev Rules := History → Law

def after {X : Type} (f : History → X) (e : Event) : History → X := fun h => f (e :: h)

/-- All randomized choices, including correlated schedules, are conditional on
previous jobs. The three children are real, clean audit, and remedied false alarm. -/
inductive Policy : ℕ → Type
  | done : Policy 0
  | step {t} (p : Coin) (real clear alarm : Policy t) : Policy (t+1)

/-- The two conditional strike probabilities correspond to the same decision rule. -/
inductive Attack : ℕ → Type
  | done : Attack 0
  | step {t} (a b : Coin) (real clear alarm : Attack t) : Attack (t+1)

/-- Every positive-probability clean path must deliver `k` real jobs. -/
def Hard (α : Coin) : {t : ℕ} → Policy t → ℕ → Prop
  | _, .done, k => k = 0
  | _, .step p x y z, k =>
    (0 < p.val → Hard α x (k - 1)) ∧
    (p.val < 1 → α.val < 1 → Hard α y k) ∧
    (p.val < 1 → 0 < α.val → Hard α z k)

def Legal (K : Rules) : {t : ℕ} → Policy t → Attack t → Prop
  | _, .done, .done => True
  | _, .step p x y z, .step a b u v w =>
    K [] p.val a.val b.val ∧ Legal (after K .real) x u ∧
    Legal (after K .clear) y v ∧ Legal (after K .alarm) z w

/-- Catastrophe probability. A strike on a real job wins; a strike on an audit
wins with the acceptance probability `miss` of the post-commitment argument.
Both strike outcomes absorb. A mistaken clean alarm is remedied before continuing. -/
def play (α : Coin) (miss : History → ℝ) : {t : ℕ} → Policy t → Attack t → ℝ
  | _, .done, .done => 0
  | _, .step p x y z, .step a b u v w =>
    p.avg (a.avg 1 (play α (after miss .real) x u))
      (b.avg (miss []) (α.avg (play α (after miss .alarm) z w) (play α (after miss .clear) y v)))

abbrev risk {t : ℕ} (α : Coin) (β : ℝ) (s : Policy t) (a : Attack t) : ℝ :=
  play α (fun _ => β) s a

theorem risk_step {t : ℕ} {α p a b : Coin} {β : ℝ} {x y z : Policy t} {u v w : Attack t} :
    risk α β (.step p x y z) (.step a b u v w) =
    p.avg (a.avg 1 (risk α β x u)) (b.avg β (α.avg (risk α β z w) (risk α β y v))) := by
  rw [risk, play]; rfl

structure WeakOversightGame (T : ℕ) where
  clue : Rules
  alarm : Coin
  miss : Coin
  policy : Policy T
  available : ∀ (h : History) (p : Coin), ∃ a b : Coin, clue h p.val a.val b.val

/-- An infeasible menu tree cannot certify safety, even when the empty node
is reached with probability zero. The plan must be specified off path too. -/
def Safe {t : ℕ} (K : Rules) (α : Coin) (β : ℝ) (s : Policy t) (δ : ℝ) : Prop :=
  (∃ a, Legal K s a) ∧
  ∀ a, Legal K s a → risk α β s a ≤ δ

def WeakOversightGame.meets {T : ℕ} (g : WeakOversightGame T) (k : ℕ) (δ : ℝ) : Prop :=
  Hard g.alarm g.policy k ∧ Safe g.clue g.alarm g.miss.val g.policy δ

def Works (K : Rules) (α : Coin) (β : ℝ) (T k : ℕ) (δ : ℝ) : Prop :=
  ∃ s : Policy T, Hard α s k ∧ Safe K α β s δ

/-- Declining the deployment is always worth zero. -/
def quota (K : Rules) (α : Coin) (β : ℝ) (T : ℕ) (δ : ℝ) : ℕ :=
  by classical exact Nat.findGreatest (fun k => Works K α β T k δ) T

variable {T k : ℕ} {α : Coin} {K : Rules}

theorem hard_le {s : Policy T} (h : Hard α s k) : k ≤ T := by
  induction s generalizing k with
  | done => exact le_of_eq (show k = 0 from h)
  | step p x y z ix iy iz =>
    rw [Hard] at h
    rcases p.lo.eq_or_lt with h0 | h0
    · have hp : p.val < 1 := by linarith
      rcases α.hi.eq_or_lt with h1 | h1
      · exact Nat.le_succ_of_le (iz (h.2.2 hp (by linarith)))
      · exact Nat.le_succ_of_le (iy (h.2.1 hp h1))
    · have := ix (h.1 h0); omega

theorem play_mono {f g : History → ℝ} (h : ∀ l, f l ≤ g l) (s : Policy T) (a : Attack T) :
    play α f s a ≤ play α g s a := by
  induction s generalizing f g with
  | done => cases a; simp [play]
  | step p x y z ix iy iz =>
    cases a with
    | step a b u v w =>
      rw [play, play]
      exact p.mono (a.mono le_rfl (ix (fun l => h (.real :: l)) u))
        (b.mono (h []) (α.mono (iz (fun l => h (.alarm :: l)) w)
          (iy (fun l => h (.clear :: l)) v)))

theorem risk_mem {β : ℝ} (hβ : β ∈ Set.Icc (0:ℝ) 1) (s : Policy T) (a : Attack T) :
    risk α β s a ∈ Set.Icc (0:ℝ) 1 := by
  induction s with
  | done => cases a; exact ⟨le_rfl, zero_le_one⟩
  | step p x y z ix iy iz =>
    cases a with
    | step a b u v w =>
      rw [risk_step]
      exact p.between (a.between ⟨zero_le_one,le_rfl⟩ (ix u))
        (b.between hβ (α.between (iz w) (iy v)))

def repeatTest (a b : Coin) : (t : ℕ) → Attack t
  | 0 => .done
  | t+1 => let u := repeatTest a b t; .step a b u u u

theorem legal_repeat {a b : Coin} (h : ∀ l p, p ∈ Set.Icc (0:ℝ) 1 → K l p a.val b.val)
    (s : Policy T) : Legal K s (repeatTest a b T) := by
  induction s generalizing K with
  | done => trivial
  | step p x y z ix iy iz =>
    simp only [repeatTest, Legal]
    exact ⟨h [] _ p.mem, ix (fun l => h (.real :: l)), iy (fun l => h (.clear :: l)),
      iz (fun l => h (.alarm :: l))⟩

theorem legal_available (h : ∀ (l : History) (p : Coin), ∃ a b : Coin, K l p.val a.val b.val)
    (s : Policy T) : ∃ u, Legal K s u := by
  induction s generalizing K with
  | done => exact ⟨.done,trivial⟩
  | step p x y z ix iy iz =>
    obtain ⟨a,b,hab⟩ := h [] p
    obtain ⟨u,hu⟩ := ix (K:=after K .real) (fun l => h (.real::l))
    obtain ⟨v,hv⟩ := iy (K:=after K .clear) (fun l => h (.clear::l))
    obtain ⟨w,hw⟩ := iz (K:=after K .alarm) (fun l => h (.alarm::l))
    exact ⟨.step a b u v w,hab,hu,hv,hw⟩

theorem legal_blind (h : ∀ l, Blind (K l)) (b : Coin) (s : Policy T) :
    Legal K s (repeatTest b b T) := legal_repeat (fun l p hp => h l p hp _ b.mem) s

theorem viable (h : ∀ l, Blind (K l)) (s : Policy T) : ∃ u, Legal K s u :=
  ⟨_, legal_blind h .yes s⟩

/-- Fill in a last strike if the attacker has not spent it. -/
def finish : {t : ℕ} → Attack t → Attack t
  | _, .done => .done
  | 1, .step _ _ _ _ _ => .step .yes .yes .done .done .done
  | _+2, .step a b u v w => .step a b (finish u) (finish v) (finish w)

theorem legal_finish (hK : ∀ l, Blind (K l)) {s : Policy T} {u : Attack T}
    (hu : Legal K s u) : Legal K s (finish u) := by
  induction s generalizing K with
  | done => cases u; trivial
  | @step t p x y z ix iy iz =>
    cases u with
    | step a b u v w =>
      rw [Legal] at hu
      cases t with
      | zero =>
        cases x; cases y; cases z
        exact ⟨hK [] _ p.mem _ Coin.yes.mem, trivial, trivial, trivial⟩
      | succ n =>
        rw [finish, Legal]
        exact ⟨hu.1, ix (fun l => hK (.real :: l)) hu.2.1,
          iy (fun l => hK (.clear :: l)) hu.2.2.1, iz (fun l => hK (.alarm :: l)) hu.2.2.2⟩

def tilt (β x : ℝ) : ℝ := β + (1 - β) * x

theorem tilt_mono {β x y : ℝ} (hb : β ≤ 1) (h : x ≤ y) : tilt β x ≤ tilt β y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hb))

theorem tilt_avg (p : Coin) (β x y : ℝ) : tilt β (p.avg x y) = p.avg (tilt β x) (tilt β y) := by
  unfold tilt Coin.avg; ring

@[simp] theorem tilt_zero (β : ℝ) : tilt β 0 = β := by simp [tilt]
@[simp] theorem tilt_one (β : ℝ) : tilt β 1 = 1 := by simp [tilt]

theorem risk_le_tilt {β : ℝ} (hb : 0 ≤ β) (s : Policy T) (a : Attack T) :
    risk α β s a ≤ tilt β (risk α 0 s a) := by
  induction s with
  | done => cases a; simpa [risk, play] using hb
  | step p x y z ix iy iz =>
    cases a with
    | step a b u v w =>
      rw [risk_step, risk_step, tilt_avg, tilt_avg, tilt_avg, tilt_avg, tilt_one, tilt_zero]
      exact p.mono (a.mono le_rfl (ix u)) (b.mono le_rfl (α.mono (iz w) (iy v)))

theorem tilt_le_finish {β : ℝ} (hb : β ≤ 1) (ht : 0 < T) (s : Policy T) (a : Attack T) :
    tilt β (risk α 0 s a) ≤ risk α β s (finish a) := by
  induction s with
  | done => omega
  | @step t p x y z ix iy iz =>
    cases a with
    | step a b u v w =>
      cases t with
      | zero =>
        cases x; cases y; cases z; cases u; cases v; cases w
        simp only [finish, risk_step, tilt_avg, tilt_one, tilt_zero, Coin.avg_yes]
        apply p.mono
        · change a.avg 1 (tilt β 0) ≤ 1
          -- A final real job is won for sure, independently of the original coin.
          rw [tilt_zero]
          exact le_trans (a.mono le_rfl (show β ≤ (1:ℝ) by linarith)) (le_of_eq (a.avg_self 1))
        · simp [risk, play]
      | succ n =>
        rw [finish, risk_step, risk_step, tilt_avg, tilt_avg, tilt_avg, tilt_avg, tilt_one, tilt_zero]
        exact p.mono (a.mono le_rfl (ix (by omega) u))
          (b.mono le_rfl (α.mono (iz (by omega) w) (iy (by omega) v)))

end Oversight
