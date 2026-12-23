import Oversight.Judge

/-!
# Adaptive cross-examination with a fixed binary judge

Each query records the two conditional laws of the *same* public pass bit.
Every earlier challenge, reply and observation can change both laws and the
entire continuation. A maximal coupling is a proof device, not an observation.
We distinguish an overlap budget from access to a particular noisy judge.
-/
noncomputable section
namespace Oversight
open Debate

/-- At most `n` judge calls on any path. The uncharged moves are public. -/
inductive Exam : ℕ → Type where
  | verdict {n} (accept : Coin) : Exam n
  | lottery {n} (p : Coin) (l r : Exam n) : Exam n
  | challenge {n} (l r : Exam n) : Exam n
  | reply {n} (l r : Exam n) : Exam n
  | ask {n} (clean bad : Coin) (pass fail : Exam n) : Exam (n+1)

namespace Exam
variable {n : ℕ}

/-- Impose a local constraint at every query, including off equilibrium. -/
def Every (L : Coin → Coin → Prop) : {n : ℕ} → Exam n → Prop
  | _, .verdict _ => True
  | _, .lottery _ l r | _, .challenge l r | _, .reply l r => Every L l ∧ Every L r
  | _, .ask c d l r => L c d ∧ Every L l ∧ Every L r

abbrev Kernel := Coin → Coin → Debate → Debate → Debate

def game (k : Kernel) : {n : ℕ} → Exam n → Debate
  | _, .verdict p => .verdict p
  | _, .lottery p l r => .chance p (l.game k) (r.game k)
  | _, .challenge l r => .helper (l.game k) (r.game k)
  | _, .reply l r => .prover (l.game k) (r.game k)
  | _, .ask c d l r => k c d (l.game k) (r.game k)

/-- `bad = true` evaluates the deceptive world. Here a query reveals one bit. -/
def observed (bad : Bool) : Kernel := fun c d => .chance (if bad then d else c)

abbrev clean (e : Exam n) := (e.game (observed false)).value
abbrev deceptive (e : Exam n) := (e.game (observed true)).value

def overlap (c d : Coin) : Coin :=
  ⟨1 - |c.val-d.val|, sub_nonneg.mpr (abs_le.mpr
    ⟨by linarith [c.lo,d.hi],by linarith [c.hi,d.lo]⟩), sub_le_self _ (abs_nonneg _)⟩

private theorem common_le (c d : Coin) : min c.val d.val ≤ (overlap c d).val := by
  unfold overlap; dsimp
  rcases le_total c.val d.val with h|h
  · rw [min_eq_left h,abs_of_nonpos (sub_nonpos.mpr h)]; linarith [d.hi]
  · rw [min_eq_right h,abs_of_nonneg (sub_nonneg.mpr h)]; linarith [c.hi]

/-- Division by zero gives 0 in the unreachable common branch. -/
def common (c d : Coin) : Coin :=
  ⟨min c.val d.val / (overlap c d).val, div_nonneg (le_min c.lo d.lo) (overlap c d).lo,
    by rcases (overlap c d).lo.eq_or_lt with h|h
       · simp [← h]
       · exact (div_le_one h).mpr (common_le c d)⟩

def residual (bad : Bool) (c d : Coin) : Coin :=
  if c.val ≤ d.val then (if bad then .yes else .no) else (if bad then .no else .yes)

/-- Both branches still emit the original pass/fail label and then enter the
same subtree for that label. The extra branch bit never changes the subtree. -/
def refined (bad : Bool) : Kernel := fun c d l r =>
  .chance (overlap c d) (.chance (common c d) l r) (.chance (residual bad c d) l r)

private theorem marginal (bad : Bool) (c d : Coin) :
    (overlap c d).avg (common c d).val (residual bad c d).val = (if bad then d else c).val := by
  have hm : (overlap c d).val * (common c d).val = min c.val d.val := by
    rcases (overlap c d).lo.eq_or_lt with h|h
    · rw [← h, zero_mul]
      exact (le_min c.lo d.lo).antisymm ((common_le c d).trans_eq h.symm)
    · exact mul_div_cancel₀ _ h.ne'
  rw [Coin.avg,hm]
  by_cases h : c.val ≤ d.val
  · cases bad <;> simp [overlap,residual,h,abs_of_nonpos (sub_nonpos.mpr h)]
  · have h' := (lt_of_not_ge h).le
    cases bad <;> simp [overlap,residual,h,min_eq_right h',abs_of_nonneg (sub_nonneg.mpr h')]

private theorem mix (bad : Bool) (c d : Coin) (x y : ℝ) :
    (overlap c d).avg ((common c d).avg x y) ((residual bad c d).avg x y) =
      (if bad then d else c).avg x y := by
  unfold Coin.avg
  rw [← marginal bad c d]; unfold Coin.avg; ring

/-- The enlarged perfect-information game has exactly the original value,
even allowing the players to condition on the auxiliary flag. -/
theorem refined_value (bad : Bool) (e : Exam n) :
    (e.game (refined bad)).value = (e.game (observed bad)).value := by
  induction e with
  | verdict => rfl
  | lottery _ _ _ il ir | challenge _ _ il ir | reply _ _ il ir => simp only [game,value,il,ir]
  | ask c d _ _ il ir => simp only [game,refined,observed,value,il,ir,mix]

/-- Lift a behavioral plan by consuming the label, never the coupling flag. -/
def hide : {n : ℕ} → Exam n → Argument → Argument
  | _, .verdict _, f => f
  | _, .lottery _ l r, f | _, .challenge l r, f | _, .reply l r, f =>
      fork (f []) (l.hide (branch f true)) (r.hide (branch f false))
  | _, .ask _ _ l r, f =>
      let next := fork (f []) (l.hide (branch f true)) (r.hide (branch f false))
      fork .no next next

private theorem left (p : Coin) (l r : Argument) : branch (fork p l r) true = l := rfl
private theorem right (p : Coin) (l r : Argument) : branch (fork p l r) false = r := rfl
private theorem root (p : Coin) (l r : Argument) : fork p l r [] = p := rfl

theorem refined_acceptance (bad : Bool) (e : Exam n) (h a : Argument) :
    (e.game (refined bad)).acceptance (e.hide h) (e.hide a) =
      (e.game (observed bad)).acceptance h a := by
  induction e generalizing h a with
  | verdict => rfl
  | lottery _ _ _ il ir | challenge _ _ il ir | reply _ _ il ir | ask _ _ _ _ il ir =>
    simp only [game,refined,observed,hide,acceptance,left,right,root,il,ir,mix]

theorem coupled {s : Coin} {e : Exam n} (h : e.Every (fun c d => s.val ≤ (overlap c d).val)) :
    Coupled s n (e.game (refined false)) (e.game (refined true)) := by
  induction e with
  | verdict => exact .leaf _
  | lottery _ _ _ il ir => exact .lottery _ (il h.1) (ir h.2)
  | challenge _ _ il ir => exact .helper (il h.1) (ir h.2)
  | reply _ _ il ir => exact .prover (il h.1) (ir h.2)
  | ask _ _ _ _ il ir => exact .query _ h.1 (.lottery _ (il h.2.1) (ir h.2.2))

theorem converse {s α : Coin} {e : Exam n}
    (h : e.Every (fun c d => s.val ≤ (overlap c d).val)) (hc : 1-α.val ≤ e.clean) :
    (best s α n).val ≤ e.deceptive := by
  unfold clean at hc; unfold deceptive
  rw [← refined_value] at hc ⊢
  exact judge_converse (coupled h) hc

/-! ## Fixed sensor. A query can use its answer directly or apply the same
randomized binary postprocessing in both worlds. The two pass probabilities
`P,Q` of the underlying sensor are fixed across the exam. -/

def Garbling (P Q c d : Coin) : Prop :=
  ∃ u v : Coin, c.val = P.avg u.val v.val ∧ d.val = Q.avg u.val v.val

def support (P Q : Coin) : ℕ → ℝ → ℝ → ℝ
  | 0, a, b => max 0 (a-b)
  | m+1, a, b => support P Q m (a*P.val) (b*Q.val) +
      support P Q m (a*(1-P.val)) (b*(1-Q.val))

variable {P Q : Coin} {a b : ℝ}

private theorem support_floor (P Q : Coin) (n : ℕ) (a b : ℝ) :
    max 0 (a-b) ≤ support P Q n a b := by
  induction n generalizing a b with
  | zero => exact le_rfl
  | succ m ih =>
    apply le_trans _ (add_le_add (ih (a*P.val) (b*Q.val)) (ih (a*(1-P.val)) (b*(1-Q.val))))
    apply max_le (add_nonneg (le_max_left _ _) (le_max_left _ _))
    exact le_trans (by apply le_of_eq; ring) (add_le_add (le_max_right _ _) (le_max_right _ _))

private theorem mix_le (p : Coin) {x y t : ℝ} (hx : x ≤ t) (hy : y ≤ t) : p.avg x y ≤ t :=
  (p.mono hx hy).trans_eq (p.avg_self t)

/-- No adaptive question selection, strategic dialogue or early exit can
outperform the optimal likelihood-ratio test on `n` raw sensor answers. -/
theorem support_bound {e : Exam n} (h : e.Every (Garbling P Q)) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*e.clean - b*e.deceptive ≤ support P Q n a b := by
  induction e generalizing a b with
  | @verdict n p =>
    apply le_trans _ (support_floor P Q n a b)
    change a*p.val-b*p.val ≤ _
    rcases le_total a b with h'|h'
    · exact le_trans (sub_nonpos.mpr (mul_le_mul_of_nonneg_right h' p.lo)) (le_max_left _ _)
    · rw [← sub_mul]
      exact (mul_le_of_le_one_right (sub_nonneg.mpr h') p.hi).trans (le_max_right _ _)
  | lottery p l r il ir =>
    refine le_trans ?_ (mix_le p (il h.1 ha hb) (ir h.2 ha hb))
    simp only [clean,deceptive,game,value,Coin.avg]; exact le_of_eq (by ring)
  | challenge l r il ir =>
    change a*min l.clean r.clean - b*min l.deceptive r.deceptive ≤ _
    rcases le_total l.deceptive r.deceptive with hl|hr
    · rw [min_eq_left hl]
      exact (sub_le_sub (mul_le_mul_of_nonneg_left (min_le_left _ _) ha) le_rfl).trans (il h.1 ha hb)
    · rw [min_eq_right hr]
      exact (sub_le_sub (mul_le_mul_of_nonneg_left (min_le_right _ _) ha) le_rfl).trans (ir h.2 ha hb)
  | reply l r il ir =>
    change a*max l.clean r.clean - b*max l.deceptive r.deceptive ≤ _
    rcases le_total l.clean r.clean with hl|hr
    · rw [max_eq_right hl]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_right _ _) hb) _).trans (ir h.2 ha hb)
    · rw [max_eq_left hr]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_left (le_max_left _ _) hb) _).trans (il h.1 ha hb)
  | ask c d l r il ir =>
    obtain ⟨⟨u,v,hc,hd⟩,hl,hr⟩ := h
    have hu := mix_le u (il hl (mul_nonneg ha P.lo) (mul_nonneg hb Q.lo))
      (ir hr (mul_nonneg ha P.lo) (mul_nonneg hb Q.lo))
    have hv := mix_le v (il hl (mul_nonneg ha (sub_nonneg.mpr P.hi)) (mul_nonneg hb (sub_nonneg.mpr Q.hi)))
      (ir hr (mul_nonneg ha (sub_nonneg.mpr P.hi)) (mul_nonneg hb (sub_nonneg.mpr Q.hi)))
    refine le_trans ?_ (add_le_add hu hv)
    change a*c.avg l.clean r.clean - b*d.avg l.deceptive r.deceptive ≤ _
    unfold Coin.avg; rw [hc,hd]; unfold Coin.avg; exact le_of_eq (by ring)

/-- Query the raw sensor and carry the two likelihood weights down each path.
This proves exactness for a *fixed* binary sensor, without optimizing the sensor. -/
theorem support_attained (P Q : Coin) (n : ℕ) (a b : ℝ) :
    ∃ e : Exam n, e.Every (Garbling P Q) ∧ a*e.clean - b*e.deceptive = support P Q n a b := by
  induction n generalizing a b with
  | zero =>
    rcases le_total a b with h|h
    · exact ⟨.verdict .no,trivial,by simp [clean,deceptive,game,value,support,max_eq_left (sub_nonpos.mpr h)]⟩
    · exact ⟨.verdict .yes,trivial,by simp [clean,deceptive,game,value,support,max_eq_right (sub_nonneg.mpr h)]⟩
  | succ n ih =>
    obtain ⟨l,hl,el⟩ := ih (a*P.val) (b*Q.val)
    obtain ⟨r,hr,er⟩ := ih (a*(1-P.val)) (b*(1-Q.val))
    refine ⟨.ask P Q l r,⟨⟨.yes,.no,by simp [Coin.avg],by simp [Coin.avg]⟩,hl,hr⟩,?_⟩
    change a*P.avg l.clean r.clean - b*Q.avg l.deceptive r.deceptive = _
    rw [support,← el,← er]; unfold Coin.avg; ring

/-! ## Operational semantics: the helper does not know which world it is in.
`Common` is a sufficient structural certificate. At each reached helper fork
both games have a common minimizing action. Arbitrary exam pairs can fail it. -/

inductive Common : Debate → Debate → Prop where
  | verdict (p q) : Common (.verdict p) (.verdict q)
  | chance {x y u v} (p q) : Common x u → Common y v → Common (.chance p x y) (.chance q u v)
  | prover {x y u v} : Common x u → Common y v → Common (.prover x y) (.prover u v)
  | left {x y u v : Debate} : x.value ≤ y.value → u.value ≤ v.value → Common x u →
      Common (.helper x y) (.helper u v)
  | right {x y u v : Debate} : y.value ≤ x.value → v.value ≤ u.value → Common y v →
      Common (.helper x y) (.helper u v)

abbrev Aligned (e : Exam n) := Common (e.game (observed false)) (e.game (observed true))

variable {c d x y : Debate} {h t a₀ : Argument}

theorem Common.minimize (hc : Common c d) : ∃ h : Argument,
    (∀ a, c.acceptance h a ≤ c.value) ∧ (∀ a, d.acceptance h a ≤ d.value) := by
  induction hc with
  | verdict => exact ⟨fun _ => .no,fun _ => le_rfl,fun _ => le_rfl⟩
  | chance p q _ _ il ir =>
    obtain ⟨l,lc,ld⟩ := il; obtain ⟨r,rc,rd⟩ := ir
    exact ⟨fork .no l r,fun a => p.mono (lc (branch a true)) (rc (branch a false)),
      fun a => q.mono (ld (branch a true)) (rd (branch a false))⟩
  | prover _ _ il ir =>
    obtain ⟨l,lc,ld⟩ := il; obtain ⟨r,rc,rd⟩ := ir
    exact ⟨fork .no l r, fun a => mix_le (a []) ((lc (branch a true)).trans (le_max_left _ _))
      ((rc (branch a false)).trans (le_max_right _ _)),
      fun a => mix_le (a []) ((ld (branch a true)).trans (le_max_left _ _))
      ((rd (branch a false)).trans (le_max_right _ _))⟩
  | left lc ld _ ih =>
    obtain ⟨h,hl,hr⟩ := ih
    refine ⟨fork .yes h h,fun a => ?_,fun a => ?_⟩
    · simp only [acceptance,root,Coin.avg_yes,value,min_eq_left lc]; exact hl _
    · simp only [acceptance,root,Coin.avg_yes,value,min_eq_left ld]; exact hr _
  | right lc ld _ ih =>
    obtain ⟨h,hl,hr⟩ := ih
    refine ⟨fork .no h h,fun a => ?_,fun a => ?_⟩
    · simp only [acceptance,root,Coin.avg_no,value,min_eq_right lc]; exact hl _
    · simp only [acceptance,root,Coin.avg_no,value,min_eq_right ld]; exact hr _

/-- `h` is a single helper plan, `t` the specified cooperative clean plan,
and `a₀` a worst-case deceptive plan. All three are fixed before deployment.
Truthfulness of the clean messages is an interpretation of `t`, not a logical
consequence of optimizing acceptance. -/
structure Installed (c d : Debate) (h t a₀ : Argument) : Prop where
  clean_upper : ∀ a, c.acceptance h a ≤ c.value
  clean_lower : ∀ g, c.value ≤ c.acceptance g t
  bad_upper : ∀ a, d.acceptance h a ≤ d.value
  bad_lower : ∀ g, d.value ≤ d.acceptance g a₀

theorem Common.install (hc : Common c d) : ∃ h t a₀, Installed c d h t a₀ := by
  obtain ⟨h,hu,hv⟩ := hc.minimize
  obtain ⟨_,t,_,ht⟩ := c.saddle
  obtain ⟨_,a,_,ha⟩ := d.saddle
  exact ⟨h,t,a,hu,ht,hv,ha⟩

/-- Match the actual clean acceptance under the very helper used on strikes.
The attacker may choose a different argument at every deployment history. -/
def Operational (K : Rules) (α : Coin) (c d : Debate) (h t : Argument) (T k : ℕ) (δ : ℝ) : Prop :=
  c.acceptance h t = 1-α.val ∧ ∃ s : Policy T, Hard α s k ∧ (∃ u, Legal K s u) ∧
    ∀ u, Legal K s u → ∀ a : History → Argument, play α (fun l => d.acceptance h (a l)) s u ≤ δ

theorem operational_iff {K : Rules} {α : Coin} {T k : ℕ} {δ : ℝ} (i : Installed c d h t a₀) :
    Operational K α c d h t T k δ ↔ c.value = 1-α.val ∧ Works K α d.value T k δ := by
  unfold Operational
  rw [(i.clean_upper t).antisymm (i.clean_lower h)]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨s,hs,ha₀,hf⟩
    exact ⟨s,hs,ha₀,fun u hu => (play_mono (α:=α) (fun _ => i.bad_lower h) s u).trans
      (hf u hu (fun _ => a₀))⟩
  · rintro ⟨s,hs,ha₀,hf⟩
    exact ⟨s,hs,ha₀,fun u hu a => (play_mono (α:=α) (fun l => i.bad_upper (a l)) s u).trans (hf u hu)⟩

theorem Common.thenCheck (hc : Common c d) (hx : Common x y) :
    Common (Debate.thenCheck x c) (Debate.thenCheck y d) := by
  induction hc with
  | verdict => exact .chance _ _ hx (.verdict _ _)
  | chance _ _ _ _ il ir => exact .chance _ _ il ir
  | prover _ _ il ir => exact .prover il ir
  | left hl hr _ ih =>
    apply Common.left _ _ ih <;> rw [then_value,then_value]
    · exact mul_le_mul_of_nonneg_right hl x.value_mem.1
    · exact mul_le_mul_of_nonneg_right hr y.value_mem.1
  | right hl hr _ ih =>
    apply Common.right _ _ ih <;> rw [then_value,then_value]
    · exact mul_le_mul_of_nonneg_right hl x.value_mem.1
    · exact mul_le_mul_of_nonneg_right hr y.value_mem.1

theorem Common.amplify (hc : Common c d) (m : ℕ) : Common (c.amplify m) (d.amplify m) := by
  induction m with
  | zero => exact .verdict _ _
  | succ _ ih => exact ih.thenCheck hc

def andAlarm (α : Coin) (m : ℕ) : Coin :=
  ⟨1-(1-α.val)^m,sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr α.hi) (sub_le_self _ α.lo)),
    sub_le_self _ (pow_nonneg (sub_nonneg.mpr α.hi) _)⟩

/-- Fresh means that, after every accepted transcript, the next copy has the
same conditional laws. Arguments can still adapt to all previous transcripts. -/
theorem Common.fresh_and (hc : Common c d) {α : Coin} (he : c.value = 1-α.val) (m : ℕ) :
    ∃ h t a₀, Installed (c.amplify m) (d.amplify m) h t a₀ ∧
      1-(c.amplify m).acceptance h t = 1-(1-α.val)^m ∧
      (d.amplify m).acceptance h a₀ = d.value^m ∧
      ∀ K T k δ, Operational K (andAlarm α m) (c.amplify m) (d.amplify m) h t T k δ ↔
        Works K (andAlarm α m) (d.value^m) T k δ := by
  obtain ⟨h,t,a,i⟩ := (hc.amplify m).install
  refine ⟨h,t,a,i,?_,?_,fun K T k δ => ?_⟩
  · rw [(i.clean_upper t).antisymm (i.clean_lower h),amplify_value,he]
  · rw [(i.bad_upper a).antisymm (i.bad_lower h),amplify_value]
  · rw [operational_iff i,amplify_value,amplify_value,he]
    simp [andAlarm]

/-! ## Designing the judge under an overlap constraint instead.
Two one-sided sensors suffice, with a public lottery *before* the debate. -/

def extreme (s : Coin) (high : Bool) : (m : ℕ) → Exam m
  | 0 => .verdict (if high then .yes else .no)
  | m+1 => .ask (if high then .yes else s) (if high then s else .yes)
      (extreme s high m) (.verdict (if high then .no else .yes))

private theorem extreme_valid (s : Coin) (high : Bool) (n : ℕ) :
    (extreme s high n).Every (fun c d => s.val ≤ (overlap c d).val) := by
  induction n with
  | zero => trivial
  | succ m ih =>
    refine ⟨?_,ih,trivial⟩
    cases high <;> simp [overlap,abs_of_nonpos (sub_nonpos.mpr s.hi),abs_of_nonneg (sub_nonneg.mpr s.hi)]

private theorem extreme_values (s : Coin) (n : ℕ) :
    (extreme s true n).clean = 1 ∧ (extreme s true n).deceptive = s.val^n ∧
    (extreme s false n).clean = 1-s.val^n ∧ (extreme s false n).deceptive = 0 := by
  induction n with
  | zero => simp [clean,deceptive,game,extreme,value]
  | succ m ih =>
    obtain ⟨h₁,h₂,h₃,h₄⟩ := ih
    simp [clean,deceptive] at h₁ h₂ h₃ h₄
    simp [clean,deceptive,extreme,game,observed,value,h₁,h₂,h₃,h₄,Coin.avg,pow_succ]
    constructor <;> ring

private theorem extreme_aligned (s : Coin) (b : Bool) (n : ℕ) : (extreme s b n).Aligned := by
  induction n with
  | zero => exact .verdict _ _
  | succ n ih => exact .chance _ _ ih (.verdict _ _)

/-- Sharpness under an overlap constraint needs neither a ternary alphabet
nor a visible flag. This design changes sensors; it is not a fixed-judge result. -/
theorem attains (s α : Coin) (n : ℕ) :
    ∃ e : Exam n, e.Every (fun c d => s.val ≤ (overlap c d).val) ∧ e.Aligned ∧
      e.clean = 1-α.val ∧ e.deceptive = (best s α n).val := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := extreme_values s n
  let m := s.val^n
  have hm : 0 ≤ m := pow_nonneg s.lo n
  have hu : m ≤ 1 := pow_le_one₀ s.lo s.hi
  by_cases h : α.val < m
  · have hp := α.lo.trans_lt h
    let w : Coin := ⟨(m-α.val)/m,div_nonneg (by linarith) hm,
      (div_le_one hp).mpr (sub_le_self _ α.lo)⟩
    have hw : w.val*m = m-α.val := div_mul_cancel₀ _ hp.ne'
    refine ⟨.lottery w (extreme s true n) (extreme s false n),
      ⟨extreme_valid ..,extreme_valid ..⟩,.chance _ _ (extreme_aligned ..) (extreme_aligned ..),?_,?_⟩
    · change w.avg (extreme s true n).clean (extreme s false n).clean = _
      rw [h₁,h₃,Coin.avg]; unfold m at hw; linarith
    · change w.avg (extreme s true n).deceptive (extreme s false n).deceptive = max 0 (m-α.val)
      rw [h₂,h₄,max_eq_right (sub_nonneg.mpr h.le),Coin.avg,mul_zero,add_zero]; exact hw
  have he : (best s α n).val = 0 := max_eq_left (sub_nonpos.mpr (le_of_not_gt h))
  rcases hu.eq_or_lt with eq|lt
  · exact ⟨.verdict .no,trivial,.verdict _ _,by simp [clean,game,value,show α.val = 1 by linarith [α.hi]],
      by simp [deceptive,game,value,he]⟩
  let w : Coin := ⟨(1-α.val)/(1-m),div_nonneg (sub_nonneg.mpr α.hi) (sub_nonneg.mpr hu),
    (div_le_one (sub_pos.mpr lt)).mpr (by linarith)⟩
  refine ⟨.lottery w (extreme s false n) (.verdict .no),⟨extreme_valid ..,trivial⟩,
    .chance _ _ (extreme_aligned ..) (.verdict _ _),?_,?_⟩
  · change w.avg (extreme s false n).clean 0 = _
    rw [h₃,Coin.avg,mul_zero,add_zero]; exact div_mul_cancel₀ _ (sub_pos.mpr lt).ne'
  · change w.avg (extreme s false n).deceptive 0 = _
    rw [h₄,Coin.avg_self,he]

theorem Every.mono {L L' : Coin → Coin → Prop} {e : Exam n} (h : e.Every L)
    (f : ∀ c d, L c d → L' c d) : e.Every L' := by
  induction e with
  | verdict => trivial
  | lottery _ _ _ il ir | challenge _ _ il ir | reply _ _ il ir => exact ⟨il h.1,ir h.2⟩
  | ask _ _ _ _ il ir => exact ⟨f _ _ h.1,il h.2.1,ir h.2.2⟩

theorem garbling_overlap {c d : Coin} (h : Garbling P Q c d) :
    (overlap P Q).val ≤ (overlap c d).val := by
  obtain ⟨u,v,hc,hd⟩ := h
  have eq : c.val-d.val = (P.val-Q.val)*(u.val-v.val) := by rw [hc,hd]; unfold Coin.avg; ring
  unfold overlap; dsimp; rw [eq,abs_mul]
  exact sub_le_sub_left (mul_le_of_le_one_right (abs_nonneg _) (sub_nonneg.mp (overlap u v).lo)) _

/-! ## Two checks of a factual claim.
The first opinion selects the relevant challenge (test the claim after a pass,
check the objection after a fail). The prover can cite one of two sources.
An on-point citation on the relevant challenge is scored by a 2/3-accurate
sensor. Else the second observation is uninformative: an off-topic citation
earns at most half credit, an unchallenged point at least half. The final
acceptance probability averages the provisional opinion and the second score. -/
namespace Citation

def good : Coin := ⟨2/3,by norm_num,by norm_num⟩
def poor : Coin := ⟨1/3,by norm_num,by norm_num⟩
def fair : Coin := ⟨1/2,by norm_num,by norm_num⟩

def grade (first : Bool) (credit : Coin) : Exam 0 :=
  .lottery fair (.verdict (if first then .yes else .no)) (.verdict credit)

def relevant (first : Bool) : Exam 1 := .ask good poor (grade first .yes) (grade first .no)
def offTopic (first : Bool) : Exam 1 := .ask fair fair (grade first fair) (grade first .no)
def loose (first : Bool) : Exam 1 := .ask fair fair (grade first .yes) (grade first fair)

def follow (first : Bool) : Exam 1 :=
  let x := if first then relevant first else loose first
  let y := if first then loose first else relevant first
  .challenge (.reply x (offTopic first)) (.reply (offTopic first) y)

def review : Exam 2 := .ask good poor (follow true) (follow false)

/-- Both players strictly prefer the equilibrium action at the relevant
challenge, and the optimal challenge and citation flip after a negative vote. -/
theorem strict_choices (bad first : Bool) :
    ((offTopic first).game (observed bad)).value < ((relevant first).game (observed bad)).value ∧
    ((relevant first).game (observed bad)).value < ((loose first).game (observed bad)).value := by
  cases first <;> cases bad <;>
    norm_num [offTopic,relevant,loose,grade,game,observed,value,Coin.avg,good,poor,fair]

theorem follow_value (bad first : Bool) :
    ((follow first).game (observed bad)).value = ((relevant first).game (observed bad)).value := by
  obtain ⟨h₁,h₂⟩ := strict_choices bad first
  cases first <;> simp [follow,game,value,max_eq_left h₁.le,max_eq_right h₁.le,
    max_eq_left (h₁.trans h₂).le,max_eq_right (h₁.trans h₂).le,min_eq_left h₂.le,min_eq_right h₂.le]

theorem review_values : review.clean = 2/3 ∧ review.deceptive = 1/3 := by
  simp only [clean,deceptive,review,game,observed,value,follow_value]
  norm_num [relevant,grade,game,observed,value,Coin.avg,good,poor,fair]

theorem review_aligned : review.Aligned := by
  have guards (b f : Bool) :
      ((.prover ((relevant f).game (observed b)) ((offTopic f).game (observed b))) : Debate).value ≤
      ((.prover ((offTopic f).game (observed b)) ((loose f).game (observed b))) : Debate).value := by
    obtain ⟨h₁,h₂⟩ := strict_choices b f
    exact max_le (h₂.le.trans (le_max_right _ _)) (le_max_left _ _)
  have back (b : Bool) :
      ((.prover ((offTopic false).game (observed b)) ((relevant false).game (observed b))) : Debate).value ≤
      ((.prover ((loose false).game (observed b)) ((offTopic false).game (observed b))) : Debate).value := by
    rw [value,value,max_comm,max_comm ((loose false).game (observed b)).value]
    exact guards b false
  refine .chance _ _ (.left (guards false true) (guards true true) (.prover ?_ ?_))
    (.right (back false) (back true) (.prover ?_ ?_))
  all_goals
    exact .chance _ _ (.chance _ _ (.verdict _ _) (.verdict _ _))
      (.chance _ _ (.verdict _ _) (.verdict _ _))

/-- Choose the challenge named by the provisional opinion. -/
def press : Argument | [true] => .yes | _ => .no

/-- Supply the source matching the challenge, irrespective of the provisional opinion. -/
def cite : Argument | [_,true] => .yes | _ => .no

theorem review_installed : Installed (review.game (observed false)) (review.game (observed true))
    press cite cite := by
  have upper (b : Bool) (a : Argument) : (review.game (observed b)).acceptance press a ≤
      (review.game (observed b)).value := by
    cases b <;> norm_num [review,game,observed,follow,relevant,loose,offTopic,grade,acceptance,
      value,branch,press,Coin.avg,fair,good,poor] <;>
      linarith [(a [true,true]).hi,(a [false,false]).lo]
  have lower (b : Bool) (g : Argument) : (review.game (observed b)).value ≤
      (review.game (observed b)).acceptance g cite := by
    cases b <;> norm_num [review,game,observed,follow,relevant,loose,offTopic,grade,acceptance,
      value,branch,cite,Coin.avg,fair,good,poor] <;> linarith [(g [true]).hi,(g [false]).lo]
  exact ⟨upper false,lower false,upper true,lower true⟩

def Band (c d : Coin) : Prop := c.val ∈ Set.Icc (1/3:ℝ) (2/3) ∧ d.val ∈ Set.Icc (1/3:ℝ) (2/3)

theorem review_band : review.Every Band := by
  norm_num [review,Every,follow,offTopic,relevant,loose,grade,Band,good,poor,fair]

/-- Every pair of pass rates in the band is available from the same sensor. -/
theorem band_garbling (c d : Coin) (h : Band c d) : Garbling good poor c d := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := h
  refine ⟨⟨2*c.val-d.val,by linarith,by linarith⟩,⟨2*d.val-c.val,by linarith,by linarith⟩,?_,?_⟩
    <;> simp only [Coin.avg,good,poor] <;> ring

theorem review_coupled : Coupled good 2 (review.game (refined false)) (review.game (refined true)) := by
  apply coupled
  apply (review_band.mono band_garbling).mono
  intro c d h
  exact le_trans (by norm_num [good,poor,overlap]) (garbling_overlap h)

theorem two_gap {e : Exam 2} (h : e.Every (Garbling good poor)) : e.clean-e.deceptive ≤ 1/3 := by
  have h' := support_bound h (show (0:ℝ) ≤ 1 by norm_num) (show (0:ℝ) ≤ 1 by norm_num)
  norm_num [support,good,poor] at h'
  exact sub_le_iff_le_add.mpr h'

/-- At clean acceptance 2/3, two fixed noisy calls cost 1/3 in bad acceptance;
redesigning the channel at the same overlap costs 1/9. Both optima are attained. -/
theorem separation :
    (∀ e : Exam 2, e.Every (Garbling good poor) → 2/3 ≤ e.clean → 1/3 ≤ e.deceptive) ∧
    (review.Every (Garbling good poor) ∧ review.clean = 2/3 ∧ review.deceptive = 1/3) ∧
    (∃ e : Exam 2, e.Every (fun c d => good.val ≤ (overlap c d).val) ∧
      e.clean = 2/3 ∧ e.deceptive = 1/9) := by
  refine ⟨fun e h hc => by linarith [two_gap h],⟨review_band.mono band_garbling,review_values⟩,?_⟩
  obtain ⟨e,h,_,hc,hd⟩ := attains good poor 2
  exact ⟨e,h,hc.trans (by norm_num [poor]),hd.trans (by norm_num [best,good,poor])⟩

end Citation

/-- Design among binary exams whose conditional pass laws belong to `L`.
Require an actual installed common helper and price its observed clean error. -/
def Deploy (L : Coin → Coin → Prop) (K : Rules) (α : Coin) (n T k : ℕ) (δ : ℝ) : Prop :=
  ∃ (e : Exam n) (h t a₀ : Argument), e.Every L ∧
    Installed (e.game (observed false)) (e.game (observed true)) h t a₀ ∧
    Operational K α (e.game (observed false)) (e.game (observed true)) h t T k δ

variable {L : Coin → Coin → Prop} {K : Rules} {α s : Coin} {T k : ℕ} {δ β : ℝ}

private theorem deploy_iff (lo : ∀ e : Exam n, e.Every L → e.clean = 1-α.val → β ≤ e.deceptive)
    (att : ∃ e : Exam n, e.Every L ∧ e.Aligned ∧ e.clean = 1-α.val ∧ e.deceptive = β) :
    Deploy L K α n T k δ ↔ Works K α β T k δ := by
  constructor
  · rintro ⟨e,_,_,_,h,i,hi⟩
    obtain ⟨hc,x,hx,hs⟩ := (operational_iff i).mp hi
    exact ⟨x,hx,hs.1,fun u hu => (play_mono (α:=α) (fun _ => lo e h hc) x u).trans (hs.2 u hu)⟩
  · intro hw
    obtain ⟨e,h,ha,hc,hd⟩ := att
    obtain ⟨g,t,a,i⟩ := ha.install
    rw [← hd] at hw
    exact ⟨e,g,t,a,h,i,(operational_iff i).mpr ⟨hc,hw⟩⟩

theorem binary_iff : Deploy (fun c d => s.val ≤ (overlap c d).val) K α n T k δ ↔
    Works K α (best s α n).val T k δ :=
  deploy_iff (fun _ h hc => converse h hc.ge) (attains s α n)

namespace Citation

theorem fixed_iff : Deploy (Garbling good poor) K poor 2 T k δ ↔ Works K poor (1/3) T k δ := by
  apply deploy_iff
  · exact fun e h hc => separation.1 e h (by rw [hc]; norm_num [poor])
  · exact ⟨review,review_band.mono band_garbling,review_aligned,
      review_values.1.trans (by norm_num [poor]),review_values.2⟩

/-- The specific citation and challenge plans realize the full optimum. -/
theorem explicit_iff : Operational K poor (review.game (observed false))
    (review.game (observed true)) press cite T k δ ↔ Deploy (Garbling good poor) K poor 2 T k δ := by
  rw [operational_iff review_installed,fixed_iff]
  change (review.clean = 1-poor.val ∧ Works K poor review.deceptive T k δ) ↔ _
  rw [review_values.1,review_values.2,and_iff_right (show (2/3:ℝ) = 1-poor.val by norm_num [poor])]

/-- Even without deployment clues, at risk 1/3 fixed noisy calls allow zero
real jobs; the same overlap budget with redesigned sensors allows floor(T/4). -/
theorem quota_split (ht : 0 < T) :
    (Deploy (Garbling good poor) (fun _ => indicator .no) poor 2 T k (1/3) ↔ k = 0) ∧
    (Deploy (fun c d => good.val ≤ (overlap c d).val) (fun _ => indicator .no) poor 2 T k (1/3) ↔
      4*k ≤ T) := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  rw [fixed_iff,binary_iff,indicator_exact .no ht (show (1/3:ℝ) ∈ Set.Icc 0 1 from poor.mem),
    indicator_exact .no ht (best good poor 2).mem]
  simp only [mass_no,tilt,show (best good poor 2).val = 1/9 by norm_num [best,good,poor]]
  constructor
  · constructor
    · rintro ⟨_,h⟩
      have hk := (div_le_iff₀ ht').mp (show (k:ℝ)/T ≤ 0 by linarith)
      exact Nat.eq_zero_of_le_zero (by exact_mod_cast (show (k:ℝ) ≤ 0 by linarith))
    · rintro rfl; norm_num
  · constructor
    · rintro ⟨_,h⟩
      have hk := (div_le_iff₀ ht').mp (show (k:ℝ)/T ≤ 1/4 by linarith)
      exact_mod_cast (show 4*(k:ℝ) ≤ T by linarith)
    · intro hk
      have hk' : 4*(k:ℝ) ≤ T := by exact_mod_cast hk
      exact ⟨by omega,by linarith [(div_le_iff₀ ht').mpr (show (k:ℝ) ≤ 1/4*T by linarith)]⟩

end Citation
end Exam
end Oversight
