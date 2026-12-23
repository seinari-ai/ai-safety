import Debate.Countergames

/-! # Conditional reliability versus the reliability of each isolated answer -/
noncomputable section
namespace Debate
open Arena

lemma bayes_pos {p : Coin} (hp : 0 < p.val) (hq : p.val < 1) (n : ℕ) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : 0 < bayes p n a b := by
  induction n generalizing a b with
  | zero => rw [bayes_zero]; exact lt_min ha hb
  | succ n ih =>
    have ht := sub_pos.mpr hq
    rw [bayes_step]; exact add_pos (ih (by positivity) (by positivity)) (ih (by positivity) (by positivity))

lemma exact_zero (p : Coin) (n : ℕ) : opt (cap p) n ≤ 0 ↔ p.val = 1 ∧ 0 < n := by
  cases n with
  | zero => norm_num [opt,err,tie,half]
  | succ n =>
    simp only [Nat.succ_pos,and_true]
    constructor
    · intro h
      by_contra hn
      have hu : (cap p).val < 1 := max_lt (by norm_num) (lt_of_le_of_ne p.2.2 hn)
      have hp : 0 < (cap p).val := lt_max_of_lt_left (by norm_num)
      have he := bayes_pos hp hu (n+1) zero_lt_one zero_lt_one
      unfold bayes at he; unfold opt at h; linarith
    · intro h
      have e : (cap p).val = 1 := by norm_num [cap,h]
      exact (opt_rate (cap p).2 _).trans (by simp [e])

/-- Contrast with a ground-truth leaf oracle, at every finite budget that
allows two names. Below certainty finite repetition cannot give zero error. -/
theorem Dispute.certainty {W Q : Type} [Fintype W] {D : Dispute W Q} {x y : W}
    (hx : D.root x = true) (hy : D.root y = false) (p : Coin) {n m : ℕ} (hm : 2*bits W+n ≤ m) :
    D.Feasible p n m 0 ↔ D.Separated ∧ p.val = 1 ∧ 0 < n := by
  rw [sharp hx hy hm,exact_zero]; norm_num

namespace Echo

/-- Deterministic commitment to an observed bit, without access to truth. -/
def vote (b : Bool) : Plan (Arena.decide (id : Bool → Bool)) :=
  .mix (if b then one else zero) .done .done

def point (b : Bool) := Band.fixed (if b then one else zero)

/-- Echo the most recently observed bit a further n times. -/
def tail : ℕ → Bool → Arena Bool
  | 0, _ => Arena.decide id
  | n+1, b => .hear (fun _ => point b) (tail n true) (tail n false)

def first (p : Coin) (w : Bool) := Band.fixed (if w then p else
  ⟨1-p.val,sub_nonneg.mpr p.2.2,sub_le_self _ p.2.1⟩)

def panel (p : Coin) (n : ℕ) : Arena Bool := .hear (first p) (tail n true) (tail n false)

/-- Commit now, reading through any remaining observations. -/
def keep (answer : Bool) : (n : ℕ) → (b : Bool) → Plan (tail n b)
  | 0, _ => vote answer
  | n+1, _ => .follow (keep answer n true) (keep answer n false)

/-- Follow the bit at a specified coordinate. Index zero means the bit
just received; the next coordinate discards that observation. -/
def atBit : (n : ℕ) → (b : Bool) → Fin (n+1) → Plan (tail n b)
  | 0,b,_ => vote b
  | n+1,b,i => Fin.cases (keep b (n+1) b) (fun j =>
      .follow (atBit n true j) (atBit n false j)) i

def read (p : Coin) (n : ℕ) (i : Fin (n+1)) : Plan (panel p n) :=
  .follow (atBit n true i) (atBit n false i)

lemma vote_loss (w b : Bool) (u : Play w (Arena.decide id)) :
    loss w (vote b) u = if b = w then 0 else 1 := by
  cases u with | see x y =>
  cases x; cases y
  rw [vote]; erw [loss,loss,loss]; cases b <;> cases w <;> simp [avg,one,zero]

lemma keep_loss (w a : Bool) (n : ℕ) (b : Bool) (u : Play w (tail n b)) :
    loss w (keep a n b) u = if a = w then 0 else 1 := by
  induction n generalizing b with
  | zero => exact vote_loss _ _ u
  | succ n ih =>
    cases u with | send q h x y =>
    rw [keep]; erw [loss,ih,ih,avg_same]

lemma at_loss (w : Bool) (n : ℕ) (b : Bool) (i : Fin (n+1)) (u : Play w (tail n b)) :
    loss w (atBit n b i) u = if b = w then 0 else 1 := by
  induction n generalizing b with
  | zero => exact vote_loss _ _ u
  | succ n ih =>
    cases i using Fin.cases with
    | zero => exact keep_loss w b (n+1) b u
    | succ j =>
      cases u with | send q h x y =>
      have he : q = (if b then one else zero : Coin).val := le_antisymm h.2 h.1
      erw [loss,ih,ih,he]
      cases b <;> simp [avg,one,zero]

/-- At every position, in either world, under every play, the marginal
error of using the judgment at this position is exactly `1-p`. -/
theorem marginal (p : Coin) (n : ℕ) (w : Bool) (i : Fin (n+1)) (u : Play w (panel p n)) :
    loss w (read p n i) u = 1-p.val := by
  cases u with | send q h x y =>
  have he : q = (first p w).lo := le_antisymm h.2 h.1
  rw [read]; erw [loss,at_loss,at_loss,he]
  cases w <;> simp [first,Band.fixed,avg]

lemma limited (p : Coin) (n : ℕ) : Limited true false p.val 1 (panel p n) := by
  have h (b : Bool) : Limited true false p.val 0 (tail n b) := by
    induction n generalizing b with
    | zero => exact Limited.decision (truth := id) rfl rfl
    | succ n ih => exact .publicBit ⟨_,(point b).low,(point b).low⟩ (ih true) (ih false)
  refine .check ⟨one,zero,?_,?_⟩ (h true) (h false)
  · simpa [avg,one,zero,first,Band.fixed] using (first p true).low
  · simpa [avg,one,zero,first,Band.fixed] using (first p false).low

/-- Access to the full transcript has the value of one observation,
regardless of the number of highly accurate marginal judgments. -/
theorem exact (p : Coin) (hp : 1/2 ≤ p.val) (n : ℕ) (δ : ℝ) :
    (panel p n).Meets (fun _ => δ) ↔ 1-p.val ≤ δ := by
  constructor
  · intro h
    have he := opt_one p
    rw [min_eq_right (by linarith : 1-p.val ≤ 1/2)] at he
    simp only [cap,max_eq_right hp] at he
    rw [← he]; exact (limited p n).minimax p.2 h
  · exact fun h => ⟨read p n 0,fun w u => (marginal _ _ w _ u).trans_le h⟩

end Echo
end Debate
