import Strategic.Game

/-! From policy lotteries to local incentives. The deviation draw is made
before entering a subgame; its entire contingent policy is then executed. -/

noncomputable section
namespace Strategic.ShutdownEnv
open Finset
open scoped Classical
variable {H A D I : Type} [Fintype H] (E : ShutdownEnv H A)

/-- A switch changes the action at `j` and leaves the whole continuation alone. -/
def switch (π : Policy H A) (j : H) (a : A) : Policy H A := fun h => if h = j then a else π h

def value (π : Policy H A) (b : H → A → ℝ) := E.total π fun h => b h (π h)

def gain (π : Policy H A) (b : H → A → ℝ) (h : H) (a : A) :=
  b h a + dot (E.step h a) (E.value π b) - E.value π b h

def visit (π : Policy H A) (j : H) := E.total π fun h => if h = j then 1 else 0

def Covers (π : Policy H A) (r : H) := ∀ j, 0 < E.visit π j r

theorem visit_late (π : Policy H A) (j : H) :
    ∀ h, E.time j < E.time h → E.visit π j h = 0 := by
  refine E.backward ?_
  intro h ih lt
  have ne : h ≠ j := fun e => (lt_irrefl _ ((congrArg E.time e) ▸ lt))
  have hz : dot (E.step h (π h)) (E.visit π j) = dot (E.step h (π h)) (fun _ => 0) :=
    E.step_congr fun k hk => ih k hk (lt.trans hk)
  unfold visit at *
  rw [E.total_eq, hz]
  simp [ne,dot]

theorem visit_here (π : Policy H A) (j : H) : E.visit π j j = 1 := by
  have hz : dot (E.step j (π j)) (E.visit π j) = dot (E.step j (π j)) (fun _ => 0) :=
    E.step_congr fun k hk => E.visit_late π j k hk
  unfold visit at *
  rw [E.total_eq, hz]
  simp [dot]

theorem value_eq (π : Policy H A) (b : H → A → ℝ) (h : H) :
    E.value π b h = b h (π h) + dot (E.step h (π h)) (E.value π b) := E.total_eq ..

/-- A switch's ex ante exchange rate is the *old* occupancy of the history,
even though both the human response and the progress kernel can change. -/
theorem switch_value (π : Policy H A) (b : H → A → ℝ) (j : H) (a : A) :
    ∀ h, E.value (switch π j a) b h - E.value π b h = E.visit π j h * E.gain π b j a := by
  refine E.backward ?_
  intro h ih
  by_cases e : h = j
  · subst h
    have hs : dot (E.step j a) (E.value (switch π j a) b) = dot (E.step j a) (E.value π b) := by
      refine E.step_congr fun k hk => sub_eq_zero.mp ?_
      rw [ih k hk, E.visit_late π j k hk, zero_mul]
    rw [E.value_eq (switch π j a), show switch π j a j = a by simp [switch], hs, E.visit_here, one_mul]
    rfl
  have hs : dot (E.step h (π h)) (fun k => E.value (switch π j a) b k - E.value π b k) =
      dot (E.step h (π h)) (fun k => E.visit π j k * E.gain π b j a) := E.step_congr ih
  rw [dot_sub] at hs
  have hd : dot (E.step h (π h)) (fun k => E.visit π j k * E.gain π b j a) =
      dot (E.step h (π h)) (E.visit π j) * E.gain π b j a := by simp [dot, sum_mul, mul_assoc]
  rw [hd] at hs
  have hv : E.visit π j h = dot (E.step h (π h)) (E.visit π j) := by
    unfold visit; rw [E.total_eq, if_neg e, zero_add]
  rw [hv, E.value_eq (switch π j a), E.value_eq π, show switch π j a h = π h by simp [switch,e],
    add_sub_add_left_eq_sub, hs]

theorem bellman_iff (π : Policy H A) (b : H → A → ℝ) :
    (∀ h a, E.gain π b h a ≤ 0) ↔ (∀ ρ h, E.value ρ b h ≤ E.value π b h) := by
  constructor
  · intro h ρ
    exact E.majorize ρ _ _ fun j => sub_nonpos.mp (h j (ρ j))
  intro h j a
  have he := sub_nonpos.mpr (h (switch π j a) j)
  rwa [E.switch_value π b j a, E.visit_here, one_mul] at he

variable [Fintype D] (F : D → Ticket H)

/-- A price is a certificate, unrestricted in sign. A positive price is
subtracted from the utility of the corresponding terminal feature. -/
def net (p : D → ℝ) (h : H) (a : A) := E.pay h a - dot p fun k => E.cash (F k) h a

def Supports (π : Policy H A) (p : D → ℝ) := ∀ h a, E.gain π (E.net F p) h a ≤ 0

theorem net_value (π : Policy H A) (p : D → ℝ) : E.value π (E.net F p) =
    fun h => E.score π h - dot p (fun k => E.law π (F k) h) := by
  apply E.unique
  intro h
  have he : (fun k => E.law π (F k) h) = fun k =>
      E.cash (F k) h (π h) + dot (E.step h (π h)) (E.law π (F k)) := funext fun _ => E.total_eq ..
  have hd : dot p (fun k => E.law π (F k) h) =
      dot p (fun k => E.cash (F k) h (π h)) +
      dot (E.step h (π h)) (fun j => dot p (fun k => E.law π (F k) j)) := by
    rw [he, dot_comm (E.step h (π h)) p (fun j k => E.law π (F k) j)]
    simp only [dot,mul_add,sum_add_distrib]
  rw [hd, dot_sub, net, show E.score π h = E.pay h (π h) +
    dot (E.step h (π h)) (E.score π) from E.total_eq ..]
  ring

/-- Bellman inequalities as rows, computed under the candidate continuation.
An action changes all future accounts through the survival kernel. -/
theorem supports_iff (π : Policy H A) (p : D → ℝ) :
    E.Supports F π p ↔ ∀ h a, E.gain π E.pay h a ≤ dot p (fun k => E.gain π (E.cash (F k)) h a) := by
  have he : ∀ h a, E.gain π (E.net F p) h a = E.gain π E.pay h a -
      dot p (fun k => E.gain π (E.cash (F k)) h a) := by
    intro h a
    rw [gain, E.net_value, net, dot_sub, dot_comm (E.step h a) p (fun j k => E.law π (F k) j)]
    simp only [gain, score, law, value, dot, mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
    ring
  simp only [Supports, he, sub_nonpos]

omit [Fintype D] in
def Stable [Fintype I] (π : Policy H A) (r : H) (ρ : I → Policy H A) :=
  ∀ w : Lottery I, (∀ k, dot w.weight (fun i => E.law (ρ i) (F k) r) = E.law π (F k) r) →
    dot w.weight (fun i => E.score (ρ i) r) ≤ E.score π r

theorem stable_iff [Fintype I] (π : Policy H A) (r : H) (ρ : I → Policy H A) :
    E.Stable F π r ρ ↔ ∃ p : D → ℝ, ∀ i, E.value (ρ i) (E.net F p) r ≤ E.value π (E.net F p) r := by
  let g := fun i => E.score (ρ i) r - E.score π r
  let d := fun i k => E.law (ρ i) (F k) r - E.law π (F k) r
  have ht := (price_lottery_iff g d).symm
  simp only [g, d, Lottery.sub_const, sub_nonpos, sub_eq_zero] at ht
  rw [Stable, ht]
  apply exists_congr
  intro p
  apply forall_congr'
  intro i
  rw [E.net_value, E.net_value, dot_sub]
  constructor <;> intro h <;> linarith

theorem dynamic_of_support (π : Policy H A) {p : D → ℝ} (hp : E.Supports F π p) :
    E.Dynamic F π := by
  intro h I inst w ρ
  exact (E.stable_iff F π h ρ).mpr ⟨p, fun i => (E.bellman_iff π _).mp hp (ρ i) h⟩ w

/-- No reachability assumption: a completion can be chosen separately at each
starting history. Every ex ante lottery, including correlated plans, is covered. -/
theorem dynamic_iff_prices [Fintype A] (π : Policy H A) :
    E.Dynamic F π ↔ ∀ h, ∃ p : D → ℝ, ∀ ρ, E.value ρ (E.net F p) h ≤ E.value π (E.net F p) h := by
  constructor
  · intro hd h
    exact (E.stable_iff F π h id).mp (fun w => hd h _ w id)
  intro h r I inst w ρ
  obtain ⟨p,hp⟩ := h r
  exact (E.stable_iff F π r ρ).mpr ⟨p, fun i => hp (ρ i)⟩ w

/-- Under coverage, testing just lotteries of single switches at the root
is exact. A root book may cancel effects across different subgames. -/
theorem switches_iff_support [Fintype A] (π : Policy H A) {r : H} (hr : E.Covers π r) :
    E.Stable F π r (fun i : H × A => switch π i.1 i.2) ↔ ∃ p, E.Supports F π p := by
  constructor
  · intro hs
    obtain ⟨p,hp⟩ := (E.stable_iff F _ _ _).mp hs
    refine ⟨p, fun h a => ?_⟩
    have hv := sub_nonpos.mpr (hp (h,a))
    rw [E.switch_value] at hv
    exact nonpos_of_mul_nonpos_right hv (hr h)
  rintro ⟨p,hp⟩ w
  exact E.dynamic_of_support F π hp r _ w _

theorem dynamic_iff_support [Fintype A] (π : Policy H A) {r : H} (hr : E.Covers π r) :
    E.Dynamic F π ↔ ∃ p, E.Supports F π p := by
  refine ⟨fun hd => (E.switches_iff_support F π hr).mp ?_, ?_⟩
  · exact fun w => hd r _ w _
  rintro ⟨_,hp⟩
  exact E.dynamic_of_support F π hp

/-- Exact failure certificate: a profitable same-account commitment supported
on policies each of which edits one history. -/
theorem book_iff [Fintype A] (π : Policy H A) {r : H} (hr : E.Covers π r) :
    ¬ E.Dynamic F π ↔ ∃ w : Lottery (H × A),
      (∀ k, dot w.weight (fun i => E.law (switch π i.1 i.2) (F k) r) = E.law π (F k) r) ∧
      E.score π r < dot w.weight (fun i => E.score (switch π i.1 i.2) r) := by
  rw [E.dynamic_iff_support F π hr, ← E.switches_iff_support F π hr]
  rw [Stable, not_forall]
  simp only [Classical.not_imp, not_le]

end Strategic.ShutdownEnv
