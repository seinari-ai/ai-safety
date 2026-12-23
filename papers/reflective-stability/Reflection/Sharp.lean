import Reflection.Trust

/-! Sharp, profile-free finite-horizon bounds. With acceptance probability at most
p they form a *truncated binomial expectation*, not the truncation of a mean.
The extremizer is a single, fixed line of programs for all horizons. -/
noncomputable section
namespace Reflection.Market
variable {S E B : Type*} {M : Market S E} {A : Background S E B} {r : Oracle E}
  {P : Code S E B} {x : Oracle (E ⊕ B)} {allow : E → Prop} {o u : S}

/-- Pascal recursion for E[min(1, z + d·Binomial(n,p))]. -/
def damage (d : ℝ) (p : Prob) : ℕ → ℝ → ℝ
  | 0, z => min 1 z
  | n + 1, z => mix p (damage d p n (z + d)) (damage d p n z)

namespace damage
variable {d : ℝ} {p : Prob}

lemma mono (d : ℝ) (p : Prob) (n : ℕ) : Monotone (damage d p n) := by
  induction n with
  | zero => exact fun _ _ h => min_le_min le_rfl h
  | succ n ih => exact fun _ _ h => mix_mono p (ih (add_le_add_left h _)) (ih h)

lemma step (hd : 0 ≤ d) (p : Prob) (n : ℕ) (z : ℝ) :
    damage d p n z ≤ damage d p (n + 1) z :=
  (mix_same p _).symm.trans_le (mix_mono p (mono d p n (le_add_of_nonneg_right hd)) le_rfl)

lemma more (hd : 0 ≤ d) (p : Prob) (z : ℝ) : Monotone fun n => damage d p n z :=
  monotone_nat_of_le_succ fun n => step hd p n z

lemma higher_probability {a b : ℝ} (hab : b ≤ a) {q : Prob} (h : q ≤ p) :
    mix q a b ≤ mix p a b := by
  have := mul_nonneg (sub_nonneg.mpr (show (q : ℝ) ≤ p from h)) (sub_nonneg.mpr hab)
  unfold mix; linarith

@[simp] theorem certain (d : ℝ) (n : ℕ) (z : ℝ) : damage d 1 n z = min 1 (z + n * d) := by
  induction n generalizing z with
  | zero => simp [damage]
  | succ n ih => rw [damage, mix_one, ih, Nat.cast_succ]; congr 1; ring

@[simp] theorem never (d : ℝ) (n : ℕ) (z : ℝ) : damage d 0 n z = min 1 z := by
  induction n <;> simp_all [damage]

@[simp] theorem free (p : Prob) (n : ℕ) (z : ℝ) : damage 0 p n z = min 1 z := by
  induction n <;> simp_all [damage]

lemma saturated (hd : 0 ≤ d) (p : Prob) (n : ℕ) {z : ℝ} (hz : 1 ≤ z) : damage d p n z = 1 := by
  induction n generalizing z with
  | zero => exact min_eq_left hz
  | succ n ih => rw [damage, ih (hz.trans (le_add_of_nonneg_right hd)), ih hz, mix_same]

/-- When one successful rewrite can cost the whole unit, loss is the chance of
at least one acceptance, including under fully adaptive proposals. -/
theorem catastrophic (hd : 1 ≤ d) (p : Prob) (n : ℕ) :
    damage d p n 0 = 1 - (1 - (p : ℝ)) ^ n := by
  induction n with
  | zero => simp [damage]
  | succ n ih =>
    rw [damage, zero_add, saturated (by linarith : 0 ≤ d) p n hd, ih, pow_succ]
    unfold mix; ring

theorem positive (hd : 0 < d) (hp : p ≠ 0) {n : ℕ} (hn : n ≠ 0) : 0 < damage d p n 0 := by
  apply lt_of_lt_of_le _ (more hd.le p 0 (show 1 ≤ n by omega))
  have hp' : 0 < (p : ℝ) := lt_of_le_of_ne p.2.1 (Ne.symm (mt Set.Icc.coe_eq_zero.mp hp))
  simpa [damage, mix] using mul_pos hp' (lt_min zero_lt_one hd)

end damage

/-- Each enabled, supported edge costs at most d and accepts with probability
at most p. The hypothesis is local; no independence between *proposals* is used. -/
theorem Plan.local_bound (h : M.Fits A r P x) {d : ℝ} (hd : 0 ≤ d) (p : Prob)
    (cap : ∀ e, allow e → r e ≠ 0 → M.debit e ≤ d ∧ r e ≤ p)
    (t : M.Plan allow u) {n : ℕ} (hn : t.height ≤ n) {z : ℝ} (hz : loss P x o u ≤ z) :
    t.eval r (loss P x o) ≤ damage d p n z := by
  induction t generalizing n z with
  | stop v =>
    have h₁ := h.potential (.range o v)
    exact (le_min h₁ hz).trans (damage.more hd p z (Nat.zero_le n))
  | toss q y w hy hw =>
    rw [Plan.height, max_le_iff] at hn
    exact mix_le q (hy hn.1 hz) (hw hn.2 hz)
  | offer e he y w hy hw =>
    cases n with
    | zero => simp [Plan.height] at hn
    | succ n =>
      rw [Plan.height, Nat.succ_le_succ_iff, max_le_iff] at hn
      have hn' := hw hn.2 hz
      by_cases hp : r e = 0
      · rw [Plan.eval, hp, mix_zero]; exact hn'.trans (damage.step hd p n z)
      obtain ⟨hc, hq⟩ := cap e he hp
      have hnext : loss P x o (M.dst e) ≤ z + d := by
        have hl := h.potential (.yes e hp)
        unfold loss at *; linarith
      exact (mix_mono (r e) (hy hn.1 hnext) hn').trans
        (damage.higher_probability (damage.mono d p n (le_add_of_nonneg_right hd)) hq)

/-- The nonnegative one-acceptance loss for a minimum probability threshold t. -/
def allowance (ε : ℝ) (t : Prob) := max 0 (2 * ε - (2 * (t : ℝ) - 1))

theorem Plan.uniform_bound (h : M.Fits A r P x) {ε : ℝ} {t p : Prob}
    (cap : ∀ e, allow e → M.error e ≤ ε ∧ t ≤ M.threshold e ∧ r e ≤ p)
    (a : M.Plan allow o) {n : ℕ} (hn : a.height ≤ n) :
    a.regret P x ≤ damage (allowance ε t) p n 0 := by
  rw [a.regret_eq h]
  refine a.local_bound h (le_max_left _ _) p ?_ hn (by simp [loss])
  intro e he _
  obtain ⟨he', ht, hp⟩ := cap e he
  refine ⟨le_trans ?_ (le_max_right _ _), hp⟩
  have ht' : (t : ℝ) ≤ M.threshold e := ht
  unfold debit margin; linarith

/-! Attainment. Here the response parameters are fixed across all attempts,
including fresh calls on exactly the same proposal after a rejection. -/
namespace Line

def market (ε : ℝ) (hε : 0 ≤ ε) (t : Prob) : Market ℕ ℕ :=
  ⟨id, Nat.succ, fun _ => t, fun _ => ε, fun _ => hε⟩

def V (d : ℝ) (k : ℕ) : ℝ := 1 - min 1 (k * d)

lemma valid {d : ℝ} (hd : 0 ≤ d) (k : ℕ) : V d k ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr (min_le_left _ _), sub_le_self _ (le_min zero_le_one (by positivity))⟩

variable {ε : ℝ} (hε : 0 ≤ ε) (t : Prob)

def rate (p : Prob) := if 2 * (t : ℝ) - 1 ≤ 2 * ε then p else (0 : Prob)

lemma potential (ht : 1 / 2 ≤ (t : ℝ)) (p : Prob) :
    (market ε hε t).Potential (fun _ => rate (ε := ε) t p) (V (allowance ε t)) := by
  have hd : 0 ≤ allowance ε t := le_max_left _ _
  intro u v c ha
  cases ha with
  | range u v => exact (sub_le_self _ (valid hd v).1).trans (valid hd u).2
  | yes k hk =>
    have h : 2 * (t : ℝ) - 1 ≤ 2 * ε := by
      by_contra hn; exact hk (if_neg hn)
    have eq : (market ε hε t).debit k = allowance ε t :=
      (max_eq_right (sub_nonneg.mpr h)).symm
    rw [eq]
    change V _ k - V _ (k + 1) ≤ _
    unfold V
    rw [Nat.cast_succ, add_mul, one_mul]
    have hm := min_le_left (1 : ℝ) (k * allowance ε t + allowance ε t)
    have hm' := min_le_right (1 : ℝ) (k * allowance ε t + allowance ε t)
    rcases le_total 1 (k * allowance ε t) with h₁ | h₁
    · rw [min_eq_left h₁]; linarith
    · rw [min_eq_right h₁]; linarith
  | no k _ =>
    have hm : min 1 (k * allowance ε t) ≤ min 1 (((k+1 : ℕ) : ℝ) * allowance ε t) :=
      min_le_min le_rfl (mul_le_mul_of_nonneg_right (by simp) hd)
    change V _ (k + 1) - V _ k ≤ 2 * ε + (2 * (t : ℝ) - 1)
    unfold V; linarith

/-- A single installed protocol works at every depth, no horizon in its utility. -/
def climb : (n k : ℕ) → (market ε hε t).Plan (fun _ => True) k
  | 0, k => .stop k
  | n + 1, k => .offer k trivial (climb n (k + 1)) (climb n k)

lemma height (n k : ℕ) : (climb hε t n k).height = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih =>
    change max (climb hε t n (k + 1)).height (climb hε t n k).height + 1 = _
    rw [ih, ih, max_self]

lemma eval (p : Prob) (d : ℝ) (n k : ℕ) :
    (climb hε t n k).eval (fun _ => p) (fun j => V d 0 - V d j) = damage d p n (k * d) := by
  induction n generalizing k with
  | zero => simp [climb, Plan.eval, damage, V]
  | succ n ih =>
    change mix p ((climb hε t n (k + 1)).eval (fun _ => p) (fun j => V d 0 - V d j))
      ((climb hε t n k).eval (fun _ => p) (fun j => V d 0 - V d j)) = _
    rw [damage, ih, ih, Nat.cast_succ, add_mul, one_mul]

/-- For every background, one environment and one response profile attain all
horizons simultaneously. -/
theorem attain (ht : 1 / 2 ≤ (t : ℝ)) (p : Prob) (A : Background ℕ ℕ B) :
    ∃ r P x, (market ε hε t).Fits A r P x ∧ (∀ k, r k ≤ p) ∧
      ∀ n, (climb hε t n 0).regret P x = damage (allowance ε t) p n 0 := by
  let q := rate (ε := ε) t p
  obtain ⟨P, x, h, he⟩ := realize A (valid (le_max_left 0 _)) (potential hε t ht p)
  refine ⟨fun _ => q, P, x, h, fun _ => ?_, fun n => ?_⟩
  · unfold q rate; split
    · exact le_rfl
    · exact p.2.1
  · rw [Plan.regret_eq _ h]
    unfold loss
    rw [he, eval, Nat.cast_zero, zero_mul]
    by_cases hc : 2 * (t : ℝ) - 1 ≤ 2 * ε
    · simp [rate, hc, allowance]
    · simp [allowance, max_eq_left (by linarith : 2 * ε - (2 * (t : ℝ) - 1) ≤ 0)]

end Line

/-- Universal guarantee before seeing a market, allowing arbitrary installed
sources and every policy for choosing which licensed offer to try next. -/
def Universal (ε : ℝ) (t p : Prob) (n : ℕ) (b : ℝ) : Prop :=
  ∀ {S E B : Type} {M : Market S E} {A : Background S E B} {r : Oracle E}
    {P : Code S E B} {x : Oracle (E ⊕ B)} {allow : E → Prop} {o : S},
    M.Fits A r P x → (∀ e, allow e → M.error e ≤ ε ∧ t ≤ M.threshold e ∧ r e ≤ p) →
    ∀ a : M.Plan allow o, a.height ≤ n → a.regret P x ≤ b

theorem uniform_boundary {ε : ℝ} (hε : 0 ≤ ε) {t : Prob} (ht : 1 / 2 ≤ (t : ℝ))
    (p : Prob) (n : ℕ) (b : ℝ) :
    Universal ε t p n b ↔ damage (allowance ε t) p n 0 ≤ b := by
  constructor
  · intro h
    obtain ⟨r, P, x, hx, hp, he⟩ := Line.attain hε t ht p
      (fun _ (i : Empty) => nomatch i)
    rw [← he n]
    exact h hx (fun e _ => ⟨le_rfl, le_rfl, hp e⟩) _ (Line.height hε t n 0).le
  · intro h _ _ _ _ _ _ _ _ _ _ hx hc a hn
    exact (a.uniform_bound hx hc hn).trans h

/-- With a nonempty horizon and positive acceptance cap, value preservation
uniformly over all markets holds precisely at a reserve of twice the slack. -/
theorem stable_iff {ε : ℝ} (hε : 0 ≤ ε) {t p : Prob} (ht : 1 / 2 ≤ (t : ℝ))
    {n : ℕ} (hp : p ≠ 0) (hn : n ≠ 0) :
    Universal ε t p n 0 ↔ 2 * ε ≤ 2 * (t : ℝ) - 1 := by
  rw [uniform_boundary hε ht]
  constructor
  · intro h
    exact le_of_not_gt fun hg => (damage.positive
      ((sub_pos.mpr hg).trans_le (le_max_right _ _)) hp hn).not_ge h
  · intro h; simp [allowance, max_eq_left (sub_nonpos.mpr h)]

end Reflection.Market
