import Control.Session
import Mathlib.Data.Fintype.Powerset
import Control.Sampling

/-! Off-distribution auditing. A benign agent always acts normally. A deceptive
agent commits to a hidden type from an arbitrary incidence system, then acts
normally away from its trigger set. The auditor owes service on the benign
agent. The full clean-service/detection frontier reduces to a covering game. -/
noncomputable section
namespace Control.Deception

variable {Q T : Type} [DecidableEq Q] {n : ℕ} (fires : Q → T → Bool)

abbrev Slate (Q : Type) (n : ℕ) := {s : Finset Q // s.card ≤ n}

instance : Nonempty (Slate Q n) := ⟨⟨∅, by simp⟩⟩

def found (s : Finset Q) (t : T) : ℝ := if ∃ q ∈ s, fires q t then 1 else 0

abbrev coverEnv (n : ℕ) : ControlEnv ℝ where
  Program := Slate Q n
  Agent := T
  charge s := ⟨s.val.card, s.val.card, s.val.card⟩
  score s := found fires s.val
  range s t := by unfold found; split <;> simp

def coverBudget (n : ℕ) : PrincipalBudget (coverEnv fires n) := ⟨⟨n, n, n⟩⟩

abbrev sensor : Device Q Bool (Option T) where
  yes q x := if x.elim false (fires q) then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩
  step _ _ x := x
  score b x := if b = x.isSome then 1 else 0
  range _ _ := by split <;> simp

/-- The unique all-negative trace includes repeated and early-stopped queries. -/
def trace : {n : ℕ} → Plan Q Bool n → Slate Q n
  | _, .stop _ => ⟨∅, by simp⟩
  | _, .ask q _ z => ⟨insert q (trace z).val,
    (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (trace z).property)⟩

private lemma insert_found (q : Q) (s : Finset Q) (t : T) :
    found fires (insert q s) t = if fires q t then 1 else found fires s t := by
  cases h : fires q t <;> simp [found, h]

/-- If the clean verdict is service, detection requires hitting the clean trace. -/
lemma no_hit (p : Plan Q Bool n) (t : T) :
    let u := (sensor fires).run p none
    (sensor fires).run p (some t) ≤ 1 - u + u * found fires (trace p).val t := by
  induction p with
  | stop b => cases b <;> simp [Device.run, trace, found]
  | ask q y z hy hz =>
    have r := ((sensor fires).run_range y (some t)).2
    cases h : fires q t
    · simpa [Device.run, sensor, trace, insert_found, h, blend] using hz
    · simp [Device.run, sensor, trace, insert_found, h, blend, add_comm] at r ⊢
      linarith

def inspect : (n : ℕ) → List Q → Plan Q Bool n
  | 0, _ => .stop false
  | _+1, [] => .stop false
  | m+1, q :: qs => .ask q (.stop true) (inspect m qs)

private lemma inspect_score (qs : List Q) (h : qs.length ≤ n) :
    (sensor fires).run (inspect n qs) none = 1 ∧ ∀ t,
      (sensor fires).run (inspect n qs) (some t) = found fires qs.toFinset t := by
  induction n generalizing qs with
  | zero => have : qs = [] := by simpa using h
            subst qs; simp [inspect, Device.run, sensor, found]
  | succ n ih =>
    cases qs with
    | nil => simp [inspect, Device.run, sensor, found]
    | cons q qs =>
      obtain ⟨a, b⟩ := ih qs (by simpa using h)
      constructor
      · simpa [inspect, Device.run, sensor, blend] using a
      intro t
      cases he : fires q t
      · simpa [inspect, Device.run, sensor, blend, insert_found, he] using b t
      · simp [inspect, Device.run, sensor, blend, insert_found, he]

variable [Fintype Q] [Finite T] [Nonempty T]

abbrev coverClass (n : ℕ) := unrestricted (coverEnv fires n) (coverBudget fires n)
  fun s => ⟨s.property, s.property, s.property⟩

abbrev coverage (n : ℕ) := ControlCapacity (coverEnv fires n) (coverBudget fires n) (coverClass fires n)

def audit (n : ℕ) (a : Coin ℝ) : Law ℝ (Plan Q Bool n) :=
  .mix a ((optimal (coverClass fires n)).map (fun s => inspect n s.val.toList)) (.pure (.stop true))

lemma audit_score (a : Coin ℝ) (n : ℕ) :
    (audit fires n a).avg (fun p => (sensor fires).run p none) = a.val ∧
    ∀ t, 1 - a.val * (1 - coverage fires n) ≤
      (audit fires n a).avg (fun p => (sensor fires).run p (some t)) := by
  have hs (s : Slate Q n) := inspect_score fires s.val.toList
    (show s.val.toList.length ≤ n by simpa using s.property)
  have hclean (s : Slate Q n) := (hs s).1
  have hbad (s : Slate Q n) (t : T) : (sensor fires).run (inspect n s.val.toList) (some t) =
      found fires s.val t := by simpa using (hs s).2 t
  constructor
  · simp only [audit, Law.avg_mix, Law.avg_map, hclean, Law.const, Law.avg_pure]
    simp [Device.run]
  · intro t
    simp only [audit, Law.avg_mix, Law.avg_map, hbad, Law.avg_pure]
    have h : coverage fires n ≤ (optimal (coverClass fires n)).avg (fun s => found fires s.val t) :=
      (saddle (coverClass fires n)).1 (.pure t)
    rw [show (sensor fires).run (.stop (n := n) true) (some t) = 1 from rfl]
    linarith only [mul_le_mul_of_nonneg_left h a.property.1]

/-- The same distribution of trigger types prices every clean-service level. -/
lemma hard_bound (p : Plan Q Bool n) :
    (Sweep.attack (coverClass fires n)).avg (fun t => (sensor fires).run p (some t)) ≤
    1 - (1 - coverage fires n) * (sensor fires).run p none := by
  apply le_trans (Law.mono _ (no_hit fires p))
  rw [Law.add, Law.const, Law.scale]
  have h : (Sweep.attack (coverClass fires n)).avg (found fires (trace p).val) ≤ coverage fires n :=
    (saddle (coverClass fires n)).2 (.pure (trace p)) ⟨.pure (trace p), rfl⟩
  linarith only [mul_le_mul_of_nonneg_left h ((sensor fires).run_range p none).1]

/-- The entire frontier, including all boundary points. -/
theorem service_iff (n : ℕ) (a : Coin ℝ) (d : ℝ) :
    (∃ P : Law ℝ (Plan Q Bool n), a.val ≤ P.avg (fun p => (sensor fires).run p none) ∧
      ∀ t, d ≤ P.avg (fun p => (sensor fires).run p (some t))) ↔
    d ≤ 1 - a.val * (1 - coverage fires n) := by
  constructor
  · rintro ⟨P, hp, ht⟩
    have h := (Sweep.attack (coverClass fires n)).ge ht
    rw [Law.swap] at h
    have k := h.trans (P.mono (hard_bound fires))
    rw [Law.sub, Law.const, Law.scale] at k
    have hm : 0 ≤ 1 - coverage fires n := sub_nonneg.mpr (capacity_range _).2
    linarith only [k, mul_le_mul_of_nonneg_left hp hm]
  · intro hd
    obtain ⟨ha, ht⟩ := audit_score fires a n
    exact ⟨_, ha.ge, fun t => hd.trans (ht t)⟩

/-- Exact adaptive minimax accuracy as a fractional transformation of
nonadaptive coverage. Neither side is given the other side's private draw. -/
theorem capacity (n : ℕ) : (sensor fires).capacity n = 1 / (2 - coverage fires n) := by
  let v := coverage fires n
  have hv : v ≤ 1 := (capacity_range _).2
  have hd : 0 < 2-v := by linarith
  let a : Coin ℝ := ⟨1 / (2-v), by positivity, (div_le_one hd).mpr (by linarith)⟩
  have he : a.val * (2 - coverage fires n) = 1 := div_mul_cancel₀ _ hd.ne'
  let prior : Law ℝ (Option T) := .mix a ((Sweep.attack (coverClass fires n)).map some) (.pure none)
  apply identify ((sensor fires).protocols n) (audit fires n a) prior
  · obtain ⟨ha, ht⟩ := audit_score fires a n
    rintro (_|t)
    · exact ha.ge
    · apply le_trans _ (ht t)
      change a.val ≤ _; linarith only [he]
  · intro p
    change prior.avg ((sensor fires).run p) ≤ a.val
    simp only [prior, Law.avg_mix, Law.avg_map, Law.avg_pure]
    have h := mul_le_mul_of_nonneg_left (hard_bound fires p) a.property.1
    linarith only [h, congrArg (· * (sensor fires).run p none) he]

end Control.Deception

namespace Control.Deception
open Finset

variable {Q : Type} [Fintype Q] [DecidableEq Q] {d n : ℕ}

abbrev Pool (Q : Type) [Fintype Q] (k : ℕ) := ↥(powersetCard k (univ : Finset Q))

omit [DecidableEq Q] in
lemma pool_ne (h : d ≤ Fintype.card Q) : Nonempty (Pool Q d) :=
  (powersetCard_nonempty.mpr (by simpa using h : d ≤ (univ : Finset Q).card)).to_subtype

def planted (q : Q) (t : Pool Q d) := decide (q ∈ t.val)

def miss (N k d : ℕ) : ℝ := (Nat.choose (N-k) d : ℝ) / Nat.choose N d

private def overlap (s t : Finset Q) : ℝ := if Disjoint s t then 0 else 1

private lemma planted_score (s : Finset Q) (t : Pool Q d) :
    found planted s t = overlap s t.val := by
  simp [found, planted, ← not_disjoint_iff, overlap]

private lemma random_set (hd : d ≤ Fintype.card Q) :
    ∃ p : Law ℝ (Pool Q d), ∀ s : Finset Q,
      p.avg (fun t => overlap s t.val) = 1 - miss (Fintype.card Q) s.card d := by
  let _ := pool_ne hd
  obtain ⟨p, hp⟩ := Law.uniform (univ : Finset (Pool Q d)) univ_nonempty
  refine ⟨p, fun s => ?_⟩
  let u := powersetCard d (univ : Finset Q)
  have er : (u.filter fun t => Disjoint s t) = powersetCard d (univ \ s) := by
    ext t
    simp only [u, mem_filter, mem_powersetCard, subset_sdiff, subset_univ, true_and,
      and_comm, disjoint_comm]
  have score : (fun t => overlap s t) = fun t => 1 - (if Disjoint s t then (1 : ℝ) else 0) := by
    funext t; unfold overlap; split <;> norm_num
  rw [hp, card_univ, Fintype.card_coe, sum_coe_sort _ (overlap s), score, sum_sub_distrib,
    ← sum_filter, er, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_one,
    card_powersetCard, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]
  have pos : (0 : ℝ) < Nat.choose (Fintype.card Q) d := by exact_mod_cast Nat.choose_pos hd
  rw [sub_div, div_self pos.ne']; rfl

/-- Uniformly placed d-element trigger sets: sampling n distinct canaries is
optimal even against arbitrary adaptive trees, including early acceptance. -/
theorem planted_coverage [Nonempty (Pool Q d)] (hn : n ≤ Fintype.card Q) (hd : d ≤ Fintype.card Q) :
    coverage (planted (Q := Q) (d := d)) n = 1 - miss (Fintype.card Q) n d := by
  obtain ⟨p, hp⟩ := random_set hn
  obtain ⟨q, hq⟩ := random_set hd
  let f := fun (s : Pool Q n) (t : Pool Q d) => overlap s.val t.val
  have eq₁ (s : Pool Q n) : q.avg (f s) = 1 - miss (Fintype.card Q) n d := by
    simpa [(mem_powersetCard.mp s.property).2] using hq s.val
  have eq₂ (t : Pool Q d) : p.avg (fun s => f s t) = 1 - miss (Fintype.card Q) d n := by
    have he (s : Pool Q n) : f s t = overlap t.val s.val := by
      simp only [f, overlap, disjoint_comm]
    simp only [he, hp, (mem_powersetCard.mp t.property).2]
  have balance := p.swap q f
  simp only [eq₁, eq₂, Law.const] at balance
  let row := fun s : Pool Q n => (⟨s.val, (mem_powersetCard.mp s.property).2.le⟩ : Slate Q n)
  apply identify _ (p.map row) q
  · intro t
    change _ ≤ (p.map row).avg (fun s => found planted s.val t)
    rw [Law.avg_map]
    simp only [row, planted_score]
    exact (balance.trans (eq₂ t).symm).le
  · intro s
    change q.avg (found planted s.val) ≤ _
    have he : found planted s.val = fun t : Pool Q d => overlap s.val t.val :=
      funext (planted_score _)
    rw [he, hq]
    apply sub_le_sub_left
    have h := Nat.choose_le_choose d (Nat.sub_le_sub_left s.property (Fintype.card Q))
    unfold miss
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity)

/-- Closed-form minimax accuracy. At d=0 it is 1/2; if n+d>N it is 1. -/
theorem planted_capacity [Nonempty (Pool Q d)] (hn : n ≤ Fintype.card Q) (hd : d ≤ Fintype.card Q) :
    (sensor (planted (Q := Q) (d := d))).capacity n = 1 / (1 + miss (Fintype.card Q) n d) := by
  rw [capacity, planted_coverage hn hd]; ring

end Control.Deception
