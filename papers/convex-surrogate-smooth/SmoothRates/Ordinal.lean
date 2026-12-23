import SmoothRates.Flags

/-!
# Every ordinal quantile costs the entire simplex under uniqueness

Labels run from 0 through n. Threshold k separates `≤ k` from `> k`.
The law with mass τ on label k and the rest at n has quantile interval
[k,n]. Perturbing toward that law is the step in a length-n support flag.
-/
noncomputable section
open Set Filter Topology Module ConvexReports
namespace SmoothRates.Ordinal
abbrev Label (n : ℕ) := Fin (n+1)
abbrev Sample (n : ℕ) := Law (Label n)
variable {n : ℕ} {τ : ℝ}

def cdf (p : Sample n) (k : ℕ) := ∑ y : Label n, if y.val ≤ k then mass p y else 0

def target (τ : ℝ) (p : Sample n) : Set (Label n) := {a | ∀ k : ℕ,
  (a.val ≤ k → τ ≤ cdf p k) ∧ (k < a.val → cdf p k ≤ τ)}

theorem mono (p : Sample n) {i j : ℕ} (h : i ≤ j) : cdf p i ≤ cdf p j := by
  apply Finset.sum_le_sum
  intro y _
  split
  · next hy => rw [if_pos (hy.trans h)]
  · split
    · exact p.property.1 y
    · exact le_rfl

theorem full (p : Sample n) {k : ℕ} (h : n ≤ k) : cdf p k = 1 := by
  have he (y : Label n) : y.val ≤ k := by omega
  simpa [cdf,he,mass] using p.property.2

theorem jump (p : Sample n) (y : Label n) (hy : 0 < y.val) :
    cdf p y.val = cdf p (y.val-1) + mass p y := by
  have e (z : Label n) : (if z.val ≤ y.val then mass p z else 0) =
      (if z.val ≤ y.val-1 then mass p z else 0) + if z = y then mass p z else 0 := by
    by_cases hz : z = y
    · subst z; rw [if_pos le_rfl,if_neg (by omega),if_pos rfl,zero_add]
    · rw [if_neg hz,add_zero]
      have hn : z.val ≠ y.val := fun he => hz (Fin.ext he)
      by_cases h : z.val ≤ y.val
      · rw [if_pos h,if_pos (by omega)]
      · rw [if_neg h,if_neg (by omega)]
  simp only [cdf,e,Finset.sum_add_distrib,Fintype.sum_ite_eq']

theorem at_zero (p : Sample n) : cdf p 0 = mass p 0 := by
  rw [cdf,Fintype.sum_eq_single (0 : Label n)]
  · simp
  · intro y hy; rw [if_neg (fun h => hy (Fin.ext (Nat.eq_zero_of_le_zero h)))]

theorem mix_cdf {p q r : Sample n} {s t : ℝ} (he : mass r = s • mass p + t • mass q) (k : ℕ) :
    cdf r k = s*cdf p k + t*cdf q k := by
  simp only [cdf,he,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun y _ => by split <;> simp

def atom (a : Label n) : Sample n := stdSimplex.vertex a

theorem atom_cdf (a : Label n) (k : ℕ) : cdf (atom a) k = if a.val ≤ k then 1 else 0 := by
  rw [cdf,Fintype.sum_eq_single a]
  · simp [mass,atom,stdSimplex.vertex]
  · intro y hy; simp [mass,atom,stdSimplex.vertex,Pi.single_eq_of_ne hy]

variable (ht : 0 < τ) (hu : τ < 1)
include ht hu

/-- All points of a tied interval can be made uniquely correct near the law. -/
theorem refine_tie {p : Sample n} {a : Label n} (ha : a ∈ target τ p)
    {P : Sample n → Prop} (hp : ∀ᶠ r in 𝓝 p, P r) :
    ∃ r, P r ∧ ∀ b ∈ target τ r, b = a := by
  obtain ⟨r,hr,t,h0,h1,he⟩ := mix_near p (atom a) hp
  refine ⟨r,hr,fun b hb => ?_⟩
  rcases lt_trichotomy a.val b.val with h|h|h
  · have hw := (hb a.val).2 h
    rw [mix_cdf he,atom_cdf,if_pos le_rfl] at hw
    nlinarith [mul_le_mul_of_nonneg_left ((ha a.val).1 le_rfl) (sub_nonneg.mpr h1.le)]
  · exact Fin.ext h.symm
  · have hw := (hb b.val).1 le_rfl
    rw [mix_cdf he,atom_cdf,if_neg h.not_ge] at hw
    nlinarith [mul_le_mul_of_nonneg_left ((ha b.val).2 h) (sub_nonneg.mpr h1.le)]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Loss (Label n) E} {ψ : E → Label n}

theorem same (S : Single L) (hc : Calibrated mass (target τ) L ψ) {p q : Sample n}
    {u : E} (hp : Best L (mass p) u) (hq : Best L (mass q) u) : target τ p = target τ q := by
  have sub {r s : Sample n} (hr : Best L (mass r) u) (hs : Best L (mass s) u) : target τ r ⊆ target τ s := by
    intro a ha
    obtain ⟨z,⟨v,hv,hz⟩,hu⟩ := refine_tie ht hu ha (S.near hr (S.stable hc hs))
    exact hu _ (Single.correct hc hv) ▸ hz
  exact Subset.antisymm (sub hp hq) (sub hq hp)

omit ht hu in
def stratum (τ : ℝ) (n k : ℕ) : Set (Sample n) := {p | ∀ i : ℕ,
  (i < k → cdf p i < τ) ∧ (k ≤ i → i < n → cdf p i = τ)}

def bridge (a : Label n) : Sample n :=
  ⟨_,(convex_stdSimplex ℝ (Label n)) (atom a).property (atom (Fin.last n)).property
    ht.le (sub_nonneg.mpr hu.le) (add_sub_cancel _ _ )⟩

theorem bridge_mem (a : Label n) : bridge ht hu a ∈ stratum τ n a.val := by
  have he : mass (bridge ht hu a) = τ • mass (atom a) + (1-τ) • mass (atom (Fin.last n)) := rfl
  intro i
  rw [mix_cdf he,atom_cdf,atom_cdf,Fin.val_last]
  constructor
  · intro h; rw [if_neg h.not_ge,if_neg (by omega)]; linarith
  · intro h hi; rw [if_pos h,if_neg hi.not_ge]; ring

theorem grows {k : ℕ} (hk : k < n) : stratum τ n k ⊆ closure (stratum τ n (k+1)) := by
  intro p hp
  rw [mem_closure_iff_nhds]
  intro U hU
  let a : Label n := ⟨k+1,by omega⟩
  have hb := bridge_mem ht hu a
  obtain ⟨r,hr,t,h0,h1,he⟩ := mix_near p (bridge ht hu a) (P := (· ∈ U)) hU
  refine ⟨r,hr,fun i => ?_⟩
  rw [mix_cdf he]
  constructor
  · intro hi
    have hl : cdf p i ≤ τ := by
      rcases lt_or_ge i k with h|h
      · exact ((hp i).1 h).le
      · exact ((hp i).2 h (by omega)).le
    linarith [mul_lt_mul_of_pos_left ((hb i).1 hi) h0,
      mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr h1.le)]
  · intro h h'
    rw [(hp i).2 (by omega) h',(hb i).2 h h']; ring

theorem forces {k : ℕ} (hk : k ≤ n) {p q : Sample n} (hp : p ∈ stratum τ n k)
    (he : target τ q = target τ p) : 0 < mass q ⟨k,by omega⟩ := by
  let a : Label n := ⟨k,by omega⟩
  have ha : a ∈ target τ q := by
    rw [he]
    refine fun i => ⟨fun hi => ?_,fun hi => ((hp i).1 hi).le⟩
    rcases lt_or_ge i n with h|h
    · exact ((hp i).2 hi h).ge
    · rw [full _ h]; exact hu.le
  have high := (ha k).1 le_rfl
  by_cases h0 : k = 0
  · subst k; rw [at_zero] at high; exact ht.trans_le high
  have low : cdf q (k-1) < τ := by
    by_contra! hl
    let b : Label n := ⟨k-1,by omega⟩
    have hb : b ∈ target τ q := fun i => ⟨fun hi => hl.trans (mono q hi),
      fun hi => (ha i).2 (by change i < k-1 at hi; change i < k; omega)⟩
    rw [he] at hb
    exact ((hp (k-1)).1 (by omega)).not_ge ((hb _).1 le_rfl)
  have hj := jump q a (by change 0 < k; omega)
  change cdf q k = cdf q (k-1) + mass q a at hj
  change 0 < mass q a
  linarith

theorem lower (S : Single L) (ha : ∃ u, Best L (mass (bridge ht hu (0 : Label n))) u)
    (hc : Calibrated mass (target τ) L ψ) : n ≤ finrank ℝ E := by
  have he := S.flag (n := n) (stratum τ n) (fun k => {y : Label n | y.val = k})
    ⟨_,bridge_mem ht hu (0 : Label n),ha⟩ (fun _ h => grows ht hu h)
    (fun k hk p hp u hx q hq y hy => by
      change y.val = k at hy
      subst k
      exact forces ht hu hk hp (same ht hu S hc hq hx))
    (fun y => ⟨y.val,by omega,rfl⟩)
  simpa [Label] using he

theorem strict_lower (h : ∀ y, StrictConvexOn ℝ univ (L y))
    (ha : ∃ u, Best L (mass (bridge ht hu (0 : Label n))) u) (hc : Calibrated mass (target τ) L ψ) :
    n ≤ finrank ℝ E := by
  exact lower ht hu (Single.of_strict h) ha hc

end SmoothRates.Ordinal
