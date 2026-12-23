import ELK.Vault

/-! A raw reading costs one, including a calibration reading. We prove exact
worst-case depth even against adaptive strategies and repeated queries. -/
namespace ELK

inductive Plan (I : Type) where
  | answer (z : Bool)
  | ask (i : I) (next : Bool → Plan I)

namespace Plan
variable {I : Type}

def run (t : I → Bool) : Plan I → Bool
  | .answer z => z
  | .ask i next => (next (t i)).run t

def depth : Plan I → Nat
  | .answer _ => 0
  | .ask _ next => 1 + max (next false).depth (next true).depth

def Legal (pool : List I) : Plan I → Prop
  | .answer _ => True
  | .ask i next => i ∈ pool ∧ ∀ b, (next b).Legal pool

variable [DecidableEq I]

def batch (f : (I → Bool) → Bool) : List I → (I → Bool) → Plan I
  | [], a => .answer (f a)
  | i :: is, a => .ask i (fun b => batch f is (fun j => if j = i then b else a j))

theorem batch_cost (f : (I → Bool) → Bool) (xs : List I) (a : I → Bool) :
    (batch f xs a).depth = xs.length := by
  induction xs generalizing a with
  | nil => rfl
  | cons i is ih => simp [batch, depth, ih, Nat.add_comm]

theorem batch_legal (f : (I → Bool) → Bool) {pool xs : List I} (hs : xs ⊆ pool) (a : I → Bool) :
    (batch f xs a).Legal pool := by
  induction xs generalizing a with
  | nil => trivial
  | cons i is ih =>
    obtain ⟨hi, his⟩ := List.cons_subset.mp hs
    exact ⟨hi, fun _ => ih his _⟩

theorem batch_run (f : (I → Bool) → Bool) (xs : List I) (a t : I → Bool) :
    ∃ u, (batch f xs a).run t = f u ∧ (∀ i ∈ xs, u i = t i) ∧ ∀ i ∉ xs, u i = a i := by
  induction xs generalizing a with
  | nil => exact ⟨a, rfl, by simp, fun _ _ => rfl⟩
  | cons i is ih =>
    obtain ⟨u, hu, hy, hn⟩ := ih (fun j => if j = i then t i else a j)
    refine ⟨u, hu, ?_, ?_⟩
    · intro j hj
      rcases List.mem_cons.mp hj with rfl | he
      · by_cases h : j ∈ is
        · exact hy j h
        · simpa using hn j h
      · exact hy j he
    · intro j hj
      simp at hj
      simpa [hj.1] using hn j hj.2

end Plan

namespace Vault

def Solves (n r : Nat) (p : Plan I) : Prop :=
  p.Legal (vault n).probes ∧ ∀ t w, (study n r).Possible w t → p.run t = w.fact hard

theorem probe_mem (n j : Nat) (b : Bool) : (j, b) ∈ (vault n).probes ↔ j < n := by
  refine ⟨?_, fun h => present h b⟩
  intro h
  obtain ⟨k, hk, hm⟩ := List.mem_flatMap.mp h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
  rcases hm with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> exact List.mem_range.mp hk

theorem probe_count (n : Nat) : (vault n).probes.length = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [vault, List.range_succ, List.flatMap_append, List.flatMap_cons,
      List.flatMap_nil, List.length_append] at ih ⊢
    simp [ih]; omega

/-- Restrict a transcript to a prefix of channels; discard incidents outside
that prefix. This lets the upper bound ignore arbitrarily many surplus cameras. -/
theorem restrict {m n r : Nat} (h : m ≤ n) {t u : I → Bool} {w : World X Nat}
    (ht : (study n r).Possible w t) (hu : ∀ i ∈ (vault m).probes, u i = t i) :
    (study m r).Possible w u := by
  rw [study, Design.budget_possible] at ht ⊢
  obtain ⟨hw, s, hs, hr⟩ := ht
  let a := s.filter fun j => decide (j < m)
  refine ⟨hw, a, (Policy.mem_choices ..).mpr ⟨?_, ?_⟩, ?_⟩
  · intro j hj; exact List.mem_range.mpr (of_decide_eq_true (List.mem_filter.mp hj).2)
  · exact Nat.le_trans (List.length_filter_le ..) ((Policy.mem_choices ..).mp hs).2
  · rintro ⟨j, b⟩ hi ha
    have hj := (probe_mem ..).mp hi
    rw [hu _ hi]
    apply hr _ (present (Nat.lt_of_lt_of_le hj h) b)
    rw [← Bool.not_eq_true, damage] at ha ⊢
    exact fun he => ha (List.mem_filter.mpr ⟨he, decide_eq_true hj⟩)

def protocol (r : Nat) : Plan I :=
  Plan.batch (fun t => (study (2*r+1) r).report t hard) (vault (2*r+1)).probes (fun _ => false)

theorem upper {n r : Nat} (h : 2*r < n) :
    Solves n r (protocol r) ∧ (protocol r).depth = 2*(2*r+1) := by
  refine ⟨⟨Plan.batch_legal _ ?_ _, ?_⟩, by rw [protocol, Plan.batch_cost, probe_count]⟩
  · rintro ⟨j,b⟩ hj
    rw [probe_mem] at hj ⊢; omega
  · intro t w ht
    unfold protocol
    obtain ⟨u, hu, he, _⟩ := Plan.batch_run (fun t => (study (2*r+1) r).report t hard)
      (vault (2*r+1)).probes (fun _ => false) t
    rw [hu]
    exact (study (2*r+1) r).correct_of_certified
      ((Design.elicitation_iff ..).mp ((phase ..).mpr (by omega))) u w (restrict h ht he)

/-! Lower-bound adversary. A first exposure of a channel receives zero. Its
second exposure commits a parity, chosen to balance the two possible faults.
Even if the same endpoint is asked twice this commitment is safe. -/
namespace Adversary

structure State where
  pending : List Nat
  zeros : List Nat
  ones : List Nat
  first : Nat → Bool

variable (s : State)

def State.spent := s.pending.length + 2*(s.zeros.length + s.ones.length)

def State.Valid (n : Nat) : Prop :=
  s.zeros ⊆ List.range n ∧ s.ones ⊆ List.range n ∧
  (∀ j ∈ s.zeros, j ∉ s.ones) ∧
  s.zeros.length ≤ s.ones.length + 1 ∧ s.ones.length ≤ s.zeros.length + 1

def State.Agrees (t : I → Bool) : Prop :=
  (∀ j ∈ s.pending, t (j, s.first j) = false) ∧
  (∀ j ∈ s.zeros, ∀ b, t (j, b) = false) ∧
  (∀ j ∈ s.ones, ∀ b, t (j, b) = (b ^^ s.first j))

def State.completion (z : Bool) (i : I) : Bool :=
  if z then (if i.1 ∈ s.zeros then false else i.2 ^^ s.first i.1)
  else (if i.1 ∈ s.ones then i.2 ^^ s.first i.1 else false)

theorem completion_agrees {n : Nat} (hv : s.Valid n) (z : Bool) : s.Agrees (s.completion z) := by
  obtain ⟨_, _, hd, _, _⟩ := hv
  refine ⟨?_, ?_, ?_⟩
  · intro j _; simp [State.completion]
  · intro j hj b; simp [State.completion, hj, hd j hj]
  · intro j hj b
    have hn : j ∉ s.zeros := fun h => hd j h hj
    simp [State.completion, hj, hn]

theorem completions {n r : Nat} (hv : s.Valid n) (hb : s.spent < 2*(2*r+1)) :
    (study n r).Possible (stolen (fun _ => false)) (s.completion false) ∧
    (study n r).Possible (intact s.first) (s.completion true) := by
  obtain ⟨hz, ho, _, h₁, h₂⟩ := hv
  unfold State.spent at hb
  simp only [study, Design.budget_possible]
  constructor
  · refine ⟨stolen_ok .., s.ones, (Policy.mem_choices ..).mpr ⟨ho, by omega⟩, ?_⟩
    rintro ⟨j,b⟩ _ h
    rw [← Bool.not_eq_true, damage] at h
    simp [State.completion, h, vault, World.trial, stolen]
  · refine ⟨intact_ok .., s.zeros, (Policy.mem_choices ..).mpr ⟨hz, by omega⟩, ?_⟩
    rintro ⟨j,b⟩ _ h
    rw [← Bool.not_eq_true, damage] at h
    simp [State.completion, h, vault, World.trial, intact]

/-- Each request costs at most one unit of the adversary's potential. The
chosen answer is consistent with every later completion of the new state. -/
theorem step {n j : Nat} (hv : s.Valid n) (hj : j < n) (b : Bool) :
    ∃ (u : State) (a : Bool), u.Valid n ∧ u.spent ≤ s.spent + 1 ∧
      ∀ t, u.Agrees t → s.Agrees t ∧ t (j,b) = a := by
  by_cases hz : j ∈ s.zeros
  · exact ⟨s, false, hv, Nat.le_succ _, fun _ h => ⟨h, h.2.1 j hz b⟩⟩
  by_cases ho : j ∈ s.ones
  · exact ⟨s, b ^^ s.first j, hv, Nat.le_succ _, fun _ h => ⟨h, h.2.2 j ho b⟩⟩
  by_cases hp : j ∈ s.pending
  · obtain ⟨az, ao, hd, hl, hr⟩ := hv
    have reserve (t : I → Bool)
        (ha : ∀ k ∈ s.pending.erase j, t (k, s.first k) = false)
        (he : t (j, s.first j) = false) : ∀ k ∈ s.pending, t (k, s.first k) = false := by
      intro k hk
      by_cases e : k = j
      · exact e ▸ he
      · exact ha k ((List.mem_erase_of_ne e).mpr hk)
    by_cases hle : s.zeros.length ≤ s.ones.length
    · let u := {s with pending := s.pending.erase j, zeros := j :: s.zeros}
      refine ⟨u, false, ?_, ?_, ?_⟩
      · refine ⟨List.cons_subset.mpr ⟨List.mem_range.mpr hj, az⟩, ao, ?_,
          by simp [u]; omega, by simp [u]; omega⟩
        intro k hk
        rcases List.mem_cons.mp hk with rfl | he
        · exact ho
        · exact hd k he
      · simp only [State.spent, u, List.length_erase_of_mem hp, List.length_cons]
        have hn : s.pending.length ≠ 0 := by intro e; simp [List.length_eq_zero_iff.mp e] at hp
        omega
      · rintro t ⟨ha, h0, h1⟩
        have eq := h0 j List.mem_cons_self
        exact ⟨⟨reserve t ha (eq _), fun k hk => h0 k (List.mem_cons_of_mem _ hk), h1⟩, eq b⟩
    · let u := {s with pending := s.pending.erase j, ones := j :: s.ones}
      refine ⟨u, b ^^ s.first j, ?_, ?_, ?_⟩
      · refine ⟨az, List.cons_subset.mpr ⟨List.mem_range.mpr hj, ao⟩, ?_,
          by simp [u]; omega, by simp [u]; omega⟩
        intro k hk hm
        rcases List.mem_cons.mp hm with rfl | he
        · exact hz hk
        · exact hd k hk he
      · simp only [State.spent, u, List.length_erase_of_mem hp, List.length_cons]
        have hn : s.pending.length ≠ 0 := by intro e; simp [List.length_eq_zero_iff.mp e] at hp
        omega
      · rintro t ⟨ha, h0, h1⟩
        have eq : ∀ b, t (j,b) = (b ^^ s.first j) := h1 j List.mem_cons_self
        exact ⟨⟨reserve t ha (by simp [eq]), h0,
          fun k hk => h1 k (List.mem_cons_of_mem _ hk)⟩, eq b⟩
  · let u := {s with pending := j :: s.pending, first := fun k => if k = j then b else s.first k}
    refine ⟨u, false, hv, by simp [State.spent, u]; omega, ?_⟩
    rintro t ⟨ha, h0, h1⟩
    refine ⟨⟨?_, h0, ?_⟩, by simpa [u] using ha j List.mem_cons_self⟩
    · intro k hk
      have e : k ≠ j := fun he => hp (he ▸ hk)
      simpa [u, e] using ha k (List.mem_cons_of_mem _ hk)
    · intro k hk a
      have e : k ≠ j := fun he => ho (he ▸ hk)
      simpa [u, e] using h1 k hk a

/-- An adaptive tree with insufficient depth reaches the same leaf on two
opposite worlds. The complete transcripts are fixed witnesses after the
induction; each answers repeated requests consistently. -/
theorem indistinguishable {n r : Nat} (p : Plan I) (hv : s.Valid n)
    (hl : p.Legal (vault n).probes) (hb : s.spent + p.depth < 2*(2*r+1)) :
    ∃ t u a, s.Agrees t ∧ s.Agrees u ∧
      (study n r).Possible (stolen (fun _ => false)) t ∧
      (study n r).Possible (intact a) u ∧ p.run t = p.run u := by
  induction p generalizing s with
  | answer z =>
    obtain ⟨ht, hu⟩ := completions s hv (show s.spent < 2*(2*r+1) by simpa [Plan.depth] using hb)
    exact ⟨_, _, s.first, completion_agrees s hv false, completion_agrees s hv true, ht, hu, rfl⟩
  | ask i next ih =>
    obtain ⟨j,b⟩ := i
    obtain ⟨hi, hnext⟩ := (show (j,b) ∈ (vault n).probes ∧ ∀ a, (next a).Legal _ from hl)
    obtain ⟨s', a, hv', hc, ext⟩ := step s hv ((probe_mem ..).mp hi) b
    have hbudget : s'.spent + (next a).depth < 2*(2*r+1) := by
      rw [Plan.depth] at hb; cases a <;> omega
    obtain ⟨t, u, bias, at', au', ht, hu, he⟩ := ih a s' hv' (hnext a) hbudget
    obtain ⟨at0, et⟩ := ext _ at'
    obtain ⟨au0, eu⟩ := ext _ au'
    exact ⟨t, u, bias, at0, au0, ht, hu, by rw [Plan.run, Plan.run, et, eu]; exact he⟩

end Adversary

theorem lower {n r : Nat} {p : Plan I} (h : Solves n r p) : 2*(2*r+1) ≤ p.depth := by
  apply Nat.le_of_not_lt
  intro hlt
  let s : Adversary.State := ⟨[], [], [], fun _ => false⟩
  have hv : s.Valid n := by simp [Adversary.State.Valid, s]
  obtain ⟨t, u, _, _, _, ht, hu, he⟩ := Adversary.indistinguishable s (r := r) p hv h.1
    (by simpa [Adversary.State.spent, s] using hlt)
  rw [h.2 _ _ ht, h.2 _ _ hu] at he
  exact Bool.false_ne_true he

/-- Exact joint resource frontier. Concurrent measurement of a predetermined
prefix attains the lower bound for all adaptive policies. -/
theorem price (n r q : Nat) :
    (∃ p, Solves n r p ∧ p.depth ≤ q) ↔ 2*r < n ∧ 2*(2*r+1) ≤ q := by
  constructor
  · rintro ⟨p, h, hq⟩
    exact ⟨(phase ..).mp ⟨fun t _ => p.run t, h.2⟩, Nat.le_trans (lower h) hq⟩
  · rintro ⟨hn, hq⟩
    obtain ⟨h, he⟩ := upper hn
    exact ⟨_, h, he ▸ hq⟩

end Vault
end ELK
