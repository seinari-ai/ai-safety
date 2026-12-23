import ELK.Extraction

/-!
Worst-case loss and exact fault tolerance. An incident may disable arbitrarily
many readings, possibly overlapping the footprint of another incident.
-/
namespace ELK

variable {X K V I C J : Type}

namespace Design

variable (d : Design X K V I C)

/-- Numerator of error probability on `n+1` equiprobable seeds, of which `v`
return true. Every finite random tape induces a count of this form. -/
def errors {n : Nat} (v : Fin (n+2)) (z : Bool) : Nat := if z then n+1-v.val else v.val

def Realizable : Prop := ∃ t w, d.Possible w t

/-- Check nonemptiness without consulting the target, the unknown calibration,
or any actual raw readings. Invalid candidate views contribute no witnesses. -/
def feasible [DecidableEq V] : Bool :=
  !d.faults.isEmpty && d.sites.any fun k => (solve (d.anchors k id)).isSome

theorem feasible_iff [DecidableEq V] : d.feasible = true ↔ d.Realizable := by
  simp only [feasible, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
    solve_iff]
  constructor
  · rintro ⟨hb, k, hk, f, hf⟩
    have hc := (d.sat_anchors ..).mp hf
    let w := d.realize k f (fun _ => false)
    refine ⟨fun i => w.trial (d.setting i) (d.channel i), w, k, hk, ?_⟩
    cases h : d.faults with
    | nil => simp [h] at hb
    | cons b bs => exact ⟨b, List.mem_cons_self, d.realize_accurate _ _ _, d.realize_clean _ _ _ hc,
        ⟨f, fun _ => rfl⟩, fun _ _ _ => rfl⟩
  · rintro ⟨_, w, k, hk, b, hb, ha, hc, ⟨f, hf⟩, _⟩
    refine ⟨?_, k, hk, ?_⟩
    · cases h : d.faults with
      | nil => simp [h] at hb
      | cons => rfl
    · exact ⟨f, (d.sat_anchors ..).mpr (fun y hy => (hf y).trans (d.training ha hc hy).symm)⟩

variable [DecidableEq V] [DecidableEq C]

/-- Nonvacuous acceptance: at least one world exists and one rule is correct
on all of them. -/
theorem acceptance (x : X) : (d.feasible && d.test x) = true ↔ d.Realizable ∧ d.Elicits x := by
  rw [Bool.and_eq_true, d.feasible_iff, d.test_iff, d.elicitation_iff]

def value (x : X) (n : Nat) : Nat := if d.test x then 0 else (n+2)/2

/-- A single lottery is optimal simultaneously at every target. -/
def lottery (n : Nat) (t : I → Bool) (x : X) : Fin (n+2) :=
  if d.test x then ⟨if d.report t x then n+1 else 0, by split <;> omega⟩
  else ⟨(n+1)/2, by omega⟩

/-- Exact pointwise minimax over arbitrary finite randomized reporters. -/
theorem minimax (live : d.Realizable) (x : X) (n : Nat) :
    (∀ t w, d.Possible w t → errors (d.lottery n t x) (w.fact x) ≤ d.value x n) ∧
    (∀ p : (I → Bool) → X → Fin (n+2), ∃ t w, d.Possible w t ∧
      d.value x n ≤ errors (p t x) (w.fact x)) := by
  constructor
  · intro t w hw
    cases h : d.test x with
    | true =>
      have e := (d.sharp x).mp h t w hw
      cases hz : w.fact x <;> simp [value, lottery, h, errors, e, hz]
    | false => cases hz : w.fact x <;> simp [value, lottery, h, errors] <;> omega
  · intro p
    cases h : d.test x with
    | true =>
      obtain ⟨t, w, hw⟩ := live
      exact ⟨t, w, hw, by simp [value, h]⟩
    | false =>
      obtain ⟨t, w, u, hw, hu, hne⟩ := (d.failed_test x).mp h
      by_cases hv : d.value x n ≤ errors (p t x) (w.fact x)
      · exact ⟨t, w, hw, hv⟩
      · refine ⟨t, u, hu, ?_⟩
        rw [Bool.eq_not_of_ne (Ne.symm hne)]
        cases hz : w.fact x <;> simp [errors, value, h, hz] at hv ⊢ <;> omega

end Design

/-- Incidents, not readings, are charged. -/
structure Policy (J I : Type) where
  incidents : List J
  hits : J → I → Bool

namespace Policy
variable (g : Policy J I)

def damage (s : List J) (i : I) := s.any (fun j => g.hits j i)

theorem damage_append (s t : List J) (i : I) :
    g.damage (s ++ t) i = (g.damage s i || g.damage t i) := by simp [damage]

/-- Enumerate incident lists within budget. Repetitions are allowed and cannot
improve a minimum cover. -/
def choices : Nat → List (List J)
  | 0 => [[]]
  | r+1 => [] :: g.incidents.flatMap (fun j => (choices r).map (j :: ·))

theorem mem_choices (r : Nat) (s : List J) :
    s ∈ g.choices r ↔ s ⊆ g.incidents ∧ s.length ≤ r := by
  induction r generalizing s with
  | zero => cases s <;> simp [choices]
  | succ r ih =>
    cases s with
    | nil => simp [choices]
    | cons j s =>
      simp only [choices, List.mem_cons, List.cons_ne_nil, false_or, List.mem_flatMap,
        List.mem_map, List.cons.injEq, List.length_cons, Nat.succ_le_succ_iff]
      constructor
      · rintro ⟨k, hk, t, ht, rfl, rfl⟩
        obtain ⟨hs, hl⟩ := (ih _).mp ht
        exact ⟨List.cons_subset.mpr ⟨hk, hs⟩, hl⟩
      · rintro ⟨h, hl⟩
        obtain ⟨hj, hs⟩ := List.cons_subset.mp h
        exact ⟨j, hj, s, (ih _).mpr ⟨hs, hl⟩, rfl, rfl⟩

def Admits (ids : List I) (r : Nat) (v t : I → Bool) : Prop :=
  ∃ s ∈ g.choices r, ∀ i ∈ ids, g.damage s i = false → t i = v i

theorem splice (ids : List I) (r : Nat) (v u : I → Bool) :
    (∃ t, g.Admits ids r v t ∧ g.Admits ids r u t) ↔
    ∃ s ⊆ g.incidents, s.length ≤ 2*r ∧ ∀ i ∈ ids, g.damage s i = false → v i = u i := by
  simp only [Admits, mem_choices]
  constructor
  · rintro ⟨t, ⟨a, ⟨ha, hla⟩, ra⟩, b, ⟨hb, hlb⟩, rb⟩
    refine ⟨a ++ b, List.append_subset.mpr ⟨ha, hb⟩, by simp; omega, ?_⟩
    intro i hi he
    rw [Policy.damage_append, Bool.or_eq_false_iff] at he
    exact (ra i hi he.1).symm.trans (rb i hi he.2)
  · rintro ⟨s, hs, hl, hc⟩
    let a := s.take r
    let b := s.drop r
    let t i := if g.damage a i then u i
      else v i
    refine ⟨t, ⟨a, ⟨(List.take_subset r s).trans hs, by simp [a]; omega⟩, ?_⟩,
      b, ⟨(List.drop_subset r s).trans hs, by simp [b]; omega⟩, ?_⟩
    · intro i _ hi; simp [t, hi]
    · intro i hi hb
      cases ha : g.damage a i with
      | true => simp [t, ha]
      | false =>
        have he : g.damage s i = false := by
          have hab : a ++ b = s := List.take_append_drop ..
          rw [← hab, Policy.damage_append, ha, hb]; rfl
        simpa [t, ha] using hc i hi he

end Policy

namespace Design

variable (d : Design X K V I C) (g : Policy J I)

def withBudget (r : Nat) : Design X K V I C :=
  {d with faults := (g.choices r).map g.damage}

/-- A world consistent with the white box and training, before the experiment. -/
def Candidate (w : World X C) : Prop :=
  d.Accurate w ∧ d.Clean w ∧ ∃ k ∈ d.sites, ∃ f, d.Direct w k f

/-- All raw disagreements are covered by the footprint of `s`. -/
def Cover (w u : World X C) (s : List J) : Prop :=
  ∀ i ∈ d.probes, g.damage s i = false →
    w.trial (d.setting i) (d.channel i) = u.trial (d.setting i) (d.channel i)

theorem budget_possible (r : Nat) (w : World X C) (t : I → Bool) :
    (d.withBudget g r).Possible w t ↔
    d.Candidate w ∧ ∃ s ∈ g.choices r, d.Reads w (g.damage s) t := by
  constructor
  · rintro ⟨k, hk, b, hb, ha, hc, hf, hr⟩
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hb
    exact ⟨⟨ha, hc, k, hk, hf⟩, s, hs, hr⟩
  · rintro ⟨⟨ha, hc, k, hk, hf⟩, s, hs, hr⟩
    exact ⟨k, hk, _, List.mem_map_of_mem hs, ha, hc, hf, hr⟩

/-- The factor two is exact even for overlapping incident footprints. One
common transcript exists iff twice the budget covers the disagreements. -/
theorem confusable_iff (r : Nat) (w u : World X C) :
    (∃ t, (d.withBudget g r).Possible w t ∧ (d.withBudget g r).Possible u t) ↔
    d.Candidate w ∧ d.Candidate u ∧ ∃ s ⊆ g.incidents, s.length ≤ 2*r ∧ d.Cover g w u s := by
  simp only [budget_possible]
  constructor
  · rintro ⟨t, ⟨hw, ht⟩, hu, ht'⟩
    exact ⟨hw, hu, (g.splice d.probes r _ _).mp ⟨t, ht, ht'⟩⟩
  · rintro ⟨hw, hu, h⟩
    obtain ⟨t, ht, ht'⟩ := (g.splice d.probes r (fun i => w.trial (d.setting i) (d.channel i))
      (fun i => u.trial (d.setting i) (d.channel i))).mpr h
    exact ⟨t, ⟨hw, ht⟩, hu, ht'⟩

/-- The minimum number of incidents covering a target-changing pair must be
strictly larger than twice the fault budget. This formulation also handles an
uncoverable disagreement without an artificial finite infinity. -/
theorem threshold [DecidableEq V] [DecidableEq C] (r : Nat) (x : X) :
    (d.withBudget g r).Elicits x ↔
    ∀ w u, d.Candidate w → d.Candidate u → w.fact x ≠ u.fact x →
      ∀ s ⊆ g.incidents, d.Cover g w u s → 2*r < s.length := by
  rw [elicitation_iff, certified_iff]
  constructor
  · intro hn w u hw hu he s hs hc
    apply Nat.lt_of_not_ge
    intro hl
    obtain ⟨t, ht, ht'⟩ := (d.confusable_iff g r w u).mpr ⟨hw, hu, s, hs, hl, hc⟩
    exact hn ⟨t, w, u, ht, ht', he⟩
  · rintro h ⟨t, w, u, ht, ht', he⟩
    obtain ⟨hw, hu, s, hs, hl, hc⟩ := (d.confusable_iff g r w u).mp ⟨t, ht, ht'⟩
    exact Nat.not_lt_of_ge hl (h w u hw hu he s hs hc)

end Design
end ELK
