import ELK.Obstruction

/-!
Single-view elimination reconstructs the set of possible answers from actual
readings. Paired elimination determines before collecting them whether that set
will be a singleton on every realizable transcript.
-/
namespace ELK.Design

variable {X K V I C : Type} (d : Design X K V I C)

/-- Fit one calibration and one arbitrary truth table at a time. -/
def fitRows (k : K) (b t : I → Bool) (x : X) (z : Bool) : List (Row (V ⊕ C)) :=
  d.anchors k Sum.inl ++
  ((d.probes.filter fun i => !b i).map fun i =>
    .add (.add (.var (.inl (d.code k (d.setting i)))) (.var (.inr (d.channel i)))) (.bit (t i))) ++
  [.add (.var (.inl (d.code k x))) (.bit z)]

theorem sat_fit (k : K) (b t : I → Bool) (x : X) (z : Bool) (a : V ⊕ C → Bool) :
    Sat (d.fitRows k b t x z) a ↔
      (∀ y ∈ d.train, a (.inl (d.code k y)) = d.model.predict y) ∧
      (∀ i ∈ d.probes, b i = false →
        (a (.inl (d.code k (d.setting i))) ^^ a (.inr (d.channel i))) = t i) ∧
      a (.inl (d.code k x)) = z := by
  simp only [fitRows, sat_append, sat_anchors, sat_map, List.mem_filter,
    Bool.not_eq_true', and_imp, Row.eval, xor_zero, and_assoc]
  simp [Sat, Row.eval]

theorem fit_iff (k : K) (b t : I → Bool) (x : X) (z : Bool) :
    (∃ a, Sat (d.fitRows k b t x z) a) ↔ ∃ w, d.Fits w k b t ∧ w.fact x = z := by
  constructor
  · rintro ⟨a, ha⟩
    obtain ⟨hc, hr, hx⟩ := (d.sat_fit ..).mp ha
    let f v := a (.inl v)
    let bias c := a (.inr c)
    exact ⟨d.realize k f bias, ⟨d.realize_accurate _ _ _, d.realize_clean _ _ _ hc,
      ⟨f, fun _ => rfl⟩, fun i hi hb => (hr i hi hb).symm⟩, hx⟩
  · rintro ⟨w, ⟨hw, hc, ⟨f, hf⟩, hr⟩, hx⟩
    refine ⟨Sum.elim f w.bias, (d.sat_fit ..).mpr ⟨?_, ?_, ?_⟩⟩
    · exact fun y hy => (hf y).trans (d.training hw hc hy).symm
    · intro i hi hb
      change (f _ ^^ w.bias _) = _
      rw [hf]; exact (hr i hi hb).symm
    · exact (hf x).trans hx

variable [DecidableEq V] [DecidableEq C]

def supports (t : I → Bool) (x : X) (z : Bool) : Bool :=
  d.sites.any fun k => d.faults.any fun b => (solve (d.fitRows k b t x z)).isSome

theorem supports_iff (t : I → Bool) (x : X) (z : Bool) :
    d.supports t x z = true ↔ ∃ w, d.Possible w t ∧ w.fact x = z := by
  simp only [supports, List.any_eq_true, solve_iff, fit_iff, Possible]
  exact ⟨fun ⟨k, hk, b, hb, w, hw, hz⟩ => ⟨w, ⟨k, hk, b, hb, hw⟩, hz⟩,
    fun ⟨w, ⟨k, hk, b, hb, hw⟩, hz⟩ => ⟨k, hk, b, hb, w, hw, hz⟩⟩

/-- Total answer. In an ambiguous case either bit incurs worst-case error one. -/
def report (t : I → Bool) (x : X) : Bool := d.supports t x true

/-- A certified target requires neither the actual site nor any calibration input. -/
theorem correct_of_certified {x : X} (hc : d.Certified x) : d.Correct d.report x := by
  intro t w hw
  cases e : w.fact x with
  | true => exact (d.supports_iff ..).mpr ⟨w, hw, e⟩
  | false =>
    rw [← Bool.not_eq_true]
    intro h
    obtain ⟨u, hu, he⟩ := (d.supports_iff t x true).mp h
    exact (d.certified_iff x).mp hc ⟨t, w, u, hw, hu, by simp [e, he]⟩

/-- Structural characterization with arbitrary reporters on the left and a
finite, public, transcript-independent certificate on the right. -/
theorem elicitation_iff (x : X) : d.Elicits x ↔ d.Certified x := by
  refine ⟨fun hp => (d.certified_iff x).mpr (fun h => d.collision_blocks h hp), ?_⟩
  exact fun hc => ⟨d.report, d.correct_of_certified hc⟩

theorem sharp (x : X) : d.test x = true ↔ d.Correct d.report x := by
  rw [d.test_iff, ← d.elicitation_iff]
  exact ⟨fun h => d.correct_of_certified ((d.elicitation_iff x).mp h), fun h => ⟨_, h⟩⟩

theorem all_targets (targets : X → Prop) :
    (∃ p, ∀ x, targets x → d.Correct p x) ↔ ∀ x, targets x → d.test x = true := by
  constructor
  · rintro ⟨p, hp⟩ x hx
    exact (d.test_iff x).mpr ((d.elicitation_iff x).mp ⟨p, hp x hx⟩)
  · exact fun h => ⟨d.report, fun x hx => (d.sharp x).mp (h x hx)⟩

/-- Optional, transcript-specific answer. It is returned exactly when at least
one explanation exists and all possible explanations agree. -/
def selective (t : I → Bool) (x : X) : Option Bool :=
  let a := d.report t x
  if d.supports t x a && !(d.supports t x (!a)) then some a else none

theorem selective_iff (t : I → Bool) (x : X) (z : Bool) :
    d.selective t x = some z ↔ (∃ w, d.Possible w t) ∧ ∀ w, d.Possible w t → w.fact x = z := by
  have aux : d.selective t x = some z ↔
      d.supports t x z = true ∧ ¬d.supports t x (!z) = true := by
    unfold selective report
    cases z <;> cases ht : d.supports t x true <;> cases hf : d.supports t x false <;> simp [ht, hf]
  rw [aux, d.supports_iff, d.supports_iff]
  constructor
  · rintro ⟨⟨w, hw, _⟩, hn⟩
    refine ⟨⟨w, hw⟩, fun u hu => ?_⟩
    exact Classical.byContradiction (fun h => hn ⟨u, hu, Bool.eq_not_of_ne h⟩)
  · rintro ⟨⟨w, hw⟩, h⟩
    refine ⟨⟨w, hw, h w hw⟩, ?_⟩
    rintro ⟨u, hu, he⟩; rw [h u hu] at he; cases z <;> contradiction

/-- A false test always has a realizable ambivalent transcript, even if some
sites in the design could never fit the training data. -/
theorem failed_test (x : X) : d.test x = false ↔ d.Collision x := by
  rw [← Bool.not_eq_true, d.test_iff, d.certified_iff, Classical.not_not]

end ELK.Design
