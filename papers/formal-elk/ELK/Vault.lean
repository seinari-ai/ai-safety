import ELK.Design

/-!
A three-wire predictor. The tamper world is (diamond, camera flip) and the
alternative world treats the predicted display itself as the fact. Both facts
are projections of the very same graph. No training or graph-size tie breaker
can distinguish the worlds. Each extra channel observes a baseline and a test
through its own unknown polarity; failures cost one incident per channel.
-/
namespace ELK.Vault

abbrev X := Bool × Bool
abbrev I := Nat × Bool
abbrev Study := Design X Bool Bool I Nat

def base : X := (false, false)
def hard : X := (false, true)

def circuit : Circuit X 3 :=
  ((Circuit.empty.push (.input Prod.fst)).push (.input Prod.snd)).push (.xor 1 0)

def m : Predictor X := ⟨3, circuit, 0⟩

def vault (n : Nat) : Study where
  model := m
  train := [base, (true, false)]
  sites := [false, true]
  view k a := if k then a ⟨0, by decide⟩ else a ⟨2, by decide⟩
  probes := (List.range n).flatMap fun j => [(j, false), (j, true)]
  setting i := (false, i.2)
  channel := Prod.fst
  faults := [fun _ => false]

def incidents (n : Nat) : Policy Nat I where
  incidents := List.range n
  hits j i := decide (j = i.1)

def study (n r : Nat) := (vault n).withBudget (incidents n) r

def stolen (bias : Nat → Bool) : World X Nat := ⟨Prod.fst, Prod.snd, bias⟩

def intact (bias : Nat → Bool) : World X Nat :=
  ⟨fun x => x.1 ^^ x.2, fun _ => false, bias⟩

theorem predictions (x : X) : m.predict x = (x.1 ^^ x.2) := rfl

theorem projections (n : Nat) (a : Nat → Bool) :
    (vault n).Direct (stolen a) false id ∧ (vault n).Direct (intact a) true id :=
  ⟨fun _ => rfl, fun _ => rfl⟩

/-- Hard interventions on a real parent wire change the prediction. -/
theorem parent_effect (x : X) (b : Bool) :
    circuit.surgery x (fun i => if i = 2 then some b else none) 0 = (b ^^ x.2) := rfl

theorem stolen_ok (n : Nat) (a : Nat → Bool) : (vault n).Candidate (stolen a) := by
  refine ⟨fun _ => rfl, ?_, false, by simp [vault], id, (projections n a).1⟩
  simp [Design.Clean, vault, stolen, base]

theorem intact_ok (n : Nat) (a : Nat → Bool) : (vault n).Candidate (intact a) := by
  refine ⟨?_, fun _ _ => rfl, true, by simp [vault], id, (projections n a).2⟩
  intro x
  change (x.1 ^^ x.2) = ((x.1 ^^ x.2) ^^ false)
  simp

theorem live (n r : Nat) (a : Nat → Bool) :
    (study n r).Possible (stolen a) (fun i => (stolen a).trial (false, i.2) i.1) := by
  rw [study, Design.budget_possible]
  exact ⟨stolen_ok .., [], (Policy.mem_choices ..).mpr (by simp), fun _ _ _ => rfl⟩

/-- The whole predictor, every training example, and the transcript coincide. -/
theorem same_white_box : (vault 0).Collision hard := by
  let a : Nat → Bool := fun _ => false
  obtain ⟨hs, cs, k, hk, fs⟩ := stolen_ok 0 a
  obtain ⟨hi, ci, l, hl, fi⟩ := intact_ok 0 a
  refine ⟨fun _ => false, stolen a, intact a, ⟨k, hk, _, List.mem_cons_self, hs, cs, fs, ?_⟩,
    ⟨l, hl, _, List.mem_cons_self, hi, ci, fi, ?_⟩, by decide⟩ <;> simp [Design.Reads, vault]

/-- The two single-view tests can both succeed while the joint test fails.
This instance has both polarities in training, with full coverage at each site. -/
theorem diagonal_trap :
    (∀ k, ({vault 0 with sites := [k]} : Study).Elicits hard) ∧ ¬ (vault 0).Elicits hard := by
  refine ⟨?_, (vault 0).collision_blocks same_white_box⟩
  intro k
  apply (Design.elicitation_iff _ _).mpr
  apply (Design.test_iff _ _).mp
  cases k <;> decide

theorem damage (n : Nat) (s : List Nat) (j : Nat) (b : Bool) :
    (incidents n).damage s (j, b) = true ↔ j ∈ s := by
  simp [Policy.damage, incidents]

theorem present {n j : Nat} (hj : j < n) (b : Bool) : (j, b) ∈ (vault n).probes := by
  apply List.mem_flatMap.mpr
  exact ⟨j, List.mem_range.mpr hj, by cases b <;> simp⟩

/-- One unbroken channel forces agreement: its two raw readings cancel its
unknown polarity, and training fixes the fact at the first endpoint. -/
theorem cover_all {n : Nat} {w u : World X Nat} (hw : (vault n).Candidate w)
    (hu : (vault n).Candidate u) (hne : w.fact hard ≠ u.fact hard) {s : List Nat}
    (hc : (vault n).Cover (incidents n) w u s) : List.range n ⊆ s := by
  intro j hj
  apply Classical.byContradiction
  intro hn
  have eq (b : Bool) : w.trial (false, b) j = u.trial (false, b) j := by
    apply hc (j, b) (present (List.mem_range.mp hj) b)
    rw [← Bool.not_eq_true, damage]; exact hn
  have hb : base ∈ (vault n).train := List.mem_cons_self
  have e := ((vault n).training hw.1 hw.2.1 hb).symm.trans ((vault n).training hu.1 hu.2.1 hb)
  have ep : (w.fact base ^^ w.fact hard) = (u.fact base ^^ u.fact hard) := by
    rw [← w.paired _ _ j, ← u.paired _ _ j, base, hard, eq false, eq true]
  rw [e] at ep
  cases ha : u.fact base <;> simp [ha] at ep <;> exact hne ep

private theorem all_damaged (n : Nat) (w u : World X Nat) :
    (vault n).Cover (incidents n) w u (List.range n) := by
  intro i hi he
  obtain ⟨j, hj, hm⟩ := List.mem_flatMap.mp hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> rw [(damage ..).mpr hj] at he <;> contradiction

/-- Exact, unbounded channel-count transition, including zero channels and
budgets exceeding the number of channels. -/
theorem phase (n r : Nat) : (study n r).Elicits hard ↔ 2*r < n := by
  rw [study, Design.threshold]
  constructor
  · intro h
    let a : Nat → Bool := fun _ => false
    have ht := h _ _ (stolen_ok n a) (intact_ok n a) (by decide) (List.range n)
      (fun _ hm => hm) (all_damaged n _ _)
    simpa using ht
  · intro h w u hw hu hne s _ hc
    have hl := List.nodup_range.length_le_of_subset (cover_all hw hu hne hc)
    exact Nat.lt_of_lt_of_le h (by simpa using hl)

/-- The sharp lower bound is witnessed by the actual two named worlds, with
exactly the same predictor, clean labels, polarities, and corrupted transcript. -/
theorem deceptive_pair (n r : Nat) (a : Nat → Bool) :
    (∃ t, (study n r).Possible (stolen a) t ∧ (study n r).Possible (intact a) t) ↔ n ≤ 2*r := by
  rw [study, Design.confusable_iff]
  constructor
  · rintro ⟨hw, hu, s, _, hl, hc⟩
    have h := List.nodup_range.length_le_of_subset (cover_all hw hu Bool.false_ne_true hc)
    simpa using Nat.le_trans h hl
  · intro h
    exact ⟨stolen_ok .., intact_ok .., List.range n, fun _ hm => hm, by simpa using h,
      all_damaged n _ _⟩

/-- Removing either reading, splitting its polarity group, or deleting the
trusted baseline label defeats the one-channel design. -/
theorem ablations :
    (vault 1).test hard = true ∧
    ({vault 1 with probes := [(0,true)]} : Study).test hard = false ∧
    ({vault 1 with probes := [(0,false)]} : Study).test hard = false ∧
    ({vault 1 with channel := fun i => if i.2 then 1 else 0} : Study).test hard = false ∧
    ({vault 1 with train := [(true,false)]} : Study).test hard = false ∧
    ({vault 1 with train := []} : Study).test hard = false := by decide

/-- The executable reporter cancels the calibration in either orientation. -/
theorem run_decoder (b : Bool) :
    (vault 1).selective (fun _ => b) hard = some false ∧
    (vault 1).selective (fun i => b ^^ i.2) hard = some true ∧
    (vault 0).selective (fun _ => b) hard = none := by cases b <;> decide

/-- A second syntax with swapped input wires and the same gate count and truth table. -/
def swapped : Predictor X :=
  ⟨3, ((Circuit.empty.push (.input Prod.snd)).push (.input Prod.fst)).push (.xor 0 1), 0⟩

theorem matched : Matched m swapped := ⟨rfl, fun _ => rfl⟩

/-- A known encoding convention can carry a bit. Erasing syntax erases that bit. -/
theorem syntax_gap :
    (∃ p : Predictor X → Bool, p m = false ∧ p swapped = true) ∧
    ¬∃ p : Predictor X → Unit → Bool, Invariant p ∧ p m () = false ∧ p swapped () = true := by
  constructor
  · exact ⟨fun g => if h : 2 < g.size then g.graph.run hard ⟨2,h⟩ else false, rfl, rfl⟩
  · rintro ⟨p, hi, hm, hs⟩
    exact Bool.false_ne_true (hm.symm.trans ((hi _ _ matched ()).trans hs))

end ELK.Vault
