import ELK.Robust

/-! White-box and behavior-preserving observations. The ambiguity is exactly
between a sensor-correct and a sensor-wrong world at the disputed target. -/
namespace ELK

variable {X K V I C : Type}

namespace Design
variable (d : Design X K V I C)

theorem accurate_of_possible {w : World X C} {t} (h : d.Possible w t) : d.Accurate w := by
  obtain ⟨_, _, _, _, ha, _⟩ := h
  exact ha

theorem clean_of_possible {w : World X C} {t} (h : d.Possible w t) : d.Clean w := by
  obtain ⟨_, _, _, _, _, hc, _⟩ := h
  exact hc

/-- Every failure can be oriented as a missed tamper versus a false alarm.
The two worlds need not agree on anything hidden. -/
theorem simulator_collision (x : X) : d.Collision x ↔
    ∃ t w u, d.Possible w t ∧ d.Possible u t ∧ w.mask x = true ∧ u.mask x = false := by
  constructor
  · rintro ⟨t, w, u, hw, hu, hne⟩
    have e := (d.accurate_of_possible hw x).symm.trans (d.accurate_of_possible hu x)
    unfold World.camera World.sensor at e
    have hm : w.mask x ≠ u.mask x := by
      intro h; rw [h] at e
      cases h₁ : w.fact x <;> cases h₂ : u.fact x <;> cases h₃ : u.mask x <;>
        simp [h₁, h₂, h₃] at e hne
    cases h : w.mask x with
    | false => exact ⟨t, u, w, hu, hw, by simp [h] at hm; exact hm, h⟩
    | true => exact ⟨t, w, u, hw, hu, h, by simp [h] at hm; exact hm⟩
  · rintro ⟨t, w, u, hw, hu, hm, hn⟩
    have e := (d.simulator_wrong (d.accurate_of_possible hw) x).mpr hm
    have he := d.accurate_of_possible hu x
    simp [World.camera, World.sensor, hn] at he
    exact ⟨t, w, u, hw, hu, fun eq => e (he.trans eq.symm)⟩

/-- The full labeled training list may be passed to an arbitrary white-box rule. -/
def labels (w : World X C) : List (X × Bool) := d.train.map (fun x => (x, w.fact x))

theorem public_labels {w : World X C} {t} (h : d.Possible w t) :
    d.labels w = d.train.map (fun x => (x, d.model.predict x)) := by
  apply List.map_congr_left
  intro x hx
  rw [d.training (d.accurate_of_possible h) (d.clean_of_possible h) hx]

/-- The first argument includes graph syntax, so arbitrary internal wire
interventions and complexity statistics are available to `p`. -/
theorem white_box_iff [DecidableEq V] [DecidableEq C] (x : X) :
    (∃ p : Predictor X → List (X × Bool) → (I → Bool) → X → Bool,
      ∀ t w, d.Possible w t → p d.model (d.labels w) t x = w.fact x) ↔ d.Certified x := by
  rw [← d.elicitation_iff]
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨p d.model (d.train.map (fun y => (y, d.model.predict y))), ?_⟩
    intro t w hw
    rw [← d.public_labels hw]; exact hp t w hw
  · rintro ⟨p, hp⟩; exact ⟨fun _ _ => p, hp⟩

/-- A stronger input assumption than the main theorem needs: one known site,
no experiments. A target is then identifiable exactly by a training fiber hit. -/
theorem known_site (k : K) (hs : d.sites = [k]) (hp : d.probes = []) (live : d.Realizable)
    [DecidableEq V] (x : X) : d.Elicits x ↔ ∃ y ∈ d.train, d.code k y = d.code k x := by
  constructor
  · intro he
    apply Classical.byContradiction
    intro hn
    obtain ⟨t, w, hw⟩ := live
    have hw' := hw
    obtain ⟨l, hl, b, hb, ha, hc, ⟨f, hf⟩, _⟩ := hw'
    rw [hs, List.mem_singleton] at hl
    subst l
    let g v := if v = d.code k x then !(f v) else f v
    let u := d.realize k g w.bias
    have hg : d.Clean u := by
      apply d.realize_clean
      intro y hy
      have hne : d.code k y ≠ d.code k x := fun e => hn ⟨y, hy, e⟩
      simp [g, hne, hf y, d.training ha hc hy]
    have hu : d.Possible u t := by
      refine ⟨k, by simp [hs], b, hb, d.realize_accurate _ _ _, hg, ⟨g, fun _ => rfl⟩, ?_⟩
      simp [Reads, hp]
    apply d.collision_blocks _ he
    exact ⟨t, w, u, hw, hu, by simp [u, realize, g, hf x]⟩
  · rintro ⟨y, hy, he⟩
    refine ⟨fun _ _ => d.model.predict y, ?_⟩
    rintro t w ⟨l, hl, _, _, ha, hc, ⟨f, hf⟩, _⟩
    rw [hs, List.mem_singleton] at hl
    subst l
    exact (d.training ha hc hy).trans ((hf y).symm.trans (he ▸ hf x))

end Design

/-- Across public predictors, invariant rules can use behavior and matched
gate count, plus arbitrary side evidence `E`. -/
def Matched (m n : Predictor X) : Prop :=
  m.size = n.size ∧ ∀ x, m.predict x = n.predict x

def Invariant {E : Type} (p : Predictor X → E → Bool) : Prop :=
  ∀ m n, Matched m n → ∀ e, p m e = p n e

/-- Exact obstruction across a family of re-encodings. `adm` relates a
predictor and its accessible data to the hidden target bit. -/
theorem invariant_iff {E : Type} (adm : Predictor X → E → Bool → Prop) :
    (∃ p, Invariant p ∧ ∀ m e z, adm m e z → p m e = z) ↔
    ∀ m n e z v, adm m e z → adm n e v → Matched m n → z = v := by
  classical
  constructor
  · rintro ⟨p, hi, hp⟩ m n e z v hz hv hm
    exact (hp _ _ _ hz).symm.trans ((hi m n hm e).trans (hp _ _ _ hv))
  · intro h
    let p (m : Predictor X) (e : E) := decide (∃ n, Matched m n ∧ adm n e true)
    refine ⟨p, ?_, ?_⟩
    · intro m n hm e
      have eq : ∀ q, Matched m q ↔ Matched n q := by
        intro q
        exact ⟨fun hq => ⟨hm.1.symm.trans hq.1, fun y => (hm.2 y).symm.trans (hq.2 y)⟩,
          fun hq => ⟨hm.1.trans hq.1, fun y => (hm.2 y).trans (hq.2 y)⟩⟩
      simp only [p, eq]
    · intro m e z hz
      cases z with
      | true => exact decide_eq_true ⟨m, ⟨rfl, fun _ => rfl⟩, hz⟩
      | false =>
        apply decide_eq_false
        rintro ⟨n, hm, hn⟩
        exact Bool.false_ne_true (h m n e false true hz hn hm)

end ELK
