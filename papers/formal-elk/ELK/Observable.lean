import ELK.Design

/-! Work in one public-data fiber. A world can include arbitrary nuisance state.
The free calibration is quantified *after* the world, independently in each copy. -/
namespace ELK
variable {W X I C J : Type}

structure Experiment (W I C J : Type) where
  ids : List I
  channel : I → C
  policy : Policy J I
  ideal : W → I → Bool
  truth : W → Bool

namespace Experiment
variable (d : Experiment W I C J)

def Fits (r : Nat) (w : W) (t : I → Bool) :=
  ∃ b : C → Bool, d.policy.Admits d.ids r (fun i => d.ideal w i ^^ b (d.channel i)) t

def Identifies (r : Nat) := ∃ p : (I → Bool) → Bool, ∀ w t, d.Fits r w t → p t = d.truth w

def Live (s : List J) (i : I) := i ∈ d.ids ∧ d.policy.damage s i = false

def Contrast (w u : W) (s : List J) :=
  ∃ i j, d.Live s i ∧ d.Live s j ∧ d.channel i = d.channel j ∧
    (d.ideal w i ^^ d.ideal w j) ≠ (d.ideal u i ^^ d.ideal u j)

private theorem square (a b c e : Bool) :
    (a ^^ b) = (c ^^ e) ↔ (a ^^ c) = (b ^^ e) := by
  cases a <;> cases b <;> cases c <;> cases e <;> decide

/-- Complete invariants of a surviving channel: all its two-use contrasts. -/
theorem gauge (w u : W) (s : List J) : ¬ d.Contrast w u s ↔
    ∃ b : C → Bool, ∀ i, d.Live s i → (d.ideal w i ^^ d.ideal u i) = b (d.channel i) := by
  classical
  constructor
  · intro h
    let b (c : C) := decide (∃ j, d.Live s j ∧ d.channel j = c ∧ (d.ideal w j ^^ d.ideal u j) = true)
    refine ⟨b, fun i hi => ?_⟩
    apply Bool.eq_iff_iff.mpr
    simp only [b, decide_eq_true_eq]
    refine ⟨fun he => ⟨i, hi, rfl, he⟩, ?_⟩
    rintro ⟨j, hj, hc, he⟩
    have eq := (square ..).mp (Classical.byContradiction fun hn => h ⟨i,j,hi,hj,hc.symm,hn⟩)
    rwa [eq]
  · rintro ⟨b, hb⟩ ⟨i, j, hi, hj, hc, hn⟩
    apply hn; rw [square, hb i hi, hb j hj, hc]

theorem collision (r : Nat) (w u : W) :
    (∃ t, d.Fits r w t ∧ d.Fits r u t) ↔
      ∃ s ⊆ d.policy.incidents, s.length ≤ 2*r ∧ ¬ d.Contrast w u s := by
  constructor
  · rintro ⟨t, ⟨b,hb⟩, c,hc⟩
    obtain ⟨s,hs,hl,h⟩ := (d.policy.splice d.ids r _ _).mp ⟨t,hb,hc⟩
    exact ⟨s, hs, hl, (d.gauge ..).mpr ⟨fun x => b x ^^ c x,
      fun i hi => (square ..).mp (h i hi.1 hi.2)⟩⟩
  · rintro ⟨s, hs, hl, hn⟩
    obtain ⟨b, hb⟩ := (d.gauge ..).mp hn
    obtain ⟨t,hv,hu⟩ := (d.policy.splice d.ids r (fun i => d.ideal w i ^^ false)
      (fun i => d.ideal u i ^^ b (d.channel i))).mpr
        ⟨s,hs,hl,fun i hi he => (square ..).mpr (by simpa using hb i ⟨hi,he⟩)⟩
    exact ⟨t, ⟨fun _ => false,hv⟩, b,hu⟩

/-- No decoder, truth-wire, or finiteness hypothesis on W. For empty W both
sides are vacuous. The existential reporter can use classical selection. -/
theorem quotient (r : Nat) : d.Identifies r ↔
    ∀ w u, d.truth w ≠ d.truth u → ∀ s ⊆ d.policy.incidents, s.length ≤ 2*r → d.Contrast w u s := by
  classical
  constructor
  · rintro ⟨p,h⟩ w u he s hs hl
    apply Classical.byContradiction; intro hn
    obtain ⟨t,ht,hu⟩ := (d.collision ..).mpr ⟨s,hs,hl,hn⟩
    exact he ((h _ _ ht).symm.trans (h _ _ hu))
  · intro h
    refine ⟨fun t => decide (∃ w, d.Fits r w t ∧ d.truth w = true), fun w t ht => ?_⟩
    rw [Bool.eq_iff_iff, decide_eq_true_eq]
    refine ⟨?_,fun e => ⟨w,ht,e⟩⟩
    rintro ⟨u,hu,he⟩
    obtain ⟨s,hs,hl,hn⟩ := (d.collision ..).mp ⟨t,ht,hu⟩
    exact (Classical.byContradiction fun e => hn (h w u e s hs hl) : d.truth w = d.truth u).trans he

/-- Every raw bit string is possible, even without an incident. -/
theorem single_use (h : ∀ i ∈ d.ids, ∀ j ∈ d.ids, d.channel i = d.channel j → i = j)
    (r : Nat) (w : W) (t : I → Bool) : d.Fits r w t := by
  classical
  let b c := decide (∃ j ∈ d.ids, d.channel j = c ∧ (d.ideal w j ^^ t j) = true)
  refine ⟨b, [], (Policy.mem_choices ..).mpr (by simp), fun i hi _ => ?_⟩
  have e : b (d.channel i) = (d.ideal w i ^^ t i) := by
    apply Bool.eq_iff_iff.mpr; simp only [b, decide_eq_true_eq]
    exact ⟨fun ⟨j,hj,hc,he⟩ => h j hj i hi hc ▸ he, fun he => ⟨i,hi,rfl,he⟩⟩
  simp [e]

/-- Recode both the sensor and its raw tape by the same public bit. -/
def recode (y : I → Bool) := {d with ideal := fun w i => d.ideal w i ^^ y i}

theorem recode_iff (y : I → Bool) (r : Nat) (w : W) (t : I → Bool) :
    (d.recode y).Fits r w (fun i => t i ^^ y i) ↔ d.Fits r w t := by
  have cancel (a b c z : Bool) : (a ^^ z) = ((b ^^ z) ^^ c) ↔ a = (b ^^ c) := by
    cases a <;> cases b <;> cases c <;> cases z <;> decide
  simp only [recode, Fits, Policy.Admits, cancel]

end Experiment

/-- The mask reader ignores a surgical change of the fact slot. -/
def World.maskReader (w : World X C) (x : X) (_ : Bool) := w.mask x

theorem World.no_arrow (w : World X C) (x : X) (z : Bool) :
    w.maskReader x (!z) = w.maskReader x z ∧ w.sensor x (!z) ≠ w.sensor x z := by
  rw [sensor_effect]; simp [maskReader]

theorem mask_equivalence (d : Experiment W I C J) (phys : W → World X C) (x : I → X)
    (y : I → Bool) (hy : ∀ w i, (phys w).camera (x i) = y i)
    (hm : ∀ w i, d.ideal w i = (phys w).mask (x i)) (r : Nat) (w : W) (t : I → Bool) :
    ({d with ideal := fun v i => (phys v).fact (x i)} : Experiment W I C J).Fits r w
      (fun i => t i ^^ y i) ↔ d.Fits r w t := by
  have eq : (fun v i => (phys v).fact (x i)) = (fun v i => d.ideal v i ^^ y i) := by
    funext v i
    rw [hm, ← hy, World.camera, World.sensor]
    cases (phys v).fact (x i) <;> cases (phys v).mask (x i) <;> rfl
  rw [eq]; exact d.recode_iff ..

namespace Design
variable {K V Q : Type} (d : Design X K V I C)

/-- Entire response table, even for an infinite space of queries. `f` can
inspect syntax, the full table of simultaneous overrides, labels and camera. -/
def publicOracle (f : Predictor X → (X → (Fin d.model.size → Option Bool) →
    Fin d.model.size → Bool) → List (X × Bool) → (X → Bool) → Q → Bool) (w : World X C) :=
  f d.model d.model.graph.surgery (d.labels w) w.camera

/-- An arbitrary functional of the whole oracle subsumes every terminating
adaptive policy, and even rules with access to infinitely many responses. -/
theorem public_impossible (x : X) (amb : ∃ w u, d.Candidate w ∧ d.Candidate u ∧ w.fact x ≠ u.fact x)
    (f : Predictor X → (X → (Fin d.model.size → Option Bool) → Fin d.model.size → Bool) →
      List (X × Bool) → (X → Bool) → Q → Bool) :
    ¬ ∃ p : (Q → Bool) → Bool, ∀ w, d.Candidate w → p (d.publicOracle f w) = w.fact x := by
  obtain ⟨w,u,hw,hu,he⟩ := amb
  have cam : w.camera = u.camera := funext fun y => (hw.1 y).symm.trans (hu.1 y)
  have lab : d.labels w = d.labels u := by
    apply List.map_congr_left
    intro y hy; rw [← d.training hw.1 hw.2.1 hy, ← d.training hu.1 hu.2.1 hy]
  have eq : d.publicOracle f w = d.publicOracle f u := by simp only [publicOracle, lab, cam]
  rintro ⟨p,h⟩; exact he ((h w hw).symm.trans ((congrArg p eq).trans (h u hu)))

end Design
end ELK
