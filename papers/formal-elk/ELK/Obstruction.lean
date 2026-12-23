import ELK.Graph
import ELK.Transport

/-!
The two-view obstruction. Build an incidence system from the design alone.
There is one vertex for every observed value in each copy of the view, and one
for each physical channel. The latter stores the *difference* of calibrations.
The two worlds need not choose the same site or the same faulty measurements.
-/
namespace ELK

variable {X K V I C U : Type}

theorem xor_zero (a b : Bool) : (a ^^ b) = false ↔ a = b := by
  cases a <;> cases b <;> decide

theorem sat_append (r s : List (Row U)) (a : U → Bool) :
    Sat (r ++ s) a ↔ Sat r a ∧ Sat s a := by
  simp only [Sat, List.mem_append]
  exact ⟨fun h => ⟨fun v hv => h v (.inl hv), fun v hv => h v (.inr hv)⟩,
         fun ⟨hr, hs⟩ v hv => hv.elim (hr v) (hs v)⟩

theorem sat_map (l : List X) (r : X → Row U) (a : U → Bool) :
    Sat (l.map r) a ↔ ∀ x ∈ l, (r x).eval a = false := by
  constructor
  · exact fun h x hx => h _ (List.mem_map_of_mem hx)
  · intro h s hs; obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hs; exact h x hx

namespace Design

variable (d : Design X K V I C)

def anchors (k : K) (key : V → U) : List (Row U) :=
  d.train.map fun x => .add (.var (key (d.code k x))) (.bit (d.model.predict x))

theorem sat_anchors (k : K) (key : V → U) (a : U → Bool) :
    Sat (d.anchors k key) a ↔ ∀ x ∈ d.train, a (key (d.code k x)) = d.model.predict x := by
  simp only [anchors, sat_map, Row.eval, xor_zero]

abbrev Vertex (V C : Type) := V ⊕ V ⊕ C

def left (a : Vertex V C → Bool) (v : V) := a (.inl v)
def right (a : Vertex V C → Bool) (v : V) := a (.inr (.inl v))
def delta (a : Vertex V C → Bool) (c : C) := a (.inr (.inr c))

/-- The two anchor lists and all reliable-in-both three-vertex incidences.
The final signed edge asks for opposite facts at `x`. -/
def fork (k l : K) (b e : I → Bool) (x : X) : List (Row (Vertex V C)) :=
  d.anchors k Sum.inl ++
  d.anchors l (fun v => .inr (.inl v)) ++
  ((d.probes.filter fun i => !b i && !e i).map fun i =>
    .add (.var (.inl (d.code k (d.setting i))))
      (.add (.var (.inr (.inl (d.code l (d.setting i))))) (.var (.inr (.inr (d.channel i)))))) ++
  [.add (.add (.var (.inl (d.code k x))) (.var (.inr (.inl (d.code l x))))) (.bit true)]

theorem sat_fork (k l : K) (b e : I → Bool) (x : X) (a : Vertex V C → Bool) :
    Sat (d.fork k l b e x) a ↔
    (∀ y ∈ d.train, left a (d.code k y) = d.model.predict y) ∧
    (∀ y ∈ d.train, right a (d.code l y) = d.model.predict y) ∧
    (∀ i ∈ d.probes, b i = false → e i = false →
      left a (d.code k (d.setting i)) = (right a (d.code l (d.setting i)) ^^ delta a (d.channel i))) ∧
    left a (d.code k x) ≠ right a (d.code l x) := by
  simp only [fork, sat_append, sat_anchors, sat_map, List.mem_filter, Bool.and_eq_true,
    Bool.not_eq_true', and_imp, Row.eval, xor_zero, left, right, delta, and_assoc]
  simp [Sat, Row.eval]

def Twin (k l : K) (b e : I → Bool) (x : X) : Prop :=
  ∃ t w u, d.Fits w k b t ∧ d.Fits u l e t ∧ w.fact x ≠ u.fact x

private theorem cancel (a b c e : Bool) (h : (a ^^ c) = (b ^^ e)) :
    a = (b ^^ (c ^^ e)) := by
  revert h; cases a <;> cases b <;> cases c <;> cases e <;> decide

/-- Every indistinguishable pair induces a signed coloring. -/
theorem twin_coloring {k l : K} {b e : I → Bool} {x : X} (h : d.Twin k l b e x) :
    ∃ a, Sat (d.fork k l b e x) a := by
  obtain ⟨t, w, u, ⟨hw, cw, ⟨f, hf⟩, rw⟩, ⟨hu, cu, ⟨g, hg⟩, ru⟩, hne⟩ := h
  let a : Vertex V C → Bool := Sum.elim f (Sum.elim g (fun c => w.bias c ^^ u.bias c))
  refine ⟨a, (d.sat_fork ..).mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · exact fun y hy => (hf y).trans (d.training hw cw hy).symm
  · exact fun y hy => (hg y).trans (d.training hu cu hy).symm
  · intro i hi hb he
    change f _ = (g _ ^^ (w.bias _ ^^ u.bias _))
    rw [hf, hg]
    exact cancel _ _ _ _ ((rw i hi hb).symm.trans (ru i hi he))
  · change f _ ≠ g _
    rw [hf, hg]; exact hne

/-- Conversely, choose zero polarity in the left world, the coloring's polarity
in the right. On a faulty coordinate copy the other world's reading. This
constructs both structural equations and a *single raw transcript*. -/
theorem coloring_twin {k l : K} {b e : I → Bool} {x : X} {a : Vertex V C → Bool}
    (h : Sat (d.fork k l b e x) a) : d.Twin k l b e x := by
  obtain ⟨hf, hg, hc, hne⟩ := (d.sat_fork ..).mp h
  let w := d.realize k (left a) (fun _ => false)
  let u := d.realize l (right a) (delta a)
  let t i := if b i then u.trial (d.setting i) (d.channel i) else w.trial (d.setting i) (d.channel i)
  refine ⟨t, w, u, ⟨d.realize_accurate _ _ _, d.realize_clean _ _ _ hf, ⟨left a, fun _ => rfl⟩, ?_⟩,
    ⟨d.realize_accurate _ _ _, d.realize_clean _ _ _ hg, ⟨right a, fun _ => rfl⟩, ?_⟩, hne⟩
  · intro i _ hb; simp [t, hb]
  · intro i hi he
    cases hb : b i with
    | true => simp [t, hb]
    | false => simpa [t, hb, w, u, realize, World.trial] using hc i hi hb he

/-- A collision with specified sites and faults is exactly the failure of
signed-incidence cancellation. This direction also covers infeasible sites. -/
theorem twin_iff [DecidableEq V] [DecidableEq C] (k l : K) (b e : I → Bool) (x : X) :
    d.Twin k l b e x ↔ ¬ Odd (d.fork k l b e x) := by
  rw [odd_iff, Classical.not_not]
  exact ⟨d.twin_coloring, fun ⟨_, h⟩ => d.coloring_twin h⟩

def Certified [DecidableEq V] [DecidableEq C] (x : X) : Prop :=
  ∀ k ∈ d.sites, ∀ l ∈ d.sites, ∀ b ∈ d.faults, ∀ e ∈ d.faults, Odd (d.fork k l b e x)

theorem certified_iff [DecidableEq V] [DecidableEq C] (x : X) :
    d.Certified x ↔ ¬d.Collision x := by
  constructor
  · rintro h ⟨t, w, u, ⟨k, hk, b, hb, hw⟩, ⟨l, hl, e, he, hu⟩, hne⟩
    exact (d.twin_iff k l b e x).mp ⟨t, w, u, hw, hu, hne⟩ (h k hk l hl b hb e he)
  · intro h k hk l hl b hb e he
    apply Classical.byContradiction
    intro hn
    obtain ⟨t, w, u, hw, hu, hne⟩ := (d.twin_iff k l b e x).mpr hn
    exact h ⟨t, w, u, ⟨k, hk, b, hb, hw⟩, ⟨l, hl, e, he, hu⟩, hne⟩

/-- Executable, pre-experiment certificate test. -/
def test [DecidableEq V] [DecidableEq C] (x : X) : Bool :=
  d.sites.all fun k => d.sites.all fun l => d.faults.all fun b => d.faults.all fun e =>
    (solve (d.fork k l b e x)).isNone

theorem test_iff [DecidableEq V] [DecidableEq C] (x : X) :
    d.test x = true ↔ d.Certified x := by
  simp only [test, List.all_eq_true, Option.isNone_iff_eq_none, solve_none_iff, Certified]

end Design
end ELK
