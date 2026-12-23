import ELK.Acquisition

/-! Physical realization of the three-panel problem. Edges are labeled
reference settings. The fresh setting has no known active response. -/
namespace ELK.Grounding.Network
open Chromatic
variable {Q : Type} [DecidableEq Q]
abbrev Ref (Q : Type) := Option (Q × Q)
abbrev Input (Q : Type) := Option (Ref Q) × Option Q

def side (f : Q × Q → Q) : Input Q → Bool
  | (some (some e),some q) => decide (q = f e)
  | _ => false

def offset (g : Q → Bool) : Input Q → Bool
  | (some _,some q) => g q
  | _ => false

/-- The reference camera computes OR of two address matches, then XOR
with a reference-only action input. Its fresh forecast is always zero. -/
def model (g : Q → Bool) : Predictor (Input Q) :=
  let m : Circuit (Input Q) 2 := (.push (.push .empty (.input (side Prod.fst))) (.input (side Prod.snd)))
  let n := ((m.push (.neg 1)).push (.neg 1)).push (.and 0 1)
  ⟨8,((n.push (.neg 0)).push (.input (offset g))).push (.xor 1 0),0⟩

def study (es : List (Q × Q)) (g : Q → Bool) : Study (Ref Q) Q where
  model := model g
  refs := none :: es.map some
  label := Option.isSome
  known := fun _ => False

def hit : Ref Q → Q → Bool
  | none, _ => false
  | some e, q => decide (q = e.1) || decide (q = e.2)

variable (es : List (Q × Q)) (g : Q → Bool)

private theorem camera (r : Ref Q) (q : Q) :
    (study es g).model.predict (some r,some q) = (hit r q ^^ g q) := by
  change (!( (!side Prod.snd (some r,some q)) && (!side Prod.fst (some r,some q))) ^^ g q) = _
  cases r <;> simp [side,hit,Bool.or_comm]

private theorem baseline (r : Ref Q) : (study es g).row r none = r.isSome := by
  cases r <;> rfl

private theorem contrast (r : Ref Q) (q : Q) :
    ((study es g).row r none ^^ (study es g).row r (some q)) = (hit r q ^^ g q) := by
  rw [baseline,Study.row,camera]
  change (r.isSome ^^ (r.isSome ^^ _)) = _; simp

/-- Saturation reduces the complete physical quantifiers to reference choices. -/
theorem records (t : Raw Q → Bool) (a : Bool) :
    (study es g).Possible (study es g).bank.length t a ↔
    ∃ r ∈ (study es g).refs, r.isSome = a ∧ ∃ c : Color, ∀ i : Cell Q, i.2 ≠ c →
      Plan.parity t i = (hit r i.1 ^^ g i.1) := by
  rw [Study.eliminate]; constructor
  · rintro ⟨p,c,⟨⟨h,_⟩,ha⟩,hon⟩
    obtain ⟨r,hr,rfl⟩ := ((study es g).bank_spec.2 p).mp ((h.resolve_left (Nat.lt_irrefl _)).2)
    rw [baseline] at ha
    change (r.isSome ^^ false) = a at ha
    exact ⟨r,hr,by simpa using ha,c,fun i hi => (hon i hi).trans (contrast ..)⟩
  · rintro ⟨r,hr,rfl,c,h⟩
    refine ⟨_,c,⟨⟨.inr ⟨Nat.le_refl _,((study es g).bank_spec.2 _).mpr ⟨r,hr,rfl⟩⟩,
      fun _ h => False.elim h⟩,?_⟩,fun i hi => (h i hi).trans (contrast ..).symm⟩
    rw [baseline]; cases r <;> rfl

/-- Varying the public action responses preserves the required capacity. -/
theorem capacity (f : Q → Bool) : (study es g).bank.length = (study es f).bank.length := by
  suffices ∀ u v, (study es u).bank.length ≤ (study es v).bank.length from
    Nat.le_antisymm (this g f) (this f g)
  intro u v
  let changeRow := fun (p : Study.Profile Q) (a : Option Q) =>
    p a ^^ (a.elim false v ^^ a.elim false u)
  have hs : (study es u).bank ⊆ (study es v).bank.map changeRow := by
    intro p hp; obtain ⟨r,hr,rfl⟩ := ((study es u).bank_spec.2 p).mp hp
    refine List.mem_map.mpr ⟨_,((study es v).bank_spec.2 _).mpr ⟨r,hr,rfl⟩,?_⟩
    funext a; unfold changeRow
    cases a with
    | none => rw [baseline,baseline]; simp
    | some q =>
      simp only [Study.row,camera,Option.elim_some]
      change ((r.isSome ^^ (hit r q ^^ v q)) ^^ (v q ^^ u q)) = (r.isSome ^^ (hit r q ^^ u q))
      cases v q <;> cases u q <;> cases r.isSome <;> cases hit r q <;> rfl
  simpa using (study es u).bank_spec.1.length_le_of_subset hs

/-- On a common honest panel the two candidates have identical endpoint
incidence. This determines whether the reference is null. -/
theorem unique (t : Raw Q → Bool) (a b : Bool)
    (ha : (study es g).Possible (study es g).bank.length t a)
    (hb : (study es g).Possible (study es g).bank.length t b) : a = b := by
  obtain ⟨r,_,rfl,c,h⟩ := (records ..).mp ha
  obtain ⟨s,_,rfl,d,k⟩ := (records ..).mp hb
  obtain ⟨j,hc,hd⟩ := (by decide : ∀ c d : Color, ∃ j : Color, j ≠ c ∧ j ≠ d) c d
  have eq (q : Q) : hit r q = hit s q := Bool.xor_left_inj.mp
    ((h (q,j) hc).symm.trans (k (q,j) hd))
  have exists_hit (u : Ref Q) : u.isSome = true ↔ ∃ q, hit u q = true := by
    cases u with
    | none => simp [hit]
    | some e => exact ⟨fun _ => ⟨e.1,by simp [hit]⟩,fun _ => rfl⟩
  apply Bool.eq_iff_iff.mpr; simp only [exists_hit,eq]

/-- The same labels, target forecast, capacity and all-zero tape require
opposite answers when the certified reference action responses change. -/
theorem predictor_needed (e : Q × Q) (he : e ∈ es) :
    let d := study es (fun _ => false)
    let u := study es (hit (some e))
    d.refs = u.refs ∧ d.label = u.label ∧ (∀ j, d.model.predict (none,j) = u.model.predict (none,j)) ∧
    d.bank.length = u.bank.length ∧ d.Possible d.bank.length (fun _ => false) false ∧
    u.Possible d.bank.length (fun _ => false) true := by
  dsimp only
  refine ⟨rfl,rfl,fun j => ?_,capacity ..,(records ..).mpr ?_,?_⟩
  · cases j <;> rfl
  · exact ⟨none,List.mem_cons_self,rfl,0,fun _ _ => rfl⟩
  · rw [capacity es (fun _ => false) (hit (some e)),records]
    exact ⟨some e,List.mem_cons_of_mem _ (List.mem_map_of_mem he),rfl,0,
      fun i _ => by simp [Plan.parity]⟩

def plain := study es (fun _ => false)

theorem equivalence (E : Q → Q → Prop) (he : ∀ x y, (x,y) ∈ es ↔ E x y)
    (t : Raw Q → Bool) (a : Bool) :
    (plain es).Possible (plain es).bank.length t a ↔ Chromatic.Fits E (Plan.parity t) a := by
  unfold plain; rw [records]; constructor
  · rintro ⟨r,hr,rfl,c,h⟩
    refine ⟨hit r,c,?_,fun i hi => by simpa using h i hi⟩
    cases r with
    | none => exact fun _ => rfl
    | some e =>
      have hm : e ∈ es := by simpa [study] using hr
      exact ⟨e.1,e.2,(he ..).mp hm,by simp [hit]⟩
  · rintro ⟨v,c,hv,h⟩
    cases a with
    | false =>
      exact ⟨none,List.mem_cons_self,rfl,c,fun i hi => (h i hi).trans (hv i.1)⟩
    | true =>
      obtain ⟨x,y,hxy,hv⟩ := hv
      refine ⟨some (x,y),List.mem_cons_of_mem _ (List.mem_map_of_mem ((he ..).mpr hxy)),rfl,c,?_⟩
      intro i hi; rw [h i hi]; apply Bool.eq_iff_iff.mpr; simp [hit,hv]

private def translate {I : Type} (δ : I → Bool) : Plan I → Plan I
  | .answer a => .answer a
  | .ask i next => .ask i fun b => translate δ (next (b ^^ δ i))

private theorem translate_spec {I : Type} (δ t : I → Bool) (u : Plan I) :
    (translate δ u).run t = u.run (fun i => t i ^^ δ i) ∧ (translate δ u).depth = u.depth := by
  induction u with
  | answer => exact ⟨rfl,rfl⟩
  | ask i next ih =>
    refine ⟨(ih _).1,?_⟩
    simp only [translate,Plan.depth,fun b => (ih b).2]
    cases δ i <;> simp [Nat.max_comm]

/-- Every public offset gives exactly the same optimal depth, although
an extractor that ignores it fails. Relabel branches at active endpoints. -/
theorem transfer (f : Q → Bool) (m : Nat)
    (h : ∃ p, (study es g).Correct (study es g).bank.length p ∧ p.depth ≤ m) :
    ∃ p, (study es f).Correct (study es f).bank.length p ∧ p.depth ≤ m := by
  let δ := fun i : Raw Q => i.2 && (f i.1.1 ^^ g i.1.1)
  obtain ⟨p,hp,hd⟩ := h
  refine ⟨translate δ p,?_,by rw [(translate_spec δ (fun _ => false) p).2]; exact hd⟩
  intro t a ha; rw [(translate_spec ..).1]; apply hp
  obtain ⟨r,hr,he,c,hc⟩ := (records ..).mp ha
  refine (records ..).mpr ⟨r,hr,he,c,fun i hi => ?_⟩
  simp only [Plan.parity,δ,Bool.false_and,Bool.true_and,Bool.xor_false]
  rw [← Bool.xor_assoc,show (t (i,false) ^^ t (i,true)) = _ from hc i hi]
  cases f i.1 <;> cases g i.1 <;> cases hit r i.1 <;> rfl

variable {n : Nat}

def nodes (n : Nat) : List (Node n) := [false,true].flatMap fun b =>
  (List.finRange n).flatMap fun i => (List.finRange 3).map fun j => (b,i,j)

noncomputable def edges (G : Fin n → Fin n → Prop) := by
  classical
  exact (nodes n).flatMap fun x => ((nodes n).filter fun y => decide (gadget G x y)).map (x,·)

theorem edge_spec (G : Fin n → Fin n → Prop) (x y : Node n) : (x,y) ∈ edges G ↔ gadget G x y := by
  classical
  have all (u : Node n) : u ∈ nodes n := by
    refine List.mem_flatMap.mpr ⟨u.1,by cases u.1 <;> decide,List.mem_flatMap.mpr
      ⟨u.2.1,List.mem_finRange _,List.mem_map.mpr ⟨u.2.2,List.mem_finRange _,rfl⟩⟩⟩
  simp [edges,List.mem_flatMap,all]

/-- Reduction directly to a bounded hidden-state camera and an incomplete
prediction contract. The learner may make arbitrary raw adaptive requests. -/
theorem reduction (G : Fin n → Fin n → Prop) (offsets : Node n → Bool) :
    Paintable G ↔ ∃ p, (study (edges G) offsets).Correct (study (edges G) offsets).bank.length p ∧
      p.depth ≤ 12*n+4 := by
  have plainCase : Paintable G ↔ ∃ p, (plain (edges G)).Correct (plain (edges G)).bank.length p ∧
      p.depth ≤ 12*n+4 := by
    rw [Chromatic.reduction]
    simp only [Study.Correct,Solves,equivalence _ _ (edge_spec G)]
  exact plainCase.trans ⟨transfer _ _ _ _,transfer _ _ _ _⟩

end ELK.Grounding.Network
