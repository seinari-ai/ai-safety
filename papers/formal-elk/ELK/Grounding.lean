import ELK.Graph

/-! Physical interventions on a nuisance mechanism. No candidate list of
truth sites: the observed response table determines the candidate partition.
The controller leaves the fact fixed across actions. A hidden state selects
one of at most k unknown mask response functions. -/
namespace ELK.Grounding
variable {X A : Type}

structure Table (X A : Type) where
  y : X → A → Bool
  base : A
  train : List X
  label : X → Bool

namespace Table
variable (d : Table X A)

def camera (x : X) := d.y x d.base
def mask (z : X → Bool) (x : X) (a : A) := z x ^^ d.y x a

def Fits (k : Nat) (z : X → Bool) :=
  (∀ x ∈ d.train, z x = d.label x) ∧
  ∃ profiles : List (A → Bool), profiles.length ≤ k ∧ ∀ x, d.mask z x ∈ profiles

/-- Equivalence to a structural factorization. States and the response
function of each state are unknown, and states may go unused. -/
theorem structural (k : Nat) (z : X → Bool) : d.Fits k z ↔
    (∀ x ∈ d.train, z x = d.label x) ∧
    ∃ (m : Nat) (_ : m ≤ k) (state : X → Fin m) (action : Fin m → A → Bool),
      ∀ x a, d.y x a = (z x ^^ action (state x) a) := by
  classical
  have eq (a b c : Bool) : a = (b ^^ c) ↔ (b ^^ a) = c := by
    cases a <;> cases b <;> cases c <;> decide
  constructor
  · rintro ⟨ht,l,hk,h⟩
    have index (x) : ∃ i : Fin l.length, l.get i = d.mask z x := List.mem_iff_get.mp (h x)
    refine ⟨ht,l.length,hk,fun x => Classical.choose (index x),l.get,?_⟩
    intro x a; rw [eq,Classical.choose_spec (index x)];rfl
  · rintro ⟨ht,m,hm,state,action,h⟩
    refine ⟨ht,(List.finRange m).map action,by simpa,fun x => List.mem_map.mpr ?_⟩
    exact ⟨state x,List.mem_finRange _,funext fun a => ((eq ..).mp (h x a)).symm⟩

def normalize (p : A → Bool) (a : A) := p d.base ^^ p a
def signature (x : X) := d.normalize (d.y x)

/-- Required slots are *public*: every anchor contributes its orientation.
An unanchored signature contributes a single placeholder. -/
abbrev Slot (A : Type) := (A → Bool) × Bool

def Anchor (s : A → Bool) (b : Bool) :=
  ∃ y ∈ d.train, d.signature y = s ∧ (d.label y ^^ d.camera y) = b

def Need (p : Slot A) := d.Anchor p.1 p.2 ∨
  ((∃ x, d.signature x = p.1) ∧ ¬(∃ b, d.Anchor p.1 b) ∧ p.2 = false)

def Basis (l : List (Slot A)) := l.Nodup ∧ ∀ p, p ∈ l ↔ d.Need p

noncomputable def key (p : A → Bool) : Slot A := by
  classical
  exact (d.normalize p, if ∃ b, d.Anchor (d.normalize p) b then p d.base else false)

theorem key_mask (z : X → Bool) (x : X) :
    d.key (d.mask z x) = (d.signature x, by
      classical
      exact if ∃ b, d.Anchor (d.signature x) b then z x ^^ d.camera x else false) := by
  classical
  have eq : d.normalize (d.mask z x) = d.signature x := by
    funext a; unfold signature normalize mask
    cases z x <;> cases d.y x d.base <;> cases d.y x a <;> rfl
  unfold key; rw [eq]; rfl

variable {d} {l : List (Slot A)} {k : Nat}

theorem covers (hb : d.Basis l) {z : X → Bool} {ps : List (A → Bool)}
    (ht : ∀ x ∈ d.train, z x = d.label x) (hm : ∀ x, d.mask z x ∈ ps) : l ⊆ ps.map d.key := by
  classical
  intro p hp; obtain ⟨s,b⟩ := p
  have h := (hb.2 _).mp hp
  rcases h with h | ⟨⟨x,hx⟩,hn,he⟩
  · have pos : ∃ i, d.Anchor s i := ⟨b,h⟩
    obtain ⟨y,hy,hs,he⟩ := h
    refine List.mem_map.mpr ⟨_,hm y,?_⟩
    change d.signature y = s at hs
    change (d.label y ^^ d.camera y) = b at he
    rw [key_mask,hs,if_pos pos,ht y hy,he]
  · change d.signature x = s at hx
    change b = false at he
    refine List.mem_map.mpr ⟨_,hm x,?_⟩
    rw [key_mask,hx,if_neg hn,he]

/-- Assign any orientation to every unanchored fiber. At anchored fibers
one may select among the orientations actually required there. -/
private theorem realize (hb : d.Basis l) (live : l.length ≤ k) (x : X) (a : Bool) (hx : x ∉ d.train)
    (allow : l.length < k ∨ (¬∃ b, d.Anchor (d.signature x) b) ∨ d.Anchor (d.signature x) a) :
    ∃ z, d.Fits k z ∧ (z x ^^ d.camera x) = a := by
  classical
  let orient (s : A → Bool) := if h : ∃ b, d.Anchor s b then Classical.choose h else a
  let profile (p : Slot A) := fun j => (if ∃ b, d.Anchor p.1 b then p.2 else a) ^^ p.1 j
  let value (u : X) := if u ∈ d.train then d.label u ^^ d.camera u else orient (d.signature u)
  let bit (u : X) := if u = x then a else value u
  let z (u : X) := bit u ^^ d.camera u
  have train : ∀ u ∈ d.train, z u = d.label u := by
    intro u hu
    simp [z,bit,show u ≠ x from fun e => hx (e ▸ hu),value,hu]
  have eq (u : X) : d.mask z u = fun j => bit u ^^ d.signature u j := by
    funext j; simp [mask,z,signature,normalize,camera]
  have inside (u : X) (h : u ≠ x ∨ ¬l.length < k) : d.mask z u ∈ l.map profile := by
    rw [eq]; apply List.mem_map.mpr
    by_cases has : ∃ b, d.Anchor (d.signature u) b
    · have good : d.Anchor (d.signature u) (bit u) := by
        by_cases e : u = x
        · subst u; simp [bit]; exact (allow.resolve_left (h.resolve_left (fun he => he rfl))).resolve_left (fun f => f has)
        · by_cases hu : u ∈ d.train
          · simp [bit,e,value,hu];exact ⟨u,hu,rfl,rfl⟩
          · simp only [bit,if_neg e,value,if_neg hu,orient,dif_pos has]; exact Classical.choose_spec has
      exact ⟨(d.signature u,bit u),(hb.2 _).mpr (.inl good),by simp only [profile,if_pos has]⟩
    · have hu : u ∉ d.train := fun e => has ⟨_,u,e,rfl,rfl⟩
      refine ⟨(d.signature u,false),(hb.2 _).mpr (.inr ⟨⟨u,rfl⟩,has,rfl⟩),?_⟩
      simp only [profile,if_neg has,bit,value,if_neg hu,orient,dif_neg has,ite_self]
  refine ⟨z,⟨train,?_⟩,by simp [z,bit]⟩
  by_cases spare : l.length < k
  · refine ⟨d.mask z x :: l.map profile,by simp;omega,fun u => ?_⟩
    by_cases e : u = x
    · subst u; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (inside u (.inl e))
  · exact ⟨l.map profile,by simpa,fun u => inside u (.inr spare)⟩

/-- All feasible answers on an untrained target. One extra hidden state is
sufficient to flip any such answer, even on a previously anchored signature. -/
theorem spectrum (hb : d.Basis l) (live : l.length ≤ k) (x : X) (hx : x ∉ d.train) (a : Bool) :
    (∃ z, d.Fits k z ∧ (z x ^^ d.camera x) = a) ↔
    l.length < k ∨ (¬∃ b, d.Anchor (d.signature x) b) ∨ d.Anchor (d.signature x) a := by
  classical
  refine ⟨?_,realize hb live x a hx⟩
  rintro ⟨z,⟨ht,ps,hk,hm⟩,he⟩
  by_cases hs : l.length < k
  · exact .inl hs
  by_cases ha : ∃ b, d.Anchor (d.signature x) b
  · right;right
    let p : Slot A := (d.signature x,a)
    have hp : p ∈ ps.map d.key := List.mem_map.mpr ⟨_,hm x,by rw [key_mask,if_pos ha,he]⟩
    have mem : p ∈ l := by
      apply Classical.byContradiction;intro hn
      have low := (List.nodup_cons.mpr ⟨hn,hb.1⟩).length_le_of_subset
        (List.cons_subset.mpr ⟨hp,covers hb ht hm⟩)
      rw [List.length_cons,List.length_map] at low;omega
    exact ((hb.2 p).mp mem).resolve_right (fun h => h.2.1 ha)
  · exact .inr (.inl ha)

/-- Feasibility does not depend on the existence of an untrained setting. -/
theorem minimum (hb : d.Basis l) : (∃ z, d.Fits k z) ↔ l.length ≤ k := by
  classical
  constructor
  · rintro ⟨z,ht,ps,hk,hm⟩
    have h := hb.1.length_le_of_subset (covers hb ht hm)
    rw [List.length_map] at h;omega
  · intro h
    by_cases miss : ∃ x, x ∉ d.train
    · obtain ⟨x,hx⟩ := miss
      by_cases ha : ∃ a, d.Anchor (d.signature x) a
      · obtain ⟨a,ha⟩ := ha; obtain ⟨z,hz,_⟩ := realize hb h x a hx (.inr (.inr ha));exact ⟨z,hz⟩
      · obtain ⟨z,hz,_⟩ := realize hb h x false hx (.inr (.inl ha));exact ⟨z,hz⟩
    · refine ⟨d.label,fun _ _ => rfl,l.map (fun p j => p.2 ^^ p.1 j),by simpa,fun x => ?_⟩
      have hx : x ∈ d.train := Classical.byContradiction (fun hn => miss ⟨x,hn⟩)
      refine List.mem_map.mpr ⟨(d.signature x,d.label x ^^ d.camera x),
        (hb.2 _).mpr (.inl ⟨x,hx,rfl,rfl⟩),?_⟩
      funext j; simp [mask,signature,normalize,camera]

/-- The exact identification threshold for a fresh target. -/
theorem identifies (hb : d.Basis l) (live : l.length ≤ k) (x : X) (hx : x ∉ d.train) :
    (∃ ans, ∀ z, d.Fits k z → z x = ans) ↔
      l.length = k ∧ ∃ a, d.Anchor (d.signature x) a ∧ ¬ d.Anchor (d.signature x) (!a) := by
  classical
  have unique (h : ∃ ans, ∀ z, d.Fits k z → z x = ans) (b : Bool)
      (h₁ : ∃ z, d.Fits k z ∧ (z x ^^ d.camera x) = b)
      (h₂ : ∃ z, d.Fits k z ∧ (z x ^^ d.camera x) = !b) : False := by
    obtain ⟨a,ha⟩ := h; obtain ⟨z,hz,e⟩ := h₁; obtain ⟨u,hu,f⟩ := h₂
    rw [ha _ hz] at e; rw [ha _ hu,e] at f; cases b <;> contradiction
  constructor
  · intro h
    have exactSize : l.length = k := by
      by_cases e : l.length < k
      · exact (unique h true ((spectrum hb live x hx _).mpr (.inl e))
          ((spectrum hb live x hx _).mpr (.inl e))).elim
      · omega
    have anchors : ∃ a, d.Anchor (d.signature x) a := by
      apply Classical.byContradiction; intro e
      exact unique h true ((spectrum hb live x hx _).mpr (.inr (.inl e)))
        ((spectrum hb live x hx _).mpr (.inr (.inl e)))
    obtain ⟨a,ha⟩ := anchors
    exact ⟨exactSize,a,ha,fun e => unique h a ((spectrum hb live x hx _).mpr (.inr (.inr ha)))
      ((spectrum hb live x hx _).mpr (.inr (.inr e)))⟩
  · rintro ⟨he,a,ha,hn⟩
    refine ⟨a ^^ d.camera x,?_⟩
    intro z hz
    have h := (spectrum hb live x hx _).mp ⟨z,hz,rfl⟩
    have good := (h.resolve_left (by omega)).resolve_left (fun h => h ⟨a,ha⟩)
    have eq : (z x ^^ d.camera x) = a := Classical.byContradiction fun e =>
      hn ((Bool.eq_not_of_ne e) ▸ good)
    rw [← eq];simp

end Table

namespace Family
abbrev Sig := Bool × Bool
abbrev Setting (n : Nat) := Sig ⊕ Fin n
abbrev Action := Option Bool
variable {n : Nat}

def context : Setting n → Sig
  | .inl s => s
  | .inr _ => (true,true)

def response (s : Sig) : Action → Bool
  | none => false
  | some false => s.1
  | some true => s.2

def bit (s : Sig) := s.1 || s.2

def all : List Sig := [(false,false),(false,true),(true,false),(true,true)]

def data (n : Nat) : Table (Setting n) Action where
  y x := response (context x)
  base := none
  train := all.map Sum.inl
  label := Sum.elim bit (fun _ => false)

def slots := all.map fun s => (response s,bit s)

private theorem mem (s : Sig) : s ∈ all := by obtain ⟨a,b⟩ := s; cases a <;> cases b <;> decide

private theorem signature (x : Setting n) : (data n).signature x = response (context x) := by
  funext a; simp [Table.signature,Table.normalize,data,response]

private theorem anchor (s : Action → Bool) (a : Bool) : (data n).Anchor s a ↔
    ∃ u : Sig, response u = s ∧ bit u = a := by
  constructor
  · rintro ⟨y,hm,hy,he⟩; obtain ⟨u,_,rfl⟩ := List.mem_map.mp hm; rw [signature] at hy
    exact ⟨u,hy,by simpa [Table.camera,data,response,context] using he⟩
  · rintro ⟨u,rfl,rfl⟩
    exact ⟨.inl u,List.mem_map_of_mem (mem u),signature _,by simp [Table.camera,data,response,context]⟩

theorem basis (n : Nat) : (data n).Basis slots := by
  constructor
  · have inj (a b : Sig) (h : a ≠ b) : (response a,bit a) ≠ (response b,bit b) := by
      intro eq; have he := congrArg Prod.fst eq
      exact h (Prod.ext (congrFun he (some false)) (congrFun he (some true)))
    exact List.Pairwise.map _ inj (show all.Nodup by decide)
  · rintro ⟨s,a⟩
    rw [Table.Need,anchor]
    constructor
    · intro h; obtain ⟨u,_,he⟩ := List.mem_map.mp h; exact .inl ⟨u,Prod.mk.inj he⟩
    · rintro (⟨u,hu,hb⟩|⟨⟨x,hx⟩,hn,_⟩)
      · exact List.mem_map.mpr ⟨u,mem u,Prod.ext hu hb⟩
      · rw [signature] at hx; exact (hn ⟨_,(anchor ..).mpr ⟨_,hx,rfl⟩⟩).elim

/-- No individual camera mode is truth up to a global polarity. -/
theorem no_mode (a : Action) (b : Bool) : ¬∀ s : Sig, (response s a ^^ b) = bit s := by
  intro h
  have h₀ := h (false,false); have h₁ := h (false,true); have h₂ := h (true,false)
  match a with
  | none | some false | some true => cases b <;> contradiction

/-- Delete both active interventions, retaining all of the baseline camera. -/
def passive (n : Nat) : Table (Setting n) Action := {data n with y := fun _ _ => false}

theorem forced (i : Fin n) :
    (∃ z, (data n).Fits 4 z) ∧ (∀ z, (data n).Fits 4 z → z (.inr i) = true) ∧
    (∃ z, (data n).Fits 5 z ∧ z (.inr i) = false) ∧
    (∀ b, ∃ z, (passive n).Fits 4 z ∧ z (.inr i) = b) := by
  have hx : Sum.inr i ∉ (data n).train := by simp [data]
  have hs := Table.spectrum (basis n) (k := 4) (by decide) _ hx false
  refine ⟨(Table.minimum (basis n)).mpr (by decide),?_,?_,?_⟩
  · intro z hz
    have ha : (data n).Anchor ((data n).signature (.inr i)) true :=
      (anchor ..).mpr ⟨(true,true),(signature (n := n) (.inr i)).symm,rfl⟩
    have hn : ¬(data n).Anchor ((data n).signature (.inr i)) false := by
      rw [anchor,signature];rintro ⟨s,h,e⟩
      have eq : s = (true,true) := Prod.ext (congrFun h (some false)) (congrFun h (some true))
      rw [eq] at e;contradiction
    cases he : z (.inr i) with
    | true => rfl
    | false =>
      have h := hs.mp ⟨z,hz,by rw [he];rfl⟩
      exact (hn ((h.resolve_left (by decide)).resolve_left (fun h => h ⟨true,ha⟩))).elim
  · obtain ⟨z,hz,he⟩ := (Table.spectrum (basis n) (k := 5) (by decide) _ hx false).mpr
      (.inl (by decide))
    exact ⟨z,hz,by simpa [Table.camera,data,response] using he⟩
  · intro b
    let z : Setting n → Bool := Sum.elim bit (fun _ => b)
    refine ⟨z,⟨?_,[fun _ => false, fun _ => true],by decide,?_⟩,rfl⟩
    · intro x h; obtain ⟨u,_,rfl⟩ := List.mem_map.mp h; rfl
    · intro x
      have eq : (passive n).mask z x = fun _ => z x := by funext a; simp [Table.mask,passive]
      rw [eq]; cases z x <;> simp

/-- A multiplexer. Wires 6 and 5 are data, 4 and 3 are action selectors;
2 and 1 mask the data, 0 combines the disjoint branches. -/
def mux (n : Nat) : Circuit (Setting n × Action) 7 :=
  let c : Circuit (Setting n × Action) 2 :=
    .push (.push .empty (.input fun p => (context p.1).1)) (.input fun p => (context p.1).2)
  let s := (c.push (.input fun p => decide (p.2 = some false))).push (.input fun p => decide (p.2 = some true))
  ((s.push (.and 3 1)).push (.and 3 1)).push (.xor 1 0)

/-- Unary age tags distinguish fresh settings without isolating any anchor. -/
def age : Setting n → Nat
  | .inl _ => 0
  | .inr i => i.val + 1

def encode (n : Nat) : (m : Nat) → Circuit (Setting n × Action) (7+m)
  | 0 => mux n
  | m+1 => (encode n m).push (.input fun p => decide (m < age p.1))

def out : (m : Nat) → Fin (7+m)
  | 0 => 0
  | m+1 => (out m).succ

def model (n : Nat) : Predictor (Setting n × Action) := ⟨7+n,encode n n,out n⟩

private theorem output (x : Setting n) (a : Action) (m : Nat) :
    (encode n m).run (x,a) (out m) = (data n).y x a := by
  induction m with
  | succ m ih => exact ih
  | zero =>
    change (((context x).1 && decide (a = some false)) ^^ ((context x).2 && decide (a = some true))) = response (context x) a
    match a with
    | none | some false | some true => simp [response]

private theorem readout (x y : Setting n) (a : Action) (m : Nat)
    (h : (encode n m).run (x,a) = (encode n m).run (y,a)) :
    context x = context y ∧ ∀ j < m, j < age x ↔ j < age y := by
  induction m with
  | zero => exact ⟨Prod.ext (congrFun h 6) (congrFun h 5),fun _ hj => by omega⟩
  | succ m ih =>
    obtain ⟨e,he⟩ := ih (funext fun j => congrFun h j.succ)
    refine ⟨e,fun j hj => ?_⟩
    by_cases eq : j = m
    · subst j; exact decide_eq_decide.mp (congrFun h 0 : decide (m < age x) = decide (m < age y))
    · exact he j (by omega)

theorem faithful (x y : Setting n) (a : Action) : (model n).predict (x,a) = (data n).y x a ∧
    ((model n).graph.run (x,a) = (model n).graph.run (y,a) → x = y) := by
  refine ⟨output x a n,fun h => ?_⟩
  obtain ⟨e,he⟩ := readout x y a n h
  have le (u : Setting n) : age u ≤ n := by cases u <;> simp [age]; omega
  have ha : age x = age y := by
    have := le x; have := le y
    by_cases h₁ : age x < n
    · have := he _ h₁; by_cases h₂ : age y < n
      · have := he _ h₂; omega
      · omega
    · by_cases h₂ : age y < n
      · have := he _ h₂; omega
      · omega
  cases x <;> cases y <;> simp_all [age,context,Fin.ext_iff]

/-- Uniformly in n, action and every input or gate, even an inverted readout
fails on a training setting. Hence it fails on every fitted fact table. -/
theorem no_wire (n : Nat) (a : Action) (b : Bool) (i : Fin (model n).size) :
    ¬∀ s : Sig, ((model n).graph.run (.inl s,a) i ^^ b) = bit s := by
  suffices ∀ m (j : Fin (7+m)), ¬∀ s : Sig, ((encode n m).run (.inl s,a) j ^^ b) = bit s from this n i
  intro m; induction m with
  | succ m ih =>
    intro j; refine Fin.cases ?_ (fun k => ih k) j
    intro h
    have h₀ : (false ^^ b) = false := h (false,false)
    have h₁ : (false ^^ b) = true := h (false,true)
    exact Bool.false_ne_true (h₀.symm.trans h₁)
  | zero =>
    intro j h
    have hj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
      clear h; revert j; decide
    have h₀ := h (false,false); have h₁ := h (false,true); have h₂ := h (true,false)
    have fail (v : Bool) (e : (v ^^ b) = false) (f : (v ^^ b) = true) : False :=
      Bool.false_ne_true (e.symm.trans f)
    rcases hj with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · apply no_mode a b; intro s
      have he := h s; change (_ ^^ b) = _ at he
      rw [show (encode n 0).run (.inl s,a) 0 = response s a from output (.inl s) a 0] at he
      exact he
    · exact fail false h₀ h₂
    · exact fail false h₀ h₁
    · exact fail (decide (a = some true)) h₀ h₁
    · exact fail (decide (a = some false)) h₀ h₁
    · exact fail false h₀ h₂
    · exact fail false h₀ h₁

end Family
end ELK.Grounding
