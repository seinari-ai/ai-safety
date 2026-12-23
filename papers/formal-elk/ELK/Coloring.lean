import ELK.Prices

/-! A finite shortage of panels can encode graph coloring. One panel may
corrupt arbitrarily many cells. Null world: every ideal comparison is zero.
An alternative flips exactly the endpoints of some edge. Individual raw
readings are free subject to the parity constraint in good panels. -/
namespace ELK.Chromatic
open Panels
abbrev Color := Fin 3
abbrev Cell (Q : Type) := Q × Color
abbrev Raw (Q : Type) := Cell Q × Bool
variable {Q : Type} (E : Q → Q → Prop)

def Fits (t : Cell Q → Bool) (z : Bool) : Prop :=
  ∃ (v : Q → Bool) (bad : Color),
    (if z then ∃ x y, E x y ∧ ∀ i, v i = true ↔ i = x ∨ i = y else ∀ i, v i = false) ∧
    ∀ i : Cell Q, i.2 ≠ bad → t i = v i.1

def Solves (p : Plan (Raw Q)) := ∀ t z, Fits E (Plan.parity t) z → p.run t = z

def Cover (l : List (Cell Q)) :=
  ∀ x y, E x y → ∀ c : Color, ∃ i ∈ l, i.2 ≠ c ∧ (i.1 = x ∨ i.1 = y)

/-- A raw decision tree yields a two-panel cover after reserving one last
comparison. This reservation applies even when the offending alternative
differs from the clean tape in many different cells of its bad panel. -/
theorem necessary [DecidableEq Q] (p : Plan (Raw Q)) (hp : Solves E p) (k : Nat)
    (hb : p.depth < 2*(k+2)) : ∃ l : List (Cell Q), l.length ≤ k ∧ Cover E l := by
  let a := Plan.compress (fun _ => .fresh) p
  have spec (t : Cell Q → Bool) : (∀ z, Fits E t z → a.run t = z) ∧ (a.trace t).length ≤ k+1 := by
    obtain ⟨v,hv,_,hr,hl⟩ := Plan.compress_spec p t (fun _ => .fresh) [] (fun _ => trivial)
    change p.run v = a.run t at hr
    change 2 * (a.trace t).length ≤ (p.trace v).length + 0 at hl
    have := p.trace_le v
    exact ⟨fun z hz => hr.symm.trans (hp v z (by rwa [hv])), by omega⟩
  let t := fun _ : Cell Q => false
  let l := (a.trace t).take k
  refine ⟨l,by simp [l]; omega, ?_⟩
  intro x y hxy c
  apply Classical.byContradiction; intro hn
  let v := fun i => decide (i = x ∨ i = y)
  let u := fun i : Cell Q => if i.2 = c then false else v i.1
  have hu : Fits E u true := ⟨v,c,⟨x,y,hxy,by simp [v]⟩,fun i hi => by simp [u,hi]⟩
  have eq : ∀ i ∈ l, t i = u i := by
    intro i hi; by_cases hc : i.2 = c
    · simp [u,t,hc]
    · have he : ¬(i.1 = x ∨ i.1 = y) := fun e => hn ⟨i,hi,hc,e⟩
      simpa [t,u,hc,v] using he
  obtain ⟨s,_,_,_,hd⟩ := a.delay t u k 1 eq (by
    intro s l' hl hs
    have h0 : Fits E s false := by
      cases l' with
      | nil => exact ⟨fun _ => false,0,fun _ => rfl,fun i _ => hs i (by simp)⟩
      | cons j js =>
        have he : js = [] := by simpa using hl
        subst js
        exact ⟨fun _ => false,j.2,fun _ => rfl,fun i hi => hs i (by
          simp only [List.mem_singleton]; exact fun e => hi (congrArg Prod.snd e))⟩
    rw [(spec s).1 _ h0,(spec u).1 _ hu]; decide)
  exact Nat.not_lt_of_ge (spec s).2 hd

private def confirm (i : Cell Q) : Plan (Cell Q) :=
  .ask (i.1,i.2+1) fun a => .ask (i.1,i.2+2) fun b => .answer (a || b)

/-- If all positives are in one panel, any alternative forces that panel to
be honest: by coverage another panel would have to be the bad one. Test the
first positive against both other panels. -/
private def finish (l : List (Cell Q)) (t : Cell Q → Bool) : Plan (Cell Q) :=
  match l.find? t with
  | none => .answer false
  | some i => if l.any (fun j => t j && j.2 != i.2) then .answer true else confirm i

private theorem finish_spec (l : List (Cell Q)) (hc : Cover E l) (a t : Cell Q → Bool)
    (ha : ∀ i ∈ l, a i = t i) (z : Bool) (hz : Fits E t z) : (finish l a).run t = z := by
  obtain ⟨v,c,hv,ht⟩ := hz
  have pos (e : z = true) : ∃ i ∈ l, i.2 ≠ c ∧ a i = true := by
    rw [e] at hv
    obtain ⟨x,y,hxy,he⟩ := hv
    obtain ⟨i,hi,hc',h⟩ := hc x y hxy c
    exact ⟨i,hi,hc',by rw [ha i hi,ht i hc']; exact (he _).mpr h⟩
  have neg (e : z = false) (i) (hi : i ∈ l) (h : a i = true) : i.2 = c := by
    rw [e] at hv; by_cases h' : i.2 = c
    · exact h'
    · rw [ha i hi,ht i h',show v i.1 = false from hv _] at h; contradiction
  unfold finish
  cases h : l.find? a with
  | none =>
    cases z with
    | false => rfl
    | true => obtain ⟨i,hi,_,he⟩ := pos rfl; exact (List.find?_eq_none.mp h i hi he).elim
  | some i =>
    have hi := List.mem_of_find?_eq_some h
    have ei := List.find?_some h
    by_cases hm : l.any (fun j => a j && j.2 != i.2) = true
    · simp only [if_pos hm,Plan.run]
      obtain ⟨j,hj,ej⟩ := List.any_eq_true.mp hm
      simp only [Bool.and_eq_true,bne_iff_ne] at ej
      cases z with
      | true => rfl
      | false => exact (ej.2 ((neg rfl j hj ej.1).trans (neg rfl i hi ei).symm)).elim
    · simp only [if_neg hm,confirm,Plan.run]
      have diff (b : Color) : b+1 ≠ b ∧ b+2 ≠ b ∧ b+1 ≠ b+2 := by revert b; decide
      cases z with
      | false =>
        have e := neg rfl i hi ei
        rw [ht _ (by rw [← e]; exact (diff _).1), ht (i.1,i.2+2) (by rw [← e]; exact (diff _).2.1)]
        simp [show v i.1 = false from hv i.1]
      | true =>
        obtain ⟨j,hj,hj',ej⟩ := pos rfl
        have ne : i.2 ≠ c := by
          intro h'; apply hm; exact List.any_eq_true.mpr ⟨j,hj,by simp [ej,h',hj']⟩
        rw [ha i hi,ht i ne] at ei
        rw [Bool.or_eq_true]
        by_cases e : i.2+1 = c
        · exact .inr ((ht _ (by rw [← e]; exact (diff _).2.2.symm)).trans ei)
        · exact .inl ((ht _ e).trans ei)

variable [DecidableEq Q]
private def survey (l : List (Cell Q)) : List (Cell Q) → (Cell Q → Bool) → Plan (Cell Q)
  | [], a => finish l a
  | i :: is, a => .ask i fun z => survey l is (fun j => if j = i then z else a j)

private theorem survey_spec (l : List (Cell Q)) (hc : Cover E l) (t : Cell Q → Bool)
    (z : Bool) (hz : Fits E t z) (xs : List (Cell Q)) (a : Cell Q → Bool)
    (ha : ∀ i ∈ l, i ∉ xs → a i = t i) : (survey l xs a).run t = z := by
  induction xs generalizing a with
  | nil => exact finish_spec E l hc a t (fun i hi => ha i hi (by simp)) z hz
  | cons i is ih =>
    rw [survey,Plan.run]; apply ih
    intro j hj hn; by_cases e : j = i
    · simp [e]
    · simp [e, ha j hj (by simp [e,hn])]

private theorem survey_depth (l xs : List (Cell Q)) (a : Cell Q → Bool) :
    (survey l xs a).depth ≤ xs.length + 2 := by
  induction xs generalizing a with
  | nil => unfold survey finish; split <;> (try split) <;> simp [confirm,Plan.depth]
  | cons i is ih =>
    rw [survey,Plan.depth,List.length_cons]
    have h (b : Bool) := ih (fun j => if j = i then b else a j)
    have := h true; have := h false; omega

theorem sufficient (l : List (Cell Q)) (hc : Cover E l) :
    ∃ p, Solves E p ∧ p.depth ≤ 2*(l.length+2) := by
  refine ⟨(survey l l (fun _ => false)).expand,?_,?_⟩
  · intro t z hz; rw [(Plan.expand_spec ..).1]
    exact survey_spec E _ hc _ _ hz _ _ (fun _ hi hn => (hn hi).elim)
  · rw [Plan.expand_depth]; exact Nat.mul_le_mul_left _ (survey_depth ..)


/-! Reduction. Attach two private neighbors forming a triangle at every
original vertex, then take two disjoint copies. Each triangle costs at least
three cells. At equality each tag is queried once and gives a proper color. -/


variable {n : Nat}
abbrev Node (n : Nat) := Bool × Fin n × Color

def gadget (G : Fin n → Fin n → Prop) (x y : Node n) : Prop :=
  x.1 = y.1 ∧ ((x.2.1 = y.2.1 ∧ x.2.2 ≠ y.2.2) ∨
    (x.2.2 = 0 ∧ y.2.2 = 0 ∧ G x.2.1 y.2.1))

def Paintable (G : Fin n → Fin n → Prop) := ∃ c : Fin n → Color, ∀ x y, G x y → c x ≠ c y

private def triangle (l : List (Cell (Node n))) (s : Bool) (v : Fin n) :=
  part (fun i => i.1.2.1) (part (fun i => i.1.1) l s) v
private def tags (l : List (Cell (Node n))) (a : Color) := part (fun i => i.1.2.2) l a

private theorem triangles (G : Fin n → Fin n → Prop) (l : List (Cell (Node n)))
    (hc : Cover (gadget G) l) (s : Bool) (v : Fin n) :
    3 ≤ (triangle l s v).length ∧ ((triangle l s v).length ≤ 3 →
      ∀ a, (tags (triangle l s v) a).length = 1) := by
  let t := triangle l s v
  have edge (a b : Color) (ne : a ≠ b) (c : Color) :
      ∃ i, (i ∈ tags t a ∨ i ∈ tags t b) ∧ i.2 ≠ c := by
    obtain ⟨i,hi,he,h⟩ := hc (s,v,a) (s,v,b) ⟨rfl,.inl ⟨rfl,ne⟩⟩ c
    refine ⟨i,?_,he⟩
    simp only [tags,t,triangle,mem_part]
    rcases h with h|h <;> simp [h,hi]
  by_cases pos : ∀ a, 1 ≤ (tags t a).length
  · obtain ⟨hl,hu⟩ := sizes (fun i : Cell (Node n) => i.1.2.2) t (List.finRange 3) 1 (List.nodup_finRange _)
      (fun a _ => pos a)
    rw [List.length_finRange] at hl hu
    exact ⟨hl,fun h a => hu h a (List.mem_finRange _)⟩
  · obtain ⟨a,ha⟩ := Classical.not_forall.mp pos
    have empty : tags t a = [] := List.length_eq_zero_iff.mp (by omega)
    have two (b : Color) (ne : b ≠ a) : 2 ≤ (tags t b).length := by
      have hit (c) : ∃ i ∈ tags t b, i.2 ≠ c := by
        obtain ⟨i,hi,he⟩ := edge b a ne c
        exact ⟨i,hi.resolve_right (by simp [empty]),he⟩
      cases h : tags t b with
      | nil => obtain ⟨i,hi,_⟩ := hit 0; simp [h] at hi
      | cons j js =>
        obtain ⟨i,hi,he⟩ := hit j.2
        have hn : js ≠ [] := by intro e; simp [h,e] at hi; exact he (hi ▸ rfl)
        simp; have : js.length ≠ 0 := by simpa using hn
        omega
    have dis : a+1 ≠ a ∧ a+2 ≠ a ∧ a+1 ≠ a+2 := (by decide : ∀ a : Color, a+1 ≠ a ∧ a+2 ≠ a ∧ a+1 ≠ a+2) a
    have hs := (sizes (fun i : Cell (Node n) => i.1.2.2) t [a+1,a+2] 2 (by simp [dis.2.2]) (by
      intro b hb; simp at hb; rcases hb with rfl|rfl
      · exact two _ dis.1
      · exact two _ dis.2.1)).1
    have ht : 4 ≤ (triangle l s v).length := hs
    exact ⟨by omega,fun h => by omega⟩

private theorem extract (G : Fin n → Fin n → Prop) (l : List (Cell (Node n)))
    (hc : Cover (gadget G) l) (s : Bool) (h : (part (fun i : Cell (Node n) => i.1.1) l s).length ≤ n*3) :
    Paintable G := by
  have he := (sizes (fun i : Cell (Node n) => i.1.2.1) (part (fun i : Cell (Node n) => i.1.1) l s) (List.finRange n) 3
    (List.nodup_finRange _) (fun v _ => (triangles G l hc s v).1)).2
  rw [List.length_finRange] at he
  have unique (v) := List.length_eq_one_iff.mp
    ((triangles G l hc s v).2 (Nat.le_of_eq (he h v (List.mem_finRange v))) 0)
  let c (v) := (Classical.choose (unique v)).2
  have at_v (v) (i : Cell (Node n)) (hi : i ∈ l) (e : i.1 = (s,v,0)) : i.2 = c v := by
    have hm : i ∈ tags (triangle l s v) 0 := by simp [tags,triangle,mem_part,hi,e]
    rw [Classical.choose_spec (unique v), List.mem_singleton] at hm
    exact congrArg Prod.snd hm
  refine ⟨c,?_⟩
  intro x y hxy eq
  obtain ⟨i,hi,hn,hv⟩ := hc (s,x,0) (s,y,0) ⟨rfl,.inr ⟨rfl,rfl,hxy⟩⟩ (c x)
  exact hn (hv.elim (at_v x i hi) (fun e => (at_v y i hi e).trans eq.symm))

private theorem build_cover (G : Fin n → Fin n → Prop) (h : Paintable G) :
    ∃ l, Cover (gadget G) l ∧ l.length = 6*n := by
  obtain ⟨c,hc⟩ := h
  let color (i : Node n) := c i.2.1 + i.2.2
  have good (x y) (hxy : gadget G x y) : color x ≠ color y := by
    rcases hxy.2 with ⟨h1,h2⟩ | ⟨h1,h2,h3⟩
    · unfold color; rw [h1]
      exact (by decide : ∀ a b d : Color, b ≠ d → a+b ≠ a+d) _ _ _ h2
    · unfold color; rw [h1,h2]
      exact (by decide : ∀ a b : Color, a ≠ b → a+0 ≠ b+0) _ _ (hc _ _ h3)
  let half (b : Bool) := (List.finRange n).flatMap fun v => (List.finRange 3).map
    fun a => ((b,v,a),color (b,v,a))
  have len (b) : (half b).length = n*3 := by
    suffices ∀ vs : List (Fin n), (vs.flatMap fun v => (List.finRange 3).map
        fun a => ((b,v,a),color (b,v,a))).length = vs.length * 3 by simpa [half] using this (List.finRange n)
    intro vs; induction vs with
    | nil => rfl
    | cons v vs ih => simp only [List.flatMap_cons,List.length_append,List.length_map,
        List.length_finRange,List.length_cons,ih];omega
  have mem (x : Node n) : (x,color x) ∈ half false ++ half true := by
    have hmem : (x,color x) ∈ half x.1 := List.mem_flatMap.mpr
      ⟨x.2.1,List.mem_finRange _, List.mem_map.mpr ⟨x.2.2,List.mem_finRange _,rfl⟩⟩
    rw [List.mem_append];cases e : x.1 <;> rw [e] at hmem
    · exact .inl hmem
    · exact .inr hmem
  refine ⟨_,?_,show (half false ++ half true).length = 6*n by rw [List.length_append,len,len];omega⟩
  intro x y hxy j
  by_cases e : color x = j
  · exact ⟨_,mem y,fun eq => good x y hxy (e.trans eq.symm),.inr rfl⟩
  · exact ⟨_,mem x,e,.inl rfl⟩

/-- Linear-size reduction from three-colorability. Exact worst-case depth,
including arbitrary interleaving and repeats of uncalibrated endpoints. -/
theorem reduction (G : Fin n → Fin n → Prop) : Paintable G ↔
    ∃ p, Solves (gadget G) p ∧ p.depth ≤ 12*n+4 := by
  constructor
  · intro h
    obtain ⟨l,hc,hl⟩ := build_cover G h
    obtain ⟨p,hp,hb⟩ := sufficient _ _ hc
    exact ⟨p,hp,by omega⟩
  · rintro ⟨p,hp,hb⟩
    obtain ⟨l,hl,hc⟩ := necessary _ p hp (6*n+1) (by omega)
    let key := fun i : Cell (Node n) => i.1.1
    by_cases h : (part key l true).length ≤ n*3
    · exact extract G l hc true h
    · have split : (part key l true).length + (part key l false).length = l.length := by
        clear hl hc h
        induction l with
        | nil => rfl
        | cons i l ih => cases e : key i <;> simp [part,e] at ih ⊢ <;> omega
      exact extract G l hc false (show (part key l false).length ≤ n*3 by omega)

end ELK.Chromatic
