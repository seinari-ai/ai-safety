import Sequential.Finite
import Sequential.Bandit

/-!
# Address and value: an exponential benefit from choosing queries on the fly

The task returns the address and the bit stored there. Arbitrary widths,
conditional losses and links are allowed. Fixed queries cost h + 2^h total
coordinates; adaptive queries cost h + 1. Each upper bound uses unit widths.
-/

noncomputable section
open ConvexReports Set Sequential.Bandit
open scoped Classical
namespace Sequential

variable {Q I Y A : Type} {P : Q → I → Vector Y} {ss : List (Slot Q)} {Γ : I → Set A}

def pinned (ss : List (Slot Q)) := ∀ s ∈ ss, ∀ q ∈ s.menu, ∀ r ∈ s.menu, q = r

/-- At a given environment, the positive-width queries certify the output. -/
theorem Tree.certificate (h : Tree P ss Γ) (i : I) :
    ∃ r, Picks ss r ∧ ∃ a, ∀ j, (∀ q ∈ r, P q i = P q j) → a ∈ Γ j := by
  induction ss generalizing Γ with
  | nil =>
    obtain ⟨a,ha⟩ := h
    exact ⟨∅,.nil,a,fun j _ => ha j⟩
  | cons s ss ih =>
    obtain ⟨q,hq,hk⟩ := h
    obtain ⟨r,hr,a,ha⟩ := ih (hk i)
    refine ⟨_,.step hq hr,a,fun j hj => ?_⟩
    unfold seen at hj
    split at hj
    · exact ha j hj (.inl ‹s.width = 0›)
    exact ha j (fun z hz => hj z (Finset.mem_insert_of_mem hz))
      (.inr (hj q (Finset.mem_insert_self ..)))

theorem pinned.unique {r t : Finset Q} (hp : pinned ss) (h : Picks ss r) (k : Picks ss t) : r = t := by
  induction h generalizing t with
  | nil => cases k; rfl
  | @step s ss r q hq hr ih =>
    cases k with
    | @step _ _ u z hz hu =>
      rw [hp s (List.mem_cons_self ..) q hq z hz,ih
        (fun a ha => hp a (List.mem_cons_of_mem _ ha)) hu]

abbrev one (q : Q) : Slot Q := ⟨1,{q}⟩

def focus (P : Q → I → Vector Y) (l : List Q) (i : I) (Γ : I → Set A) : I → Set A :=
  fun j => {a | (∀ q ∈ l, P q i = P q j) → a ∈ Γ j}

/-- Read a list of queries before adapting to their joint law. Mixed replies
that occur for no environment impose no correctness constraint. -/
theorem first_read [Nonempty I] (l : List Q) (f : Q → Slot Q)
    (hf : ∀ q, q ∈ (f q).menu ∧ (f q).width ≠ 0)
    (h : ∀ i, Tree P ss (focus P l i Γ)) : Tree P (l.map f ++ ss) Γ := by
  induction l generalizing Γ with
  | nil => exact (h (Classical.arbitrary I)).mono fun _ _ ha => ha (by simp)
  | cons q l ih =>
    refine ⟨q,(hf q).1,fun i => ih ?_⟩
    intro j
    by_cases he : ∃ k, P q i = P q k ∧ ∀ r ∈ l, P r j = P r k
    · obtain ⟨k,h₁,h₂⟩ := he
      refine (h k).mono fun u _ hu hl hq => hu ?_
      intro r hr
      rcases List.mem_cons.mp hr with rfl|hr
      · exact h₁.symm.trans (hq.resolve_left (hf _).2)
      exact (h₂ r hr).symm.trans (hl r hr)
    · exact (h i).mono fun u _ _ hl hq => False.elim (he ⟨u,hq.resolve_left (hf _).2,hl⟩)

namespace Address

abbrev Index (B : Type) := B ⊕ (B → Bool)
abbrev Input (B : Type) := Index B → Bool
abbrev Output (B : Type) := (B → Bool) × Bool

variable {B : Type}

def addr (x : Input B) (b : B) := x (.inl b)

def value (x : Input B) : Output B := (addr x,x (.inr (addr x)))

def answer (x : Input B) : Set (Output B) := {value x}

def law (q : Index B) (x : Input B) (b : Bool) : ℝ := if x q = b then 1 else 0

theorem mass : FixedMass (law (B := B)) := by
  refine fun q => ⟨1,one_pos,fun x => ?_⟩
  cases h : x q <;> simp [law,h]

theorem read_eq {q : Index B} {x y : Input B} : law q x = law q y ↔ x q = y q := by
  constructor
  · intro h
    by_contra hn
    have hh := congrFun h (y q)
    simp [law,hn] at hh
  · intro h; ext b; simp [law,h]

variable [Fintype B] {ss : List (Slot (Index B))}

def required (x : Input B) : Finset (Index B) := insert (.inr (addr x))
  (Finset.univ.image Sum.inl)

theorem required_size (x : Input B) : (required x).card = Fintype.card B + 1 := by
  rw [required,Finset.card_insert_of_notMem (by simp),
    Finset.card_image_of_injective _ Sum.inl_injective,Finset.card_univ]

theorem needs (h : Tree law ss answer) (x : Input B) :
    ∃ r, Picks ss r ∧ required x ⊆ r := by
  obtain ⟨r,hr,a,ha⟩ := h.certificate x
  have hv : a = value x := ha x (by simp)
  refine ⟨r,hr,fun q hq => ?_⟩
  by_contra hn
  let y := Function.update x q (!x q)
  have he : value x = value y := hv.symm.trans (ha y fun t ht => read_eq.mpr
    (Function.update_of_ne (show t ≠ q by rintro rfl; contradiction) _ _).symm)
  have hd : addr x = addr y := congrArg Prod.fst he
  have hb : x q = y q := by
    rcases Finset.mem_insert.mp hq with hq|hq
    · have ht : x (.inr (addr x)) = y (.inr (addr y)) := congrArg Prod.snd he
      rw [← hd] at ht
      rwa [hq]
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hq
    rw [← hb]; exact congrFun hd b
  simpa [y] using hb.symm

theorem adaptive_lower (h : Tree law ss answer) : Fintype.card B + 1 ≤ total ss := by
  obtain ⟨_,hr,hc⟩ := needs h (fun _ => false)
  exact (required_size _).symm.le.trans ((Finset.card_le_card hc).trans hr.size.2)

theorem fixed_lower (hp : pinned ss) (h : Tree law ss answer) :
    Fintype.card B + 2 ^ Fintype.card B ≤ total ss := by
  obtain ⟨r,hr,hc⟩ := needs h (fun _ => false)
  have he : r = Finset.univ := by
    refine Finset.eq_univ_of_forall ?_
    rintro (b|f)
    · exact hc (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ b)))
    let x : Input B := Sum.elim f (fun _ => false)
    obtain ⟨s,hs,ht⟩ := needs h x
    rw [hp.unique hr hs]
    exact ht (Finset.mem_insert_self ..)
  simpa [he,Index,Fintype.card_fun] using hr.size.2

abbrev headList (B : Type) [Fintype B] : List (Index B) := Finset.univ.toList.map Sum.inl

theorem adaptive_upper : Tree law (List.replicate (Fintype.card B + 1) (free (Index B))) answer := by
  have he : (headList B).map (fun _ => free (Index B)) ++ [free (Index B)] =
      List.replicate (Fintype.card B + 1) (free (Index B)) := by
    rw [List.map_const',List.replicate_add]; simp [headList]
  rw [← he]
  refine first_read _ (fun _ => free (Index B)) (fun q => ⟨mem_univ _,one_ne_zero⟩) ?_
  intro x
  let q : Index B := .inr (addr x)
  refine ⟨q,mem_univ _,fun y => ⟨(addr x,y q),fun z he h => ?_⟩⟩
  have hd : addr x = addr z := funext fun b => read_eq.mp (h (.inl b) (by simp [headList]))
  have ht := read_eq.mp (he.resolve_left one_ne_zero)
  change (addr x,y q) = value z
  rw [ht]; simp [q,hd,value]

theorem fixed_upper : ∃ ss : List (Slot (Index B)), pinned ss ∧
    total ss = Fintype.card B + 2 ^ Fintype.card B ∧ Tree law ss answer := by
  let l := (Finset.univ : Finset (Index B)).toList
  refine ⟨l.map one,?_,?_,?_⟩
  · intro s hs
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hs
    exact fun _ ha _ hb => (show _ = q from ha).trans (show _ = q from hb).symm
  · simp [total,List.map_map,Function.comp_def,l,Index]
  · rw [← List.append_nil (l.map one)]
    refine first_read _ one (fun q => ⟨mem_singleton _,one_ne_zero⟩) fun x =>
      ⟨value x,fun y h => ?_⟩
    have he : x = y := funext fun q => read_eq.mp (h q (by simp [l]))
    exact congrArg value he

def feasible (ss : List (Slot (Index B))) := ∃ p : Plan law (Output B) ss, p.calibrates answer

theorem totals (B : Type) [Fintype B] :
    IsLeast {d | ∃ ss : List (Slot (Index B)), total ss = d ∧ feasible ss} (Fintype.card B+1) ∧
    IsLeast {d | ∃ ss : List (Slot (Index B)), pinned ss ∧ total ss = d ∧ feasible ss}
      (Fintype.card B + 2 ^ Fintype.card B) := by
  obtain ⟨ss,hp,ht,hh⟩ := fixed_upper (B := B)
  refine ⟨⟨⟨_,?_,(finite_iff mass).mpr (adaptive_upper (B := B))⟩,?_⟩,
    ⟨⟨_,hp,ht,(finite_iff mass).mpr hh⟩,?_⟩⟩
  · simp [total,free]
  · rintro _ ⟨s,rfl,h⟩; exact adaptive_lower ((finite_iff mass).mp h)
  · rintro _ ⟨s,hs,rfl,h⟩; exact fixed_lower hs ((finite_iff mass).mp h)

end Address
end Sequential
