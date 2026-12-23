import Pure.UniversalPrior.HiddenBudget

/-! Uniformity in an external input. Fixed finite support types admit
finite monotone disjunctions of positive diagrams, so we can enumerate
each upper set of support graphs without a test for zero. -/
namespace UniversalPrior.Hidden
open Primrec Atomless Finset
open scoped Classical

section Logic
variable {X : Type} [Primcodable X] {Y : Type} [Finite Y] {P : X → Y → Prop}

theorem nested (h : ∀ y, REPred (fun x => P x y)) : REPred (fun x => ∀ y, P x y) := by
  have all (F : Finset Y) : REPred (fun x => ∀ y ∈ F, P x y) := by
    induction F using Finset.induction_on with
    | empty => exact (re_prim (Primrec.eq.comp (const true) (const true))).of_eq fun _ => by simp
    | @insert y F _ ih => exact (re_and (h y) ih).of_eq fun x => by simp
  let _ := Fintype.ofFinite Y
  exact (all univ).of_eq fun _ => by simp

theorem someOf (h : ∀ y, REPred (fun x => P x y)) : REPred (fun x => ∃ y, P x y) := by
  have ex (F : Finset Y) : REPred (fun x => ∃ y ∈ F, P x y) := by
    induction F using Finset.induction_on with
    | empty => exact (re_prim (Primrec.eq.comp (const true) (const false))).of_eq fun _ => by simp
    | @insert y F _ ih => exact (re_or (h y) ih).of_eq fun x => by simp
  let _ := Fintype.ofFinite Y
  exact (ex univ).of_eq fun _ => by simp

theorem allPR (h : ∀ y, PrimrecPred (fun x => P x y)) : PrimrecPred (fun x => ∀ y, P x y) := by
  have all (F : Finset Y) : PrimrecPred (fun x => ∀ y ∈ F, P x y) := by
    induction F using Finset.induction_on with
    | empty => exact (Primrec.eq.comp (const true) (const true)).of_eq fun _ => by simp
    | @insert y F _ ih => exact ((h y).and ih).of_eq fun x => by simp
  let _ := Fintype.ofFinite Y
  exact (all univ).of_eq fun _ => by simp

private theorem positive {f : X → ℝ} (h : Lower f) : REPred (fun x => 0 < f x) := by
  simpa only [sub_self,id_eq] using re_pull h.cut (Primrec.id.pair (const ((0,0),(0,0))))
end Logic

variable {S : Type} [Fintype S] [Primcodable S] (c : ℕ → Chain S)
abbrev Slot (S : Type) := S ⊕ S × Bool × S
def diagram (u : Chain S) : Slot S → Prop
  | .inl t => 0 < u.initial t
  | .inr (s,b,t) => 0 < u.step s b t

theorem reps : ∃ F : Finset (Chain S), ∀ x, ∃ d ∈ F, diagram d = diagram (c x) := by
  let f := fun x => diagram (c x)
  let g := Function.surjInv (Set.rangeFactorization_surjective (f := f))
  let _ := Fintype.ofFinite (Set.range f)
  refine ⟨univ.image (fun r => c (g r)),fun x => ⟨_,mem_image_of_mem _ (mem_univ (Set.rangeFactorization f x)),?_⟩⟩
  exact congrArg Subtype.val (Function.surjInv_eq (Set.rangeFactorization_surjective (f := f)) (Set.rangeFactorization f x))

/-- A primitive recursive support oracle suffices; the numerical values
and the distinction between equal and unequal positive values disappear. -/
theorem branch_prim (hi : PrimrecPred (fun z : ℕ × S => 0 < (c z.1).initial z.2))
    (he : PrimrecPred (fun z : ℕ × S × Bool × S => 0 < (c z.1).step z.2.1 z.2.2.1 z.2.2.2)) :
    PrimrecPred (fun x => Branch (c x)) := by
  obtain ⟨F,hF⟩ := reps c
  let D := {d : Chain S // d ∈ F ∧ Branch d}
  have : Finite D := Set.finite_coe_iff.mpr ((finite_toSet F).subset fun _ h => h.1)
  have test (d : D) : PrimrecPred (fun x => ∀ i, diagram d.val i ↔ diagram (c x) i) := by
    apply allPR; intro i
    have pr : PrimrecPred (fun x => diagram (c x) i) := by
      rcases i with t | ⟨s,b,t⟩
      · exact hi.comp (Primrec.id.pair (const t))
      · exact he.comp (Primrec.id.pair (const (s,b,t)))
    by_cases h : diagram d.val i
    · exact pr.of_eq fun _ => by simp [h]
    · exact pr.not.of_eq fun _ => by simp [h]
  refine (allPR (P := fun x d => ¬ ∀ i, diagram d.val i ↔ diagram (c x) i) (fun d : D => (test d).not)).not.of_eq ?_
  intro x; rw [not_forall]; simp only [not_not]
  constructor
  · rintro ⟨d,h⟩
    exact (same_branch d.val (c x) (fun t => h (.inl t)) (fun s b t => h (.inr (s,b,t)))).mp d.property.2
  · intro h; obtain ⟨d,hd,e⟩ := hF x
    have a (i) := iff_of_eq (congrFun e i)
    exact ⟨⟨d,hd,(same_branch d (c x) (fun t => a (.inl t)) (fun s b t => a (.inr (s,b,t)))).mpr h⟩,a⟩

/-- Exact rational codes: denominator is one plus the second coordinate. -/
theorem branch_rational {p : ℕ × S → ℕ × ℕ} {q : ℕ × S × Bool × S → ℕ × ℕ}
    (hp : Primrec p) (hq : Primrec q)
    (hi : ∀ x t, (c x).initial t = val (p (x,t)))
    (he : ∀ x s b t, (c x).step s b t = val (q (x,s,b,t))) :
    PrimrecPred (fun x => Branch (c x)) := by
  apply branch_prim c
  · exact (nat_lt.comp (const 0) (fst.comp hp)).of_eq fun z => by
      rw [hi,val,lt_div_iff₀ (by positivity),zero_mul]; norm_cast
  · exact (nat_lt.comp (const 0) (fst.comp hq)).of_eq fun z => by
      rw [he,val,lt_div_iff₀ (by positivity),zero_mul]; norm_cast

variable (hi : Lower (fun z : ℕ × S => (c z.1).initial z.2))
    (he : Lower (fun z : ℕ × S × Bool × S => (c z.1).step z.2.1 z.2.2.1 z.2.2.2))
include hi he

theorem subdiagrams (u : Chain S) : REPred (fun z : ℕ × ℕ => ∀ i, diagram u i → diagram (c z.1) i) := by
  apply nested; intro i
  by_cases h : diagram u i
  · have a : REPred (fun z : ℕ × ℕ => diagram (c z.1) i) := by
      rcases i with t | ⟨s,b,t⟩
      · have hp := re_pull (Y := ℕ × ℕ) (positive hi) (fst.pair (const t)); exact hp
      · have hp := re_pull (Y := ℕ × ℕ) (positive he) (fst.pair (const (s,b,t))); exact hp
    exact a.of_eq fun _ => by simp [h]
  · exact (re_prim (Primrec.eq.comp (const true) (const true))).of_eq fun _ => by simp [h]

/-- The rank need not be computable. Its strict lower cut is enumerable
using only positive support certificates. -/
theorem rating_re : REPred (fun z : ℕ × ℕ => z.2 < rating (c z.1)) := by
  obtain ⟨F,hF⟩ := reps c
  have inc := subdiagrams c hi he
  let P := fun (z : ℕ × ℕ) (d : F) => z.2 < rating d.val ∧ ∀ i, diagram d.val i → diagram (c z.1) i
  have re : REPred (fun z => ∃ d, P z d) := someOf fun d =>
    re_and (re_prim (nat_lt.comp snd (const _))) (inc _)
  refine re.of_eq fun z => ?_
  constructor
  · rintro ⟨d,lt,h⟩
    exact lt.trans_le (rating_mono d.val (c z.1) (fun s b t => h (.inr (s,b,t))) (fun t => h (.inl t)))
  · intro lt; obtain ⟨d,hd,e⟩ := hF z.1
    have h (i) := iff_of_eq (congrFun e i)
    exact ⟨⟨d,hd⟩,lt.trans_le (rating_mono (c z.1) d (fun s b t => (h (.inr (s,b,t))).mpr)
      (fun t => (h (.inl t)).mpr)),fun i => (h i).mp⟩

theorem branch_interval {a b : ℕ} (h : ∀ x, a ≤ sinks (c x) ∧ sinks (c x) ≤ b) :
    Level (2 * (b-a) + 1) (fun x => Branch (c x)) := rank_interval c (fun x => Branch (c x)) (rating_re c hi he) h

theorem branch_level : Level (2 * Fintype.card S - 1) (fun x => Branch (c x)) :=
  rank_full c _ (rating_re c hi he)

/-- Knowing the number of bottom classes in advance (even without
knowing their locations) collapses the entire finite hierarchy to c.e. -/
theorem branch_re {k : ℕ} (h : ∀ x, sinks (c x) = k) : REPred (fun x => Branch (c x)) := by
  refine (re_pull (rating_re c hi he) (Primrec.id.pair (const (2 * (Fintype.card S - k))))).of_eq ?_
  intro x; simp only [id_eq,rating,h]; split <;> simp [*]

theorem single_re (h : ∀ x, ∃ t, ∀ s, Reach (c x) s t) : REPred (fun x => Branch (c x)) := by
  apply branch_re c hi he (k := 1)
  intro x; obtain ⟨t,ht⟩ := h x
  have le := sinks_le (c x) (F := {t}) (fun s => ⟨t,mem_singleton_self _,ht s⟩)
  rw [card_singleton] at le
  exact le_antisymm le (sinks_bounds _).1

#print axioms branch_prim
#print axioms branch_rational
#print axioms branch_interval
#print axioms branch_level
#print axioms branch_re
#print axioms single_re
end UniversalPrior.Hidden
