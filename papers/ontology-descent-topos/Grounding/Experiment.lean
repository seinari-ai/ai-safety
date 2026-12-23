import Grounding.Branching
import Mathlib.SetTheory.Cardinal.Finite

/-! Instrument refinement splits the pointed Čech set. The residual factor is
canonical on realized classes; the complementary coordinate uses chosen representatives. -/

namespace Grounding.Sensor
variable {B D O G : Type} (R : Sensor B D) (S : Sensor D O)

/-- Forgetting detail `S` after the more informative experiment `R`. -/
def coarse : Sensor B O where
  read b := S.read (R.read b)
  rep o := R.rep (S.rep o)
  section_read o := by rw [R.section_read, S.section_read]

/-- Right normalization matters for a noncommutative calibration group. -/
def splitCoordinates (G : Type) [Group G] :
    (R.coarse S).Coordinates G ≃ R.Coordinates G × S.Coordinates G where
  toFun x := (⟨fun b => x.val b * (x.val (R.rep (R.read b)))⁻¹, by
    intro d
    change x.val (R.rep d) * (x.val (R.rep (R.read (R.rep d))))⁻¹ = 1
    rw [R.section_read, mul_inv_cancel]⟩, ⟨fun d => x.val (R.rep d), x.property⟩)
  invFun y := ⟨fun b => y.1.val b * y.2.val (R.read b), by
    intro o
    change y.1.val (R.rep (S.rep o)) * y.2.val (R.read (R.rep (S.rep o))) = 1
    rw [y.1.property, R.section_read, y.2.property, one_mul]⟩
  left_inv x := Subtype.ext (funext fun b => inv_mul_cancel_right _ _)
  right_inv y := by
    apply Prod.ext <;> apply Subtype.ext <;> funext b
    · change y.1.val b * y.2.val (R.read b) *
        (y.1.val (R.rep (R.read b)) * y.2.val (R.read (R.rep (R.read b))))⁻¹ = y.1.val b
      rw [y.1.property, R.section_read, one_mul, mul_inv_cancel_right]
    · change y.1.val (R.rep b) * y.2.val (R.read (R.rep b)) = y.2.val b
      rw [y.1.property, R.section_read, one_mul]

variable [Nonempty B] [Nonempty D] [Group G]

/-- Every old obstruction has a residual component and a component removed by inspection. -/
def split (G : Type) [Group G] : (R.coarse S).Classes G ≃ R.Classes G × S.Classes G :=
  ((R.coarse S).classification G).trans ((R.splitCoordinates S G).trans
    (Equiv.prodCongr (R.classification G).symm (S.classification G).symm))

/-- On an actual latent target the residual class is precisely that of the *same*
target under the finer instrument. This characterizes the first projection on all classes. -/
theorem split_realize (p : B → G) :
    R.split S G ((R.coarse S).realize p) = (R.realize p, S.realize (p ∘ R.rep)) := by
  let C := R.coarse S
  let x := C.coordinates (C.realize p)
  apply Prod.ext
  · apply (R.classification G).injective
    change R.classification G ((R.classification G).symm ((R.splitCoordinates S G x).1)) = _
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    funext b
    change (C.coordinates (C.realize p)).val b *
        ((C.coordinates (C.realize p)).val (R.rep (R.read b)))⁻¹ = (R.coordinates (R.realize p)).val b
    have e : C.read (R.rep (R.read b)) = C.read b := congrArg S.read (R.section_read _)
    rw [C.coordinates_realize, C.coordinates_realize, R.coordinates_realize, e, mul_inv_rev,
      inv_inv, ← mul_assoc, inv_mul_cancel_right]
  · apply (S.classification G).injective
    change S.classification G ((S.classification G).symm ((R.splitCoordinates S G x).2)) = _
    rw [Equiv.apply_symm_apply]
    apply Subtype.ext
    funext d
    change (C.coordinates (C.realize p)).val (R.rep d) = (S.coordinates (S.realize (p ∘ R.rep))).val d
    rw [C.coordinates_realize, S.coordinates_realize]
    change p (R.rep d) * (p (R.rep (S.rep (S.read (R.read (R.rep d))))))⁻¹ = _
    rw [R.section_read]
    rfl

theorem split_one : R.split S G 1 = (1, 1) := by
  have h (T : Sensor B O) : T.realize (1 : B → G) = 1 := (T.trivial_iff _).mpr fun _ _ _ => rfl
  rw [← h (R.coarse S), split_realize]
  exact Prod.ext ((R.trivial_iff _).mpr fun _ _ _ => rfl) ((S.trivial_iff _).mpr fun _ _ _ => rfl)

/-- The preimage of a successful refinement consists of *all* discarded classes. -/
theorem inspection_criterion (p : B → G) :
    (¬ UniquelyTranslatableAcrossModels ((R.coarse S).target p)) ∧
      UniquelyTranslatableAcrossModels (R.target p) ↔
    R.realize p = 1 ∧ S.realize (p ∘ R.rep) ≠ 1 := by
  rw [(R.coarse S).realizes_iff, R.realizes_iff, ← (R.split S G).injective.eq_iff,
    split_realize, split_one, Prod.mk.injEq]
  exact ⟨fun ⟨hn, h⟩ => ⟨h, fun e => hn ⟨h, e⟩⟩, fun ⟨h, hn⟩ => ⟨fun e => hn e.2, h⟩⟩

/-- Free coordinates are exactly the interventions outside the chosen section. -/
noncomputable def freeCoordinates (G : Type) [One G] :
    R.Coordinates G ≃ ({b : B // b ∉ Set.range R.rep} → G) := by
  classical
  refine {
    toFun := fun x b => x.val b.val
    invFun := fun f => ⟨fun b => if h : b ∈ Set.range R.rep then 1 else f ⟨b, h⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro d
    exact dif_pos (Set.mem_range_self d)
  · intro x
    apply Subtype.ext
    funext b
    change (if h : b ∈ Set.range R.rep then 1 else x.val b) = x.val b
    split
    · next h => obtain ⟨d, rfl⟩ := h; exact (x.property d).symm
    · rfl
  · intro f
    funext b
    exact dif_neg b.property

omit [Nonempty D] in
theorem class_count (G : Type) [Group G] [Finite G] [Finite B] :
    Nat.card (R.Classes G) = Nat.card G ^ (Nat.card B - Nat.card D) := by
  classical
  have eq := Nat.card_congr (Equiv.sumCompl (fun b => b ∈ Set.range R.rep))
  have inj : Function.Injective R.rep := Function.LeftInverse.injective R.section_read
  rw [Nat.card_sum] at eq
  have n : Nat.card {b : B // b ∉ Set.range R.rep} = Nat.card B - Nat.card D := by
    rw [← eq, ← Nat.card_range_of_injective inj]
    exact (Nat.add_sub_cancel_left _ _).symm
  rw [Nat.card_congr ((R.classification G).trans (R.freeCoordinates G)), Nat.card_fun, n]

/-- On the fibre over the residual basepoint (`R.realize p = 1`), the complementary
class `S.realize (p ∘ R.rep)` is canonical and independent of the chosen section. -/
theorem complement_canonical_on_kernel {R₁ R₂ : Sensor B D} (hread : R₁.read = R₂.read)
    (S : Sensor D O) (p : B → G) (h1 : R₁.realize p = 1) :
    S.realize (p ∘ R₁.rep) = S.realize (p ∘ R₂.rep) := by
  have hfun : p ∘ R₁.rep = p ∘ R₂.rep := by
    funext d
    apply (R₁.trivial_iff p).mp h1
    rw [R₁.section_read d, hread, R₂.section_read d]
  rw [hfun]

/-- Uniform fibre cardinality: every fine cohomology class has `|G|^(|D| - |O|)`
coarse preimages under `R.split S G`. -/
theorem fibre_class_count (G : Type) [Group G] [Finite G] [Finite B] [Finite D]
    (c₀ : R.Classes G) :
    Nat.card {c : (R.coarse S).Classes G // (R.split S G c).1 = c₀} =
      Nat.card G ^ (Nat.card D - Nat.card O) := by
  have e : {c : (R.coarse S).Classes G // (R.split S G c).1 = c₀} ≃ S.Classes G :=
    { toFun := fun c => (R.split S G c.val).2
      invFun := fun s => ⟨(R.split S G).symm (c₀, s), by rw [Equiv.apply_symm_apply]⟩
      left_inv := fun c => Subtype.ext (by
        dsimp only
        apply (R.split S G).injective
        rw [Equiv.apply_symm_apply]
        exact Prod.ext c.property.symm rfl)
      right_inv := fun s => by dsimp only; rw [Equiv.apply_symm_apply] }
  rw [Nat.card_congr e, S.class_count]

/-- Count of repaired coarse classes (nontrivial coarse classes whose residual is trivial). -/
theorem repaired_class_count (G : Type) [Group G] [Finite G] [Finite B] [Finite D] :
    Nat.card {c : (R.coarse S).Classes G // (R.split S G c).1 = 1 ∧ c ≠ 1} =
      Nat.card G ^ (Nat.card D - Nat.card O) - 1 := by
  classical
  have : Finite ((R.coarse S).Classes G) := Finite.of_equiv _ ((R.coarse S).classification G).symm
  have e : {c : (R.coarse S).Classes G // (R.split S G c).1 = 1} ≃
      ({c : (R.coarse S).Classes G // (R.split S G c).1 = 1 ∧ c = 1} ⊕
       {c : (R.coarse S).Classes G // (R.split S G c).1 = 1 ∧ c ≠ 1}) :=
    { toFun := fun c => if h : c.val = 1 then .inl ⟨c.val, c.property, h⟩
                        else .inr ⟨c.val, c.property, h⟩
      invFun := fun s => Sum.elim (fun a => ⟨a.val, a.property.1⟩) (fun b => ⟨b.val, b.property.1⟩) s
      left_inv := fun c => by dsimp only; split_ifs <;> rfl
      right_inv := fun s => by
        cases s with
        | inl a => dsimp only [Sum.elim]; rw [dif_pos a.property.2]
        | inr b => dsimp only [Sum.elim]; rw [dif_neg b.property.2] }
  have hcard := Nat.card_congr e
  rw [Nat.card_sum, R.fibre_class_count S G 1] at hcard
  have hone : Nat.card {c : (R.coarse S).Classes G // (R.split S G c).1 = 1 ∧ c = 1} = 1 := by
    have eu : {c : (R.coarse S).Classes G // (R.split S G c).1 = 1 ∧ c = 1} ≃ Unit :=
      { toFun := fun _ => ()
        invFun := fun _ => ⟨1, by rw [R.split_one], rfl⟩
        left_inv := fun c => Subtype.ext c.property.2.symm
        right_inv := fun _ => rfl }
    rw [Nat.card_congr eu]; exact Nat.card_unique
  rw [hone] at hcard
  omega

/-- Count of coarse classes that remain obstructed after refinement. -/
theorem obstructed_class_count (G : Type) [Group G] [Finite G] [Finite B] [Finite D] :
    Nat.card {c : (R.coarse S).Classes G // (R.split S G c).1 ≠ 1} =
      Nat.card G ^ (Nat.card B - Nat.card O) - Nat.card G ^ (Nat.card D - Nat.card O) := by
  classical
  have : Finite ((R.coarse S).Classes G) := Finite.of_equiv _ ((R.coarse S).classification G).symm
  have hsum := Nat.card_congr (Equiv.sumCompl (fun c : (R.coarse S).Classes G => (R.split S G c).1 = 1))
  rw [Nat.card_sum, (R.coarse S).class_count, R.fibre_class_count S G 1] at hsum
  change Nat.card G ^ (Nat.card D - Nat.card O) +
      Nat.card {c : (R.coarse S).Classes G // (R.split S G c).1 ≠ 1} =
    Nat.card G ^ (Nat.card B - Nat.card O) at hsum
  omega

omit [Nonempty D] in
/-- Count of uniquely translatable latent targets `p : B → G` for a sensor `R : Sensor B D`. -/
theorem translatable_target_count (G : Type) [Group G] [Finite G] [Finite B] [Finite D] :
    Nat.card {p : B → G // UniquelyTranslatableAcrossModels (R.target p)} =
      Nat.card G ^ Nat.card D := by
  have e : {p : B → G // UniquelyTranslatableAcrossModels (R.target p)} ≃ (D → G) :=
    { toFun := fun p d => p.val (R.rep d)
      invFun := fun f => ⟨fun b => f (R.read b),
        (R.realizes_iff _).mpr ((R.trivial_iff _).mpr fun _ _ h => congrArg f h)⟩
      left_inv := fun p => Subtype.ext (funext fun b => by
        have htr := (R.trivial_iff p.val).mp ((R.realizes_iff p.val).mp p.property)
        exact htr (R.rep (R.read b)) b (R.section_read (R.read b)))
      right_inv := fun f => funext fun d => congrArg f (R.section_read d) }
  rw [Nat.card_congr e, Nat.card_fun]

omit [Nonempty D] in
/-- Count of latent targets repaired by refining `R.coarse S` to `R`. -/
theorem repaired_target_count (G : Type) [Group G] [Finite G] [Finite B] [Finite D] [Finite O] :
    Nat.card {p : B → G // ¬ UniquelyTranslatableAcrossModels ((R.coarse S).target p) ∧
        UniquelyTranslatableAcrossModels (R.target p)} =
      Nat.card G ^ Nat.card D - Nat.card G ^ Nat.card O := by
  classical
  have hsub : ∀ p : B → G, UniquelyTranslatableAcrossModels ((R.coarse S).target p) →
      UniquelyTranslatableAcrossModels (R.target p) := fun p hp => by
    rw [(R.coarse S).realizes_iff, (R.coarse S).trivial_iff] at hp
    rw [R.realizes_iff, R.trivial_iff]
    intro i j h
    exact hp i j (congrArg S.read h)
  have e : {p : B → G // UniquelyTranslatableAcrossModels (R.target p)} ≃
      ({p : B → G // UniquelyTranslatableAcrossModels ((R.coarse S).target p)} ⊕
       {p : B → G // ¬ UniquelyTranslatableAcrossModels ((R.coarse S).target p) ∧
          UniquelyTranslatableAcrossModels (R.target p)}) :=
    { toFun := fun p =>
        if h : UniquelyTranslatableAcrossModels ((R.coarse S).target p.val) then .inl ⟨p.val, h⟩
        else .inr ⟨p.val, h, p.property⟩
      invFun := fun s => Sum.elim (fun a => ⟨a.val, hsub a.val a.property⟩)
        (fun b => ⟨b.val, b.property.2⟩) s
      left_inv := fun p => by dsimp only; split_ifs <;> rfl
      right_inv := fun s => by
        cases s with
        | inl a => dsimp only [Sum.elim]; rw [dif_pos a.property]
        | inr b => dsimp only [Sum.elim]; rw [dif_neg b.property.1] }
  have hcard := Nat.card_congr e
  rw [Nat.card_sum, R.translatable_target_count, (R.coarse S).translatable_target_count] at hcard
  omega

omit [Nonempty D] in
/-- Count of latent targets that remain obstructed under `R`. -/
theorem still_obstructed_target_count (G : Type) [Group G] [Finite G] [Finite B] [Finite D] :
    Nat.card {p : B → G // ¬ UniquelyTranslatableAcrossModels (R.target p)} =
      Nat.card G ^ Nat.card B - Nat.card G ^ Nat.card D := by
  classical
  have hsum := Nat.card_congr
    (Equiv.sumCompl (fun p : B → G => UniquelyTranslatableAcrossModels (R.target p)))
  rw [Nat.card_sum, Nat.card_fun, R.translatable_target_count] at hsum
  omega

end Grounding.Sensor
