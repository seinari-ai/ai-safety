import SafetyMotive.Agency

/-! # Universal factorization

A target category need not be thin. A local requirement on gluing two copies of
one experiment forces descent on *all* arrows. In a partially ordered target the
factorization is strictly unique. The binary operations themselves also descend.
-/

open CategoryTheory

namespace Safety

variable {W : Type}

namespace Agency

/-- Two copies of a plan menu carry different command tags. -/
def left (A B : Agency W) : A ⟶ A.choose B :=
  ⟨Sum.inl, fun _ o => o, fun _ _ => Set.Subset.rfl⟩

def right (A B : Agency W) : B ⟶ A.choose B :=
  ⟨Sum.inr, fun _ o => o, fun _ _ => Set.Subset.rfl⟩

def copair {A B C : Agency W} (f : A ⟶ C) (g : B ⟶ C) : A.choose B ⟶ C where
  ask := Sum.elim f.ask g.ask
  read := fun p => match p with
    | .inl a => f.read a
    | .inr b => g.read b
  valid := by rintro (a|b); exact f.valid a; exact g.valid b

def fold (A : Agency W) : A.choose A ⟶ A := copair (𝟙 A) (𝟙 A)

theorem different_tags (A : Agency W) : left A A ≠ right A A := by
  obtain ⟨p⟩ := A.live
  intro h
  have : (Sum.inl p : A.Plan ⊕ A.Plan) = Sum.inr p := congrArg (fun f => Sim.ask f p) h
  contradiction

end Agency

universe u v
variable {C : Type u} [Category.{v} C]

abbrev RealizationFunctor (W : Type) (C : Type u) [Category.{v} C] := SafetyMotiveCat W ⥤ C

/-- Data processing and compatibility with identities and composition come from `Φ`
being a functor. The extra gluing law concerns one very special arrow: forgetting
which of two duplicate plan menus was used is cancellable after applying `Φ`. -/
def Stable (Φ : Agency W ⥤ C) : Prop := ∀ A, Mono (Φ.map (Agency.fold A))

/-- The duplicate-menu axiom already identifies all parallel implementations.
It does not mention the motive, tasks, or any simulation equivalence. -/
theorem stable_iff_parallel (Φ : Agency W ⥤ C) :
    Stable Φ ↔ ∀ {A B : Agency W} (f g : A ⟶ B), Φ.map f = Φ.map g := by
  constructor
  · intro h A B f g
    have hi : Φ.map (Agency.left A A) = Φ.map (Agency.right A A) := by
      apply (h A).right_cancellation
      rw [← Φ.map_comp, ← Φ.map_comp]; rfl
    calc
      Φ.map f = Φ.map (Agency.left A A ≫ Agency.copair f g) := rfl
      _ = Φ.map (Agency.right A A ≫ Agency.copair f g) := by rw [Φ.map_comp, Φ.map_comp, hi]
      _ = Φ.map g := rfl
  · intro h A
    have hret : Φ.map (Agency.fold A) ≫ Φ.map (Agency.left A A) = 𝟙 _ := by
      rw [← Φ.map_comp, h _ (𝟙 _), Φ.map_id]
    refine ⟨fun g k he => ?_⟩
    have hc := congrArg (fun t => t ≫ Φ.map (Agency.left A A)) he
    simpa only [Category.assoc, hret, Category.comp_id] using hc

/-- Necessity holds in arbitrary target categories. -/
theorem stable_of_factor {Φ : Agency W ⥤ C} (R : RealizationFunctor W C)
    (i : Φ ≅ SafetyMotive W ⋙ R) : Stable Φ := by
  apply (stable_iff_parallel Φ).mpr
  intro A B f g
  have he : (SafetyMotive W).map f = (SafetyMotive W).map g := Subsingleton.elim _ _
  apply (cancel_mono (i.hom.app B)).mp
  rw [i.hom.naturality, i.hom.naturality, CategoryTheory.Functor.comp_map,
    CategoryTheory.Functor.comp_map, he]

variable [Nonempty W]

/-- Each agency and its normal implementation simulate one another. -/
noncomputable def normalization (A : Agency W) : Agency.Bisim A A.motive.compile :=
  Classical.choice ((Agency.bisim_iff _ _).mpr A.motive.representation.symm)

/-- The components need not arise from a natural transformation in `Agency`.
The duplicate-menu law is what makes them natural in the target. -/
noncomputable def factorIso {Φ : Agency W ⥤ C} (h : Stable Φ) :
    Φ ≅ SafetyMotive W ⋙ Compile W ⋙ Φ := by
  have eq {A B : Agency W} (f g : A ⟶ B) : Φ.map f = Φ.map g :=
    (stable_iff_parallel Φ).mp h f g
  refine NatIso.ofComponents (fun A => {
    hom := Φ.map (normalization A).forth
    inv := Φ.map (normalization A).back
    hom_inv_id := by erw [← Φ.map_comp, eq _ (𝟙 _), Φ.map_id]
    inv_hom_id := by erw [← Φ.map_comp, eq _ (𝟙 _), Φ.map_id]; rfl }) ?_
  intro A B f
  simp only [CategoryTheory.Functor.comp_map]
  erw [← Φ.map_comp, ← Φ.map_comp]
  exact eq _ _

/-- Existence and an intrinsic, necessary gluing criterion. -/
theorem universal_factorization (Φ : Agency W ⥤ C) :
    Stable Φ ↔ ∃ R : RealizationFunctor W C, Nonempty (Φ ≅ SafetyMotive W ⋙ R) :=
  ⟨fun h => ⟨Compile W ⋙ Φ, ⟨factorIso h⟩⟩, fun ⟨R, ⟨i⟩⟩ => stable_of_factor R i⟩

/-- A specified comparison of two factorizations lifts to one and only one natural
isomorphism. Its components are pinned by that comparison; no arbitrary choice of
an objectwise automorphism is allowed. -/
theorem canonical_iso {R S : RealizationFunctor W C}
    (i : SafetyMotive W ⋙ R ≅ SafetyMotive W ⋙ S) :
    ∃! j : R ≅ S, ∀ A : Agency W, j.hom.app A.motive = i.hom.app A := by
  let part (F : SafetyMotiveCat W) : R.obj F ≅ S.obj F :=
    R.mapIso (eqToIso F.representation.symm) ≪≫ i.app F.compile ≪≫
      S.mapIso (eqToIso F.representation)
  have at_agency (A : Agency W) : (part A.motive).hom = i.hom.app A := by
    let f := (normalization A).forth
    have h := i.hom.naturality f
    change R.map ((SafetyMotive W).map f) ≫ i.hom.app A.motive.compile =
      i.hom.app A ≫ S.map ((SafetyMotive W).map f) at h
    change R.map (eqToHom A.motive.representation.symm) ≫ i.hom.app A.motive.compile ≫
      S.map (eqToHom A.motive.representation) = _
    have e : eqToHom A.motive.representation.symm = (SafetyMotive W).map f :=
      Subsingleton.elim _ _
    erw [e, ← Category.assoc, h, Category.assoc, ← S.map_comp]
    erw [Subsingleton.elim ((SafetyMotive W).map f ≫ eqToHom A.motive.representation) (𝟙 _),
      S.map_id, Category.comp_id]
  have natural : ∀ {F G} (f : F ⟶ G), R.map f ≫ (part G).hom = (part F).hom ≫ S.map f := by
    intro F G f
    obtain ⟨A, rfl⟩ := motive_surjective W F
    obtain ⟨B, rfl⟩ := motive_surjective W G
    obtain ⟨g⟩ := (Agency.comparison A B).mp f.le
    rw [at_agency, at_agency, Subsingleton.elim f ((SafetyMotive W).map g)]
    exact i.hom.naturality g
  refine ⟨NatIso.ofComponents part natural, at_agency, ?_⟩
  intro j hj
  apply Iso.ext
  apply NatTrans.ext
  funext F
  obtain ⟨A, rfl⟩ := motive_surjective W F
  exact (hj A).trans (at_agency A).symm

section Ordered

variable {L : Type u} [PartialOrder L]

/-- For scores ordered by guaranteed performance there is strict uniqueness, on
objects *and arrows*. No gluing assumption is necessary for a thin target. -/
theorem unique_realization (Φ : Agency W ⥤ L) :
    ∃! R : RealizationFunctor W L, Φ = SafetyMotive W ⋙ R := by
  have h : Stable Φ := (stable_iff_parallel Φ).mpr (fun _ _ => Subsingleton.elim _ _)
  refine ⟨Compile W ⋙ Φ, ?_, ?_⟩
  · exact CategoryTheory.Functor.ext (fun A => ((factorIso h).app A).to_eq)
      (by intros; apply Subsingleton.elim)
  · intro R hr
    rw [hr, ← CategoryTheory.Functor.assoc, compile_section]
    rfl

/-- Optional algebra of binary operations in an ordered score space. -/
structure Operations (L : Type u) where
  choose : L → L → L
  glue : L → L → L
  seq : L → L → L

structure Laws (op : Operations L) (φ : Agency W → L) : Prop where
  process : ∀ {A B}, (A ⟶ B) → φ A ≤ φ B
  choose : ∀ A B, φ (A.choose B) = op.choose (φ A) (φ B)
  glue : ∀ A B, φ (A.glue B) = op.glue (φ A) (φ B)
  seq : ∀ A B, φ (A.seq B) = op.seq (φ A) (φ B)

structure Preserves (op : Operations L) (R : RealizationFunctor W L) : Prop where
  choose : ∀ F G, R.obj (F.join G) = op.choose (R.obj F) (R.obj G)
  glue : ∀ F G, R.obj (F.meet G) = op.glue (R.obj F) (R.obj G)
  seq : ∀ F G, R.obj (F.seq G) = op.seq (R.obj F) (R.obj G)

/-- In the presence of exact gluing and sequential laws the unique factor preserves
all three operations. No algebraic equations on `op` are assumed. -/
theorem algebraic_factorization {op : Operations L} {φ : Agency W → L} (h : Laws op φ) :
    ∃! R : RealizationFunctor W L, (∀ A, φ A = R.obj A.motive) ∧ Preserves op R := by
  let Φ : Agency W ⥤ L := { obj := φ, map := fun f => homOfLE (h.process f) }
  obtain ⟨R, hr, _⟩ := unique_realization Φ
  have e (A : Agency W) : φ A = R.obj A.motive := congrArg (fun T => T.obj A) hr
  refine ⟨R, ⟨e, ?_⟩, ?_⟩
  · constructor <;> intro F G <;> obtain ⟨A, rfl⟩ := motive_surjective W F <;>
      obtain ⟨B, rfl⟩ := motive_surjective W G
    · rw [← Agency.motive_choose, ← e, ← e, ← e]; exact h.choose A B
    · rw [← Agency.motive_glue, ← e, ← e, ← e]; exact h.glue A B
    · rw [← Agency.motive_seq, ← e, ← e, ← e]; exact h.seq A B
  · rintro S ⟨hs, _⟩
    apply CategoryTheory.Functor.ext _ (by intros; apply Subsingleton.elim)
    intro F
    obtain ⟨A, rfl⟩ := motive_surjective W F
    exact (hs A).symm.trans (e A)

end Ordered
end Safety
