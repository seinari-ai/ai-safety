import Grounding.Obstruction

/-! Semantic boundary of naturality and rival-ontology identification.

Two results establish what adequacy alone does and does not force:
1. Forming equal-reading fibre products shows that fibre-constancy is forced
   even on the restricted class of adequate models with noninjective readings,
   which excludes the empirical quotient `record X`.
2. When a rival carries its own physical predicate `truth`, natural transport
   recovers `truth` on every state of the rival (with no state correspondence map)
   once sparse anchor agreement and intervention-increment faithfulness hold.
   Withdrawing anchors leaves an exact `|G|`-fold left-action ambiguity. -/

namespace Grounding
open WorldModelSite

variable {I O G : Type} {X Y Z : WorldModelSite I O}

/-- Equal-reading fibre product of two models over the shared observation type. -/
def pair (Y Z : WorldModelSite I O) : WorldModelSite I O where
  State := {p : Y.State × Z.State // Y.obs p.1 = Z.obs p.2}
  obs p := Y.obs p.val.1
  step p a q := Y.step p.val.1 a q.val.1 ∧ Z.step p.val.2 a q.val.2

theorem pair_adequate (hY : Adequate X Y) (hZ : Adequate X Z) : Adequate X (pair Y Z) := by
  constructor <;> constructor
  · rintro x hx
    obtain ⟨y, hy⟩ := hY.1.sees hx
    obtain ⟨z, hz⟩ := hZ.1.sees hx
    exact ⟨⟨(y, z), hy.trans hz.symm⟩, hy⟩
  · rintro x a x' hx
    obtain ⟨y₁, y₂, hy, hy₁, hy₂⟩ := hY.1.trial hx
    obtain ⟨z₁, z₂, hz, hz₁, hz₂⟩ := hZ.1.trial hx
    exact ⟨⟨(y₁, z₁), hy₁.trans hz₁.symm⟩, ⟨(y₂, z₂), hy₂.trans hz₂.symm⟩, ⟨hy, hz⟩, hy₁, hy₂⟩
  · rintro x ⟨⟨⟨y, _⟩, _⟩, rfl⟩
    exact hY.2.sees ⟨y, rfl⟩
  · rintro x a x' ⟨⟨⟨y₁, _⟩, _⟩, ⟨⟨y₂, _⟩, _⟩, ⟨hy, _⟩, rfl, rfl⟩
    exact hY.2.trial ⟨y₁, y₂, hy, rfl, rfl⟩

def pair_fst (hY : Adequate X Y) (hZ : Adequate X Z) : Projection (pair Y Z) Y where
  map p := p.val.1
  onto y := by
    obtain ⟨z, hz⟩ := hZ.1.sees (hY.2.sees ⟨y, rfl⟩)
    exact ⟨⟨(y, z), hz.symm⟩, rfl⟩
  reads _ := rfl
  sends _ _ _ h := h.1
  lifts u a v h := by
    obtain ⟨z₁, z₂, hz, hz₁, hz₂⟩ := hZ.1.trial (hY.2.trial ⟨u, v, h, rfl, rfl⟩)
    exact ⟨⟨(u, z₁), hz₁.symm⟩, ⟨(v, z₂), hz₂.symm⟩, ⟨h, hz⟩, rfl, rfl⟩

def pair_snd (hY : Adequate X Y) (hZ : Adequate X Z) : Projection (pair Y Z) Z where
  map p := p.val.2
  onto z := by
    obtain ⟨y, hy⟩ := hY.1.sees (hZ.2.sees ⟨z, rfl⟩)
    exact ⟨⟨(y, z), hy⟩, rfl⟩
  reads p := p.property.symm
  sends _ _ _ h := h.2
  lifts u a v h := by
    obtain ⟨y₁, y₂, hy, hy₁, hy₂⟩ := hY.1.trial (hZ.2.trial ⟨u, v, h, rfl, rfl⟩)
    exact ⟨⟨(y₁, u), hy₁⟩, ⟨(y₂, v), hy₂⟩, ⟨hy, h⟩, rfl, rfl⟩

theorem pair_noninjective_left (hni : ¬ Function.Injective Y.obs)
    (hY : Adequate X Y) (hZ : Adequate X Z) : ¬ Function.Injective (pair Y Z).obs := by
  intro hinj
  apply hni
  intro y₁ y₂ heq
  obtain ⟨z, hz⟩ := hZ.1.sees (hY.2.sees ⟨y₁, rfl⟩)
  let p₁ : (pair Y Z).State := ⟨(y₁, z), hz.symm⟩
  let p₂ : (pair Y Z).State := ⟨(y₂, z), heq.symm.trans hz.symm⟩
  have hp : p₁ = p₂ := hinj heq
  exact congrArg (fun p : (pair Y Z).State => p.val.1) hp

/-- Adequate models whose observation map is strictly many-to-one. -/
def NonInjectiveAdequate (X Y : WorldModelSite I O) : Prop :=
  Adequate X Y ∧ ¬ Function.Injective Y.obs

theorem record_not_noninjective (X : WorldModelSite I O) : ¬ NonInjectiveAdequate X (record X) :=
  fun h => h.2 Subtype.val_injective

abbrev NonInjectiveTranslator (X : WorldModelSite I O) (G : Type) :=
  ∀ Y : WorldModelSite I O, NonInjectiveAdequate X Y → Y.State → G

structure TranslatesNonInjective (hni : ¬ Function.Injective X.obs) (P : Latent X G)
    (T : NonInjectiveTranslator X G) : Prop where
  faithful : ∀ s, T X ⟨.refl X, hni⟩ s = P.value s
  natural : ∀ (Y Z) (h : NonInjectiveAdequate X Y) (k : NonInjectiveAdequate X Z)
    (q : Projection Y Z) (s : Y.State), T Y h s = T Z k (q.map s)

/-- Deleting `record X` and every injective-reading model from the model class
does not weaken the semantic restriction: equal-reading pairing still forces
fibre-constancy and uniqueness. -/
theorem noninjective_exists_iff_fibreConstant (hni : ¬ Function.Injective X.obs) (P : Latent X G) :
    (∃ T, TranslatesNonInjective hni P T) ↔ P.FibreConstant := by
  constructor
  · rintro ⟨T, hT⟩ s t heq
    have hpair : NonInjectiveAdequate X (pair X X) :=
      ⟨pair_adequate (.refl X) (.refl X), pair_noninjective_left hni (.refl X) (.refl X)⟩
    let p : (pair X X).State := ⟨(s, t), heq⟩
    calc
      P.value s = T X ⟨.refl X, hni⟩ s := (hT.faithful s).symm
      _ = T (pair X X) hpair p :=
        (hT.natural _ _ hpair ⟨.refl X, hni⟩ (pair_fst (.refl X) (.refl X)) p).symm
      _ = T X ⟨.refl X, hni⟩ t :=
        hT.natural _ _ hpair ⟨.refl X, hni⟩ (pair_snd (.refl X) (.refl X)) p
      _ = P.value t := hT.faithful t
  · intro hfc
    obtain ⟨f, hf⟩ := P.factors_iff.mpr hfc
    refine ⟨fun Y hY s => f ⟨Y.obs s, hY.1.2.sees ⟨s, rfl⟩⟩, hf, ?_⟩
    intro Y Z h k q s
    exact congrArg f (Subtype.ext (q.reads s).symm)

theorem noninjective_unique_iff_fibreConstant (hni : ¬ Function.Injective X.obs) (P : Latent X G) :
    (∃! T, TranslatesNonInjective hni P T) ↔ P.FibreConstant := by
  constructor
  · rintro ⟨T, hT, -⟩
    exact (noninjective_exists_iff_fibreConstant hni P).mp ⟨T, hT⟩
  · intro hfc
    obtain ⟨T, hT⟩ := (noninjective_exists_iff_fibreConstant hni P).mpr hfc
    refine ⟨T, hT, fun U hU => ?_⟩
    funext Y hY y
    have hpair : NonInjectiveAdequate X (pair X Y) :=
      ⟨pair_adequate (.refl X) hY.1, pair_noninjective_left hni (.refl X) hY.1⟩
    obtain ⟨x, hx⟩ := hY.1.2.sees ⟨y, rfl⟩
    let p : (pair X Y).State := ⟨(x, y), hx⟩
    calc
      U Y hY y = U (pair X Y) hpair p :=
        (hU.natural _ _ hpair hY (pair_snd (.refl X) hY.1) p).symm
      _ = U X ⟨.refl X, hni⟩ x :=
        hU.natural _ _ hpair ⟨.refl X, hni⟩ (pair_fst (.refl X) hY.1) p
      _ = P.value x := hU.faithful x
      _ = T X ⟨.refl X, hni⟩ x := (hT.faithful x).symm
      _ = T (pair X Y) hpair p :=
        (hT.natural _ _ hpair ⟨.refl X, hni⟩ (pair_fst (.refl X) hY.1) p).symm
      _ = T Y hY y := hT.natural _ _ hpair hY (pair_snd (.refl X) hY.1) p

/-- An empirically adequate rival model equipped with its own physical truth predicate. -/
structure Rival (X : WorldModelSite I O) (G : Type) where
  Y : WorldModelSite I O
  adequate : Adequate X Y
  truth : Y.State → G

/-- Sparse trusted anchor states in the rival, meeting every weak component and
matching a trusted reference pin of the same reading. -/
structure AnchorProtocol (P : Latent X G) (R : Rival X G) where
  anchor : R.Y.State → Prop
  reaches : ∀ y, ∃ a, anchor a ∧ Relation.EqvGen (fun u v => ∃ i, R.Y.step u i v) a y
  matches_pin : ∀ y, anchor y → ∃ s, P.pin s ∧ X.obs s = R.Y.obs y ∧ R.truth y = P.value s

/-- Any natural translator evaluates on an adequate model by matching its reading in `X`. -/
theorem translates_eval_eq {P : Latent X G} {T : Translator X G} (hT : Translates P T)
    {h : Adequate X Y} {y : Y.State} {s : X.State} (hobs : X.obs s = Y.obs y) :
    T Y h y = P.value s := by
  have eq : (collapse h).map y = (collapse (.refl X)).map s := Subtype.ext hobs.symm
  calc
    T Y h y = T (record X) (record_adequate X) ((collapse h).map y) :=
      hT.natural Y _ h (record_adequate X) (collapse h) y
    _ = T X (.refl X) s := by
      rw [eq]
      exact (hT.natural X _ (.refl X) (record_adequate X) (collapse (.refl X)) s).symm
    _ = P.value s := hT.faithful s

variable [Group G]

/-- Intervention-law faithfulness: every rival transition induces the same relative
change in the rival's truth predicate as matching reference transitions induce in `P`. -/
def IncrementFaithful (P : Latent X G) (R : Rival X G) : Prop :=
  ∀ ⦃y₁ i y₂⦄, R.Y.step y₁ i y₂ →
    ∀ ⦃s₁ s₂⦄, X.step s₁ i s₂ → X.obs s₁ = R.Y.obs y₁ → X.obs s₂ = R.Y.obs y₂ →
      (R.truth y₁)⁻¹ * R.truth y₂ = (P.value s₁)⁻¹ * P.value s₂

/-- Discrepancy between the natural translation and the rival's own predicate is
constant on each weak component of `R.Y` under increment faithfulness. -/
theorem rival_discrepancy_constant {P : Latent X G} {T : Translator X G} (hT : Translates P T)
    (R : Rival X G) (hI : IncrementFaithful P R) {y₁ y₂ : R.Y.State}
    (h : Relation.EqvGen (fun u v => ∃ i, R.Y.step u i v) y₁ y₂) :
    T R.Y R.adequate y₁ * (R.truth y₁)⁻¹ = T R.Y R.adequate y₂ * (R.truth y₂)⁻¹ := by
  induction h with
  | rel u v e =>
    obtain ⟨i, hi⟩ := e
    obtain ⟨s₁, s₂, hs, hs₁, hs₂⟩ := R.adequate.2.trial ⟨u, v, hi, rfl, rfl⟩
    have h1 := translates_eval_eq hT (h := R.adequate) hs₁
    have h2 := translates_eval_eq hT (h := R.adequate) hs₂
    have hinc := hI hi hs hs₁ hs₂
    rw [h1, h2]
    have key : P.value s₂ = P.value s₁ * ((R.truth u)⁻¹ * R.truth v) := by
      rw [hinc, mul_inv_cancel_left]
    rw [key, mul_assoc, mul_inv_cancel_right]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih jk => exact ih.trans jk

/-- Semantic identification without any state-correspondence map: under sparse
anchor agreement and intervention-increment faithfulness, natural transport
recovers the rival's own physical truth predicate on every state. -/
theorem identifies_faithful_rival {P : Latent X G} {T : Translator X G} (hT : Translates P T)
    (R : Rival X G) (hA : AnchorProtocol P R) (hI : IncrementFaithful P R) (y : R.Y.State) :
    T R.Y R.adequate y = R.truth y := by
  obtain ⟨a, ha, hwalk⟩ := hA.reaches y
  obtain ⟨s, -, hs_obs, hs_val⟩ := hA.matches_pin a ha
  have hconst := rival_discrepancy_constant hT R hI hwalk
  rw [translates_eval_eq hT hs_obs, hs_val, mul_inv_cancel] at hconst
  exact mul_inv_eq_one.mp hconst.symm

/-- End-to-end version driven by triviality of the Čech obstruction. -/
theorem identifies_faithful_rival_of_H1 {K : Type*} (P : Latent X G) (A : Atlas X K)
    (p : P.Frames A) (h1 : P.obstruction A p = 1) :
    ∃! T, Translates P T ∧
      ∀ R : Rival X G, AnchorProtocol P R → IncrementFaithful P R →
        ∀ y, T R.Y R.adequate y = R.truth y := by
  obtain ⟨T, hT, huniq⟩ := (P.translation_iff_H1 A p).mpr h1
  exact ⟨T, ⟨hT, fun R hA hI => identifies_faithful_rival hT R hA hI⟩,
    fun U hU => huniq U hU.1⟩

/-- Left-shifting a rival's truth predicate by a constant group element. -/
def Rival.shift (R : Rival X G) (g : G) : Rival X G where
  Y := R.Y
  adequate := R.adequate
  truth y := g * R.truth y

/-- Withdrawing the anchor protocol leaves every left-shifted rival empirically
adequate and increment-faithful. -/
theorem shift_incrementFaithful (P : Latent X G) (R : Rival X G)
    (hI : IncrementFaithful P R) (g : G) : IncrementFaithful P (R.shift g) := by
  intro y₁ i y₂ hy s₁ s₂ hs hs₁ hs₂
  change (g * R.truth y₁)⁻¹ * (g * R.truth y₂) = (P.value s₁)⁻¹ * P.value s₂
  rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹ g, inv_mul_cancel, one_mul]
  exact hI hy hs hs₁ hs₂

/-- Every nonidentity shift disagrees with the original rival predicate on every state. -/
theorem shift_disagrees (R : Rival X G) {g : G} (hg : g ≠ 1) (y : R.Y.State) :
    (R.shift g).truth y ≠ R.truth y := by
  intro h
  have : g * R.truth y = 1 * R.truth y := by simpa [Rival.shift] using h
  exact hg (mul_right_cancel this)

/-- Distinct group elements produce distinct indistinguishable truth predicates
when `R.Y` has at least one state (`|G|`-fold ambiguity without anchors). -/
theorem shift_injective (R : Rival X G) [Nonempty R.Y.State] :
    Function.Injective (fun (g : G) (y : R.Y.State) => (R.shift g).truth y) := by
  intro g₁ g₂ h
  obtain ⟨y⟩ := ‹Nonempty R.Y.State›
  exact mul_right_cancel (congrFun h y)

end Grounding
