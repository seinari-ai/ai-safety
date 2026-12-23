import Grounding.Obstruction
import Mathlib.SetTheory.Cardinal.Finite

/-! Exact anchored gain-graph presentation of elementary Čech `H¹`,
functorial pullback under observation refinement, exact characterization of
realizable classes for general recurrent lifts, and direct spanning-tree
normalization (anchored cycle-rank benchmark). -/

open CategoryTheory Opposite CategoryTheory.PresheafOfGroups
namespace Grounding
open WorldModelSite

variable {I O O₁ O₂ O₃ G : Type} {X : WorldModelSite I O}

/-- A causal model together with a sparse pin predicate meeting every weak component.
All targets sharing `(X, S)` use definitionally identical calibration sheaves. -/
structure Pinned (X : WorldModelSite I O) where
  pin : X.State → Prop
  reaches : ∀ t, ∃ s, pin s ∧ Relation.EqvGen (fun u v => ∃ a, X.step u a v) s t

abbrev Edge (X : WorldModelSite I O) := {e : O × I × O // X.Trial e.1 e.2.1 e.2.2}

def Edge.src (e : Edge X) : X.Point :=
  ⟨e.val.1, by obtain ⟨s, _, _, hs, _⟩ := e.property; exact ⟨s, hs⟩⟩

def Edge.tgt (e : Edge X) : X.Point :=
  ⟨e.val.2.2, by obtain ⟨_, t, _, _, ht⟩ := e.property; exact ⟨t, ht⟩⟩

namespace Pinned

def target (S : Pinned X) (v : X.State → G) : Latent X G where
  value := v
  pin := S.pin
  reaches := S.reaches

def isPinObs (S : Pinned X) (x : O) : Prop := ∃ s, S.pin s ∧ X.obs s = x

variable [Group G]

abbrev gauges (S : Pinned X) (G : Type) [Group G] := (S.target (1 : X.State → G)).gauges
abbrev ElemCocycle (S : Pinned X) (G : Type) [Group G] := OneCocycle (S.gauges G) (elementary X).U
abbrev ElemH1 (S : Pinned X) (G : Type) [Group G] := H1 (S.gauges G) (elementary X).U

/-- A cohomology class is realizable if it arises as the obstruction of some
locally soluble latent target with the given pin predicate. -/
def Realizable (S : Pinned X) (c : S.ElemH1 G) : Prop :=
  ∃ (v : X.State → G) (p : (S.target v).Frames (elementary X)),
    (S.target v).obstruction (elementary X) p = c

/-- Admissible observed gains: `1` on displayed self-loops and edges joining two pinned readings. -/
structure Gain (S : Pinned X) (G : Type) [Group G] where
  val : Edge X → G
  loop_one : ∀ e : Edge X, e.val.1 = e.val.2.2 → val e = 1
  pin_one : ∀ e : Edge X, S.isPinObs e.val.1 → S.isPinObs e.val.2.2 → val e = 1

@[ext]
theorem Gain.ext {S : Pinned X} {α β : Gain S G} (h : ∀ e, α.val e = β.val e) : α = β := by
  cases α; cases β; congr; exact funext h

def Gain.one (S : Pinned X) (G : Type) [Group G] : Gain S G where
  val _ := 1
  loop_one _ _ := rfl
  pin_one _ _ _ := rfl

abbrev Switching (S : Pinned X) (G : Type) [Group G] :=
  {f : X.Point → G // ∀ x : X.Point, S.isPinObs x.val → f x = 1}

def Gain.Equiv {S : Pinned X} (α β : Gain S G) : Prop :=
  ∃ f : Switching S G, ∀ e : Edge X, β.val e = f.val e.src * α.val e * (f.val e.tgt)⁻¹

def Gain.setoid (S : Pinned X) (G : Type) [Group G] : Setoid (Gain S G) where
  r := Gain.Equiv
  iseqv := {
    refl := fun α => ⟨⟨fun _ => 1, fun _ _ => rfl⟩, fun e => by simp⟩
    symm := by
      rintro α β ⟨f, hf⟩
      refine ⟨⟨fun x => (f.val x)⁻¹, fun x hx => by dsimp only; rw [f.property x hx, inv_one]⟩, fun e => ?_⟩
      dsimp only
      rw [hf e]
      simp [mul_assoc]
    trans := by
      rintro α β γ ⟨f, hf⟩ ⟨g, hg⟩
      refine ⟨⟨fun x => g.val x * f.val x,
        fun x hx => by dsimp only; rw [g.property x hx, f.property x hx, one_mul]⟩, fun e => ?_⟩
      dsimp only
      rw [hg e, hf e, mul_inv_rev]
      simp [mul_assoc]
  }

abbrev GainClass (S : Pinned X) (G : Type) [Group G] := Quotient (Gain.setoid S G)

instance (S : Pinned X) (G : Type) [Group G] : One (GainClass S G) := ⟨⟦Gain.one S G⟧⟩

/-! ### Part 1: Exact graph-gain equivalence `S.ElemH1 G ≃ GainClass S G` -/

private def arcSrcHom (e : Edge X) : point e.val.1 ⟶ probe (.inr e) :=
  pointIn ⟨false, rfl⟩

private def arcTgtHom (e : Edge X) : point e.val.2.2 ⟶ probe (.inr e) :=
  pointIn ⟨true, rfl⟩

private def ptIdHom (x : X.Point) : point x.val ⟶ probe (.inl x) :=
  pointIn ⟨(), rfl⟩

def leftVal {S : Pinned X} (γ : S.ElemCocycle G) (e : Edge X) : G :=
  (γ.ev (.inr e) (.inl e.src) (arcSrcHom e) (ptIdHom e.src)).val ((point e.val.1).view ())

def rightVal {S : Pinned X} (γ : S.ElemCocycle G) (e : Edge X) : G :=
  (γ.ev (.inr e) (.inl e.tgt) (arcTgtHom e) (ptIdHom e.tgt)).val ((point e.val.2.2).view ())

theorem leftVal_pin {S : Pinned X} (γ : S.ElemCocycle G) (e : Edge X) (h : S.isPinObs e.val.1) :
    leftVal γ e = 1 := by
  obtain ⟨s, hs, hobs⟩ := h
  exact (γ.ev (.inr e) (.inl e.src) (arcSrcHom e) (ptIdHom e.src)).property.1
    ((point e.val.1).view ()) s hs hobs

theorem rightVal_pin {S : Pinned X} (γ : S.ElemCocycle G) (e : Edge X) (h : S.isPinObs e.val.2.2) :
    rightVal γ e = 1 := by
  obtain ⟨s, hs, hobs⟩ := h
  exact (γ.ev (.inr e) (.inl e.tgt) (arcTgtHom e) (ptIdHom e.tgt)).property.1
    ((point e.val.2.2).view ()) s hs hobs

theorem leftVal_eq_rightVal_of_loop {S : Pinned X} (γ : S.ElemCocycle G) (e : Edge X)
    (h : e.val.1 = e.val.2.2) : leftVal γ e = rightVal γ e := by
  rcases e with ⟨⟨x, a, y⟩, he⟩
  dsimp at h
  subst h
  unfold leftVal rightVal
  have hs : arcSrcHom (⟨(x, a, x), he⟩ : Edge X) = arcTgtHom (⟨(x, a, x), he⟩ : Edge X) :=
    Subsingleton.elim _ _
  rw [hs]
  rfl

def gainOf {S : Pinned X} (γ : S.ElemCocycle G) : Gain S G where
  val e := (leftVal γ e)⁻¹ * rightVal γ e
  loop_one e h := by
    rw [leftVal_eq_rightVal_of_loop γ e h, inv_mul_cancel]
  pin_one e hx hy := by
    rw [leftVal_pin γ e hx, rightVal_pin γ e hy, inv_one, one_mul]

private theorem arc_gauge_const {S : Pinned X} (e : Edge X)
    (c : (S.target (1 : X.State → G)).gauge (probe (.inr e))) :
    c.val ((probe (.inr e)).view false) = c.val ((probe (.inr e)).view true) :=
  c.property.2 ((probe (.inr e)).view false) ((probe (.inr e)).view true) e.val.2.1 (arc_trial _ _ _)

theorem gainOf_cohomologous {S : Pinned X} {γ δ : S.ElemCocycle G} (h : γ.IsCohomologous δ) :
    Gain.Equiv (gainOf γ) (gainOf δ) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨⟨fun x => (c (.inl x)).val ((point x.val).view ()), fun x hx => by
    obtain ⟨s, hs, hobs⟩ := hx
    exact (c (.inl x)).property.1 ((point x.val).view ()) s hs hobs⟩, fun e => ?_⟩
  have hl := congrArg (fun z : (S.target (1 : X.State → G)).gauge (point e.val.1) =>
    z.val ((point e.val.1).view ())) (hc (.inr e) (.inl e.src) (arcSrcHom e) (ptIdHom e.src))
  have hr := congrArg (fun z : (S.target (1 : X.State → G)).gauge (point e.val.2.2) =>
    z.val ((point e.val.2.2).view ())) (hc (.inr e) (.inl e.tgt) (arcTgtHom e) (ptIdHom e.tgt))
  have hconst : (c (.inr e)).val (push (arcSrcHom e) ((point e.val.1).view ())) =
      (c (.inr e)).val (push (arcTgtHom e) ((point e.val.2.2).view ())) := arc_gauge_const e (c (.inr e))
  set g := (c (.inr e)).val (push (arcSrcHom e) ((point e.val.1).view ()))
  set fx := (c (.inl e.src)).val ((point e.val.1).view ())
  set fy := (c (.inl e.tgt)).val ((point e.val.2.2).view ())
  change g * leftVal γ e = leftVal δ e * fx at hl
  change (c (.inr e)).val (push (arcTgtHom e) ((point e.val.2.2).view ())) * rightVal γ e =
    rightVal δ e * fy at hr
  rw [← hconst] at hr
  have hl_eq : leftVal δ e = g * leftVal γ e * fx⁻¹ := eq_mul_inv_of_mul_eq hl.symm
  have hr_eq : rightVal δ e = g * rightVal γ e * fy⁻¹ := eq_mul_inv_of_mul_eq hr.symm
  change (leftVal δ e)⁻¹ * rightVal δ e = fx * ((leftVal γ e)⁻¹ * rightVal γ e) * fy⁻¹
  rw [hl_eq, hr_eq]
  simp [mul_assoc]

section ClassicalGain
open scoped Classical

noncomputable def canonLeft {S : Pinned X} (α : Gain S G) (e : Edge X) : G :=
  if S.isPinObs e.val.2.2 ∧ ¬ S.isPinObs e.val.1 then (α.val e)⁻¹ else 1

noncomputable def canonRight {S : Pinned X} (α : Gain S G) (e : Edge X) : G :=
  if S.isPinObs e.val.2.2 then 1 else α.val e

theorem canonLeft_pin {S : Pinned X} (α : Gain S G) (e : Edge X) (h : S.isPinObs e.val.1) :
    canonLeft α e = 1 := by
  unfold canonLeft; simp [h]

theorem canonRight_pin {S : Pinned X} (α : Gain S G) (e : Edge X) (h : S.isPinObs e.val.2.2) :
    canonRight α e = 1 := by
  unfold canonRight; simp [h]

theorem canon_loop {S : Pinned X} (α : Gain S G) (e : Edge X) (h : e.val.1 = e.val.2.2) :
    canonLeft α e = canonRight α e := by
  unfold canonLeft canonRight
  by_cases hp : S.isPinObs e.val.2.2
  · have hp1 : S.isPinObs e.val.1 := h ▸ hp
    simp [hp, hp1]
  · simp [hp, α.loop_one e h]

theorem canon_ratio {S : Pinned X} (α : Gain S G) (e : Edge X) :
    (canonLeft α e)⁻¹ * canonRight α e = α.val e := by
  unfold canonLeft canonRight
  by_cases hy : S.isPinObs e.val.2.2
  · by_cases hx : S.isPinObs e.val.1
    · simp [hy, hx, α.pin_one e hx hy]
    · simp [hy, hx]
  · simp [hy]

private noncomputable def chartVal {S : Pinned X} (α : Gain S G) : Test X → O → G
  | .inl _, _ => 1
  | .inr e, x => if x = e.val.1 then canonLeft α e else canonRight α e

private theorem chartVal_src {S : Pinned X} (α : Gain S G) (e : Edge X) :
    chartVal α (.inr e) e.val.1 = canonLeft α e := by
  simp [chartVal]

private theorem chartVal_tgt {S : Pinned X} (α : Gain S G) (e : Edge X) :
    chartVal α (.inr e) e.val.2.2 = canonRight α e := by
  dsimp only [chartVal]
  split_ifs with h
  · exact canon_loop α e h.symm
  · rfl

private theorem chartVal_pin {S : Pinned X} (α : Gain S G) (i : Test X) (x : O)
    (hx : (probe i).Sees x) (hp : S.isPinObs x) : chartVal α i x = 1 := by
  cases i with
  | inl _ => rfl
  | inr e =>
    obtain ⟨b, hb⟩ := hx
    cases b
    · change e.val.1 = x at hb
      subst hb
      rw [chartVal_src]
      exact canonLeft_pin α e hp
    · change e.val.2.2 = x at hb
      subst hb
      rw [chartVal_tgt]
      exact canonRight_pin α e hp

private theorem probe_trial_eq {i j : Test X} {x y : O} {a : I}
    (hi : (probe i).Trial x a y) (hj : (probe j).Trial x a y) : i = j := by
  have aux : ∀ (k : Test X), (probe k).Trial x a y →
      ∃ e : Edge X, k = .inr e ∧ e.val = (x, a, y) := by
    intro k hk
    cases k with
    | inl _ =>
      obtain ⟨_, _, hst, _, _⟩ := hk
      exact False.elim hst
    | inr e =>
      obtain ⟨u, v, ⟨rfl, rfl, rfl⟩, hu, hv⟩ := hk
      exact ⟨e, rfl, Prod.ext hu (Prod.ext rfl hv)⟩
  obtain ⟨e₁, rfl, h1⟩ := aux i hi
  obtain ⟨e₂, rfl, h2⟩ := aux j hj
  exact congrArg Sum.inr (Subtype.ext (h1.trans h2.symm))

noncomputable def cocycleOf {S : Pinned X} (α : Gain S G) : S.ElemCocycle G where
  ev i j T a b := by
    refine ⟨fun z => chartVal α i z.val * (chartVal α j z.val)⁻¹, ?_, ?_⟩
    · intro z s hs hobs
      dsimp only
      have hp : S.isPinObs z.val := ⟨s, hs, hobs⟩
      rw [chartVal_pin α i z.val ((leOfHom a).sees z.property) hp,
          chartVal_pin α j z.val ((leOfHom b).sees z.property) hp, inv_one, one_mul]
    · intro x y m htr
      have hij : i = j := probe_trial_eq ((leOfHom a).trial htr) ((leOfHom b).trial htr)
      subst hij
      change chartVal α i x.val * (chartVal α i x.val)⁻¹ = chartVal α i y.val * (chartVal α i y.val)⁻¹
      rw [mul_inv_cancel, mul_inv_cancel]
  ev_precomp _ _ _ _ _ _ _ := rfl
  ev_trans i j k T a b c := by
    apply Subtype.ext; funext z
    change (chartVal α i z.val * (chartVal α j z.val)⁻¹) *
        (chartVal α j z.val * (chartVal α k z.val)⁻¹) =
      chartVal α i z.val * (chartVal α k z.val)⁻¹
    rw [← mul_assoc, inv_mul_cancel_right]

theorem gainOf_cocycleOf {S : Pinned X} (α : Gain S G) : gainOf (cocycleOf α) = α := by
  ext e
  change (chartVal α (.inr e) e.val.1 * (1 : G)⁻¹)⁻¹ *
      (chartVal α (.inr e) e.val.2.2 * (1 : G)⁻¹) = α.val e
  rw [inv_one, mul_one, mul_one, chartVal_src, chartVal_tgt, canon_ratio]

private noncomputable def ptVal {S : Pinned X} (γ : S.ElemCocycle G) : Test X → O → G
  | .inl _, _ => 1
  | .inr e, z => if z = e.val.1 then leftVal γ e else rightVal γ e

private theorem eval_via_point {S : Pinned X} (γ : S.ElemCocycle G)
    (i : Test X) (z : X.Point) (hz : (probe i).Sees z.val) :
    (γ.ev i (.inl z) (pointIn hz) (ptIdHom z)).val ((point z.val).view ()) = ptVal γ i z.val := by
  cases i with
  | inl w =>
    have hw : w = z := by
      obtain ⟨_, h⟩ := hz
      exact Subtype.ext h
    subst hw
    let p : point w.val ⟶ (elementary X).U (.inl w) := ptIdHom w
    have h1 : (pointIn hz : point w.val ⟶ (elementary X).U (.inl w)) = p := Subsingleton.elim _ _
    change (γ.ev (.inl w) (.inl w) (pointIn hz) p).val ((point w.val).view ()) = 1
    rw [h1, OneCocycle.ev_refl]
    rfl
  | inr e =>
    dsimp only [ptVal]
    obtain ⟨b, hb⟩ := hz
    cases b
    · change e.val.1 = z.val at hb
      have hz' : z = Edge.src e := Subtype.ext hb.symm
      subst hz'
      have hite : (if (Edge.src e).val = e.val.1 then leftVal γ e else rightVal γ e) = leftVal γ e :=
        if_pos rfl
      rw [hite]
      unfold leftVal
      congr 2
    · change e.val.2.2 = z.val at hb
      have hz' : z = Edge.tgt e := Subtype.ext hb.symm
      subst hz'
      have hright : (γ.ev (.inr e) (.inl (Edge.tgt e)) (pointIn ⟨true, hb⟩) (ptIdHom (Edge.tgt e))).val
          ((point (Edge.tgt e).val).view ()) = rightVal γ e := by
        unfold rightVal; congr 2
      rw [hright]
      split_ifs with h
      · exact (leftVal_eq_rightVal_of_loop γ e h.symm).symm
      · rfl

theorem cocycleOf_equiv {S : Pinned X} {α β : Gain S G} (h : Gain.Equiv α β) :
    (cocycleOf α).IsCohomologous (cocycleOf β) := by
  obtain ⟨f, hf⟩ := h
  have edge_eq (e : Edge X) :
      canonLeft β e * f.val (Edge.src e) * (canonLeft α e)⁻¹ =
      canonRight β e * f.val (Edge.tgt e) * (canonRight α e)⁻¹ := by
    have h1 := hf e
    rw [← canon_ratio α e, ← canon_ratio β e] at h1
    have h2 : canonLeft β e * (f.val (Edge.src e) * ((canonLeft α e)⁻¹ * canonRight α e) * (f.val (Edge.tgt e))⁻¹) =
        canonRight β e := by
      rw [← h1, mul_inv_cancel_left]
    calc
      canonLeft β e * f.val (Edge.src e) * (canonLeft α e)⁻¹
          = canonLeft β e * (f.val (Edge.src e) * ((canonLeft α e)⁻¹ * canonRight α e) * (f.val (Edge.tgt e))⁻¹) *
            f.val (Edge.tgt e) * (canonRight α e)⁻¹ := by simp [mul_assoc]
      _ = canonRight β e * f.val (Edge.tgt e) * (canonRight α e)⁻¹ := by rw [h2]
  let c : ZeroCochain (S.gauges G) (elementary X).U := fun i =>
    match i with
    | .inl x => ⟨fun _ => f.val x, fun z s hs hobs => by
        dsimp only
        have hx : z.val = x.val := by obtain ⟨_, hz⟩ := z.property; exact hz.symm
        exact f.property x ⟨s, hs, hobs.trans hx⟩,
        fun _ _ _ htr => by obtain ⟨_, _, hst, _, _⟩ := htr; exact False.elim hst⟩
    | .inr e => ⟨fun _ => canonLeft β e * f.val (Edge.src e) * (canonLeft α e)⁻¹, by
        intro z s hs hobs
        dsimp only
        obtain ⟨b, hb⟩ := z.property
        cases b
        · change e.val.1 = z.val at hb
          have hp : S.isPinObs e.val.1 := ⟨s, hs, hobs.trans hb.symm⟩
          rw [canonLeft_pin β e hp, f.property (Edge.src e) hp, canonLeft_pin α e hp, inv_one, one_mul, one_mul]
        · change e.val.2.2 = z.val at hb
          have hp : S.isPinObs e.val.2.2 := ⟨s, hs, hobs.trans hb.symm⟩
          rw [edge_eq e, canonRight_pin β e hp, f.property (Edge.tgt e) hp, canonRight_pin α e hp,
            inv_one, one_mul, one_mul],
        fun _ _ _ _ => rfl⟩
  have hc_val (i : Test X) (z : X.Point) (hz : (probe i).Sees z.val) :
      (c i).val ⟨z.val, hz⟩ * chartVal α i z.val = chartVal β i z.val * f.val z := by
    cases i with
    | inl x =>
      have hx : x = z := by obtain ⟨_, h⟩ := hz; exact Subtype.ext h
      subst hx
      simp [c, chartVal]
    | inr e =>
      obtain ⟨b, hb⟩ := hz
      cases b
      · change e.val.1 = z.val at hb
        have hz' : z = Edge.src e := Subtype.ext hb.symm
        subst hz'
        change (canonLeft β e * f.val (Edge.src e) * (canonLeft α e)⁻¹) * chartVal α (.inr e) e.val.1 =
          chartVal β (.inr e) e.val.1 * f.val (Edge.src e)
        rw [chartVal_src, chartVal_src, inv_mul_cancel_right]
      · change e.val.2.2 = z.val at hb
        have hz' : z = Edge.tgt e := Subtype.ext hb.symm
        subst hz'
        change (canonLeft β e * f.val (Edge.src e) * (canonLeft α e)⁻¹) * chartVal α (.inr e) e.val.2.2 =
          chartVal β (.inr e) e.val.2.2 * f.val (Edge.tgt e)
        rw [edge_eq e, chartVal_tgt, chartVal_tgt, inv_mul_cancel_right]
  refine ⟨c, fun i j T a b => ?_⟩
  apply Subtype.ext; funext z
  let zX : X.Point := ⟨z.val, (leOfHom ((elementary X).π i)).sees ((leOfHom a).sees z.property)⟩
  have hza : (probe i).Sees z.val := (leOfHom a).sees z.property
  have hzb : (probe j).Sees z.val := (leOfHom b).sees z.property
  have hci := hc_val i zX hza
  have hcj := hc_val j zX hzb
  change (c i).val ⟨zX.val, hza⟩ * (chartVal α i zX.val * (chartVal α j zX.val)⁻¹) =
    chartVal β i zX.val * (chartVal β j zX.val)⁻¹ * (c j).val ⟨zX.val, hzb⟩
  have hcj' : (chartVal α j zX.val)⁻¹ = (f.val zX)⁻¹ * (chartVal β j zX.val)⁻¹ * (c j).val ⟨zX.val, hzb⟩ := by
    calc
      (chartVal α j zX.val)⁻¹
          = (f.val zX)⁻¹ * (chartVal β j zX.val)⁻¹ * (chartVal β j zX.val * f.val zX) *
            (chartVal α j zX.val)⁻¹ := by simp [mul_assoc]
      _ = (f.val zX)⁻¹ * (chartVal β j zX.val)⁻¹ * ((c j).val ⟨zX.val, hzb⟩ * chartVal α j zX.val) *
            (chartVal α j zX.val)⁻¹ := by rw [← hcj]
      _ = (f.val zX)⁻¹ * (chartVal β j zX.val)⁻¹ * (c j).val ⟨zX.val, hzb⟩ := by simp [mul_assoc]
  rw [← mul_assoc, hci, hcj']
  simp [mul_assoc]

theorem cocycleOf_gainOf {S : Pinned X} (γ : S.ElemCocycle G) :
    (cocycleOf (gainOf γ)).IsCohomologous γ := by
  let α := gainOf γ
  have edge_eq (e : Edge X) :
      leftVal γ e * (canonLeft α e)⁻¹ = rightVal γ e * (canonRight α e)⁻¹ := by
    have hratio : (canonLeft α e)⁻¹ * canonRight α e = (leftVal γ e)⁻¹ * rightVal γ e :=
      canon_ratio α e
    calc
      leftVal γ e * (canonLeft α e)⁻¹
          = leftVal γ e * ((canonLeft α e)⁻¹ * canonRight α e) * (canonRight α e)⁻¹ := by
              simp [mul_assoc]
      _ = leftVal γ e * ((leftVal γ e)⁻¹ * rightVal γ e) * (canonRight α e)⁻¹ := by rw [hratio]
      _ = rightVal γ e * (canonRight α e)⁻¹ := by simp
  let c : ZeroCochain (S.gauges G) (elementary X).U := fun i =>
    match i with
    | .inl _ => 1
    | .inr e => ⟨fun _ => leftVal γ e * (canonLeft α e)⁻¹, by
        intro z s hs hobs
        dsimp only
        obtain ⟨b, hb⟩ := z.property
        cases b
        · change e.val.1 = z.val at hb
          have hp : S.isPinObs e.val.1 := ⟨s, hs, hobs.trans hb.symm⟩
          rw [leftVal_pin γ e hp, canonLeft_pin α e hp, inv_one, one_mul]
        · change e.val.2.2 = z.val at hb
          have hp : S.isPinObs e.val.2.2 := ⟨s, hs, hobs.trans hb.symm⟩
          rw [edge_eq e, rightVal_pin γ e hp, canonRight_pin α e hp, inv_one, one_mul],
        fun _ _ _ _ => rfl⟩
  have hc_pt (i : Test X) (z : X.Point) (hz : (probe i).Sees z.val) :
      (c i).val ⟨z.val, hz⟩ * chartVal α i z.val =
        (γ.ev i (.inl z) (pointIn hz) (ptIdHom z)).val ((point z.val).view ()) := by
    rw [eval_via_point γ i z hz]
    cases i with
    | inl x =>
      change (1 : G) * 1 = 1
      exact one_mul 1
    | inr e =>
      dsimp only [ptVal]
      obtain ⟨b, hb⟩ := hz
      cases b
      · change e.val.1 = z.val at hb
        have hz' : z = Edge.src e := Subtype.ext hb.symm
        subst hz'
        have hite : (if (Edge.src e).val = e.val.1 then leftVal γ e else rightVal γ e) = leftVal γ e :=
          if_pos rfl
        rw [hite]
        change (leftVal γ e * (canonLeft α e)⁻¹) * chartVal α (.inr e) e.val.1 = leftVal γ e
        rw [chartVal_src, inv_mul_cancel_right]
      · change e.val.2.2 = z.val at hb
        have hz' : z = Edge.tgt e := Subtype.ext hb.symm
        subst hz'
        split_ifs with h
        · change (leftVal γ e * (canonLeft α e)⁻¹) * chartVal α (.inr e) e.val.2.2 = leftVal γ e
          have he : e.val.2.2 = e.val.1 := h
          rw [he, chartVal_src, inv_mul_cancel_right]
        · change (leftVal γ e * (canonLeft α e)⁻¹) * chartVal α (.inr e) e.val.2.2 = rightVal γ e
          rw [edge_eq e, chartVal_tgt, inv_mul_cancel_right]
  refine ⟨c, fun i j T a b => ?_⟩
  apply Subtype.ext; funext z
  let zX : X.Point := ⟨z.val, (leOfHom ((elementary X).π i)).sees ((leOfHom a).sees z.property)⟩
  have hza : (probe i).Sees z.val := (leOfHom a).sees z.property
  have hzb : (probe j).Sees z.val := (leOfHom b).sees z.property
  have hpre : (γ.ev i j a b).val z =
      (γ.ev i j (pointIn hza) (pointIn hzb)).val ((point z.val).view ()) := by
    have ha : pointIn z.property ≫ a = pointIn hza := Subsingleton.elim _ _
    have hb : pointIn z.property ≫ b = pointIn hzb := Subsingleton.elim _ _
    have h := congrArg (fun g : (S.target (1 : X.State → G)).gauge (point z.val) =>
      g.val ((point z.val).view ())) (γ.ev_precomp i j (pointIn z.property) a b)
    rw [ha, hb] at h
    exact h
  have htr : (γ.ev i j (pointIn hza) (pointIn hzb)).val ((point z.val).view ()) *
      (γ.ev j (.inl zX) (pointIn hzb) (ptIdHom zX)).val ((point z.val).view ()) =
      (γ.ev i (.inl zX) (pointIn hza) (ptIdHom zX)).val ((point z.val).view ()) :=
    congrArg (fun g : (S.target (1 : X.State → G)).gauge (point z.val) =>
      g.val ((point z.val).view ()))
      (γ.ev_trans i j (.inl zX) (pointIn hza) (pointIn hzb) (ptIdHom zX))
  have hi := hc_pt i zX hza
  have hj := hc_pt j zX hzb
  change (c i).val ⟨zX.val, hza⟩ * (chartVal α i zX.val * (chartVal α j zX.val)⁻¹) =
    (γ.ev i j a b).val z * (c j).val ⟨zX.val, hzb⟩
  rw [hpre, ← mul_assoc, hi, ← htr]
  have hmul : (γ.ev j (.inl zX) (pointIn hzb) (ptIdHom zX)).val ((point z.val).view ()) *
      (chartVal α j zX.val)⁻¹ = (c j).val ⟨zX.val, hzb⟩ := by
    rw [← hj, mul_inv_cancel_right]
  rw [mul_assoc, hmul]

/-- Exact anchored gain-graph classification of elementary Čech `H¹` for arbitrary
relational models and arbitrary (possibly noncommutative) groups. -/
noncomputable def elemH1EquivGainClass (S : Pinned X) (G : Type) [Group G] :
    S.ElemH1 G ≃ GainClass S G where
  toFun := Quot.lift (fun γ => ⟦gainOf γ⟧) (fun _ _ h => Quotient.sound (gainOf_cohomologous h))
  invFun := Quotient.lift (fun α => (cocycleOf α).class)
    (fun _ _ h => OneCocycle.IsCohomologous.class_eq (cocycleOf_equiv h))
  left_inv c := Quot.inductionOn c fun γ =>
    OneCocycle.IsCohomologous.class_eq (cocycleOf_gainOf γ)
  right_inv q := Quotient.inductionOn q fun α => by
    change ⟦gainOf (cocycleOf α)⟧ = ⟦α⟧
    rw [gainOf_cocycleOf]

theorem elemH1EquivGainClass_one (S : Pinned X) (G : Type) [Group G] :
    S.elemH1EquivGainClass G 1 = 1 := by
  change ⟦gainOf (1 : S.ElemCocycle G)⟧ = ⟦Gain.one S G⟧
  congr 1
  ext e
  change (1 : G)⁻¹ * 1 = 1
  simp

end ClassicalGain

/-! ### Part 2: Walks, holonomy, and gauge invariance -/

inductive ObsWalk (X : WorldModelSite I O) : X.Point → X.Point → Type
  | nil {x : X.Point} : ObsWalk X x x
  | fwd {x y z : X.Point} (e : Edge X) (hx : e.src = x) (hy : e.tgt = y)
      (w : ObsWalk X y z) : ObsWalk X x z
  | bwd {x y z : X.Point} (e : Edge X) (hy : e.src = y) (hx : e.tgt = x)
      (w : ObsWalk X y z) : ObsWalk X x z

def ObsWalk.append {x y z : X.Point} : ObsWalk X x y → ObsWalk X y z → ObsWalk X x z
  | .nil, w₂ => w₂
  | .fwd e hx hy w₁, w₂ => .fwd e hx hy (w₁.append w₂)
  | .bwd e hy hx w₁, w₂ => .bwd e hy hx (w₁.append w₂)

def ObsWalk.reverse {x y : X.Point} : ObsWalk X x y → ObsWalk X y x
  | .nil => .nil
  | .fwd e hx hy w => w.reverse.append (.bwd e hx hy .nil)
  | .bwd e hy hx w => w.reverse.append (.fwd e hy hx .nil)

def ObsWalk.hol {S : Pinned X} (α : Gain S G) : ∀ {x y : X.Point}, ObsWalk X x y → G
  | _, _, .nil => 1
  | _, _, .fwd e _ _ w => α.val e * w.hol α
  | _, _, .bwd e _ _ w => (α.val e)⁻¹ * w.hol α

theorem ObsWalk.hol_append {S : Pinned X} (α : Gain S G) {x y z : X.Point}
    (w₁ : ObsWalk X x y) (w₂ : ObsWalk X y z) :
    (w₁.append w₂).hol α = w₁.hol α * w₂.hol α := by
  induction w₁ with
  | nil => simp [ObsWalk.append, ObsWalk.hol]
  | fwd e hx hy w ih => simp [ObsWalk.append, ObsWalk.hol, ih, mul_assoc]
  | bwd e hy hx w ih => simp [ObsWalk.append, ObsWalk.hol, ih, mul_assoc]

theorem ObsWalk.hol_reverse {S : Pinned X} (α : Gain S G) {x y : X.Point}
    (w : ObsWalk X x y) : w.reverse.hol α = (w.hol α)⁻¹ := by
  induction w with
  | nil => simp [ObsWalk.reverse, ObsWalk.hol]
  | fwd e hx hy w ih =>
    simp [ObsWalk.reverse, ObsWalk.hol_append, ObsWalk.hol, ih]
  | bwd e hy hx w ih =>
    simp [ObsWalk.reverse, ObsWalk.hol_append, ObsWalk.hol, ih]

theorem ObsWalk.hol_switch {S : Pinned X} {α β : Gain S G} (f : Switching S G)
    (hf : ∀ e : Edge X, β.val e = f.val e.src * α.val e * (f.val e.tgt)⁻¹)
    {x y : X.Point} (w : ObsWalk X x y) :
    w.hol β = f.val x * w.hol α * (f.val y)⁻¹ := by
  induction w with
  | nil => simp [ObsWalk.hol]
  | fwd e hx hy w ih =>
    subst hx; subst hy
    simp only [ObsWalk.hol, hf e, ih]
    simp [mul_assoc]
  | bwd e hy hx w ih =>
    subst hx; subst hy
    simp only [ObsWalk.hol, hf e, ih]
    simp [mul_assoc]

theorem ObsWalk.hol_pin_invariant {S : Pinned X} {α β : Gain S G} (h : Gain.Equiv α β)
    {x y : X.Point} (hx : S.isPinObs x.val) (hy : S.isPinObs y.val) (w : ObsWalk X x y) :
    w.hol β = w.hol α := by
  obtain ⟨f, hf⟩ := h
  rw [w.hol_switch f hf, f.property x hx, f.property y hy, one_mul, inv_one, mul_one]

/-- Pin-to-pin holonomy is a strict gauge-invariant of the cohomology class. -/
noncomputable def ObsWalk.classHol {S : Pinned X} (c : S.ElemH1 G)
    {x y : X.Point} (hx : S.isPinObs x.val) (hy : S.isPinObs y.val) (w : ObsWalk X x y) : G :=
  Quotient.liftOn (S.elemH1EquivGainClass G c) (fun α => w.hol α)
    (fun _ _ h => (w.hol_pin_invariant h hx hy).symm)

theorem ObsWalk.hol_one {S : Pinned X} {x y : X.Point} (w : ObsWalk X x y) :
    w.hol (Gain.one S G) = 1 := by
  induction w with
  | nil => rfl
  | fwd _ _ _ w ih => change (1 : G) * w.hol (Gain.one S G) = 1; rw [ih, one_mul]
  | bwd _ _ _ w ih => change (1 : G)⁻¹ * w.hol (Gain.one S G) = 1; rw [ih, inv_one, one_mul]

theorem ObsWalk.classHol_one {S : Pinned X} {x y : X.Point}
    (hx : S.isPinObs x.val) (hy : S.isPinObs y.val) (w : ObsWalk X x y) :
    w.classHol (S := S) (1 : S.ElemH1 G) hx hy = 1 := by
  unfold ObsWalk.classHol
  rw [S.elemH1EquivGainClass_one]
  exact w.hol_one

inductive LatWalk (X : WorldModelSite I O) : X.State → X.State → Type
  | nil {s : X.State} : LatWalk X s s
  | fwd {s t u : X.State} {a : I} (h : X.step s a t) (w : LatWalk X t u) : LatWalk X s u
  | bwd {s t u : X.State} {a : I} (h : X.step t a s) (w : LatWalk X t u) : LatWalk X s u

def LatWalk.append {s t u : X.State} : LatWalk X s t → LatWalk X t u → LatWalk X s u
  | .nil, w₂ => w₂
  | .fwd h w₁, w₂ => .fwd h (w₁.append w₂)
  | .bwd h w₁, w₂ => .bwd h (w₁.append w₂)

def LatWalk.reverse {s t : X.State} : LatWalk X s t → LatWalk X t s
  | .nil => .nil
  | .fwd h w => w.reverse.append (.bwd h .nil)
  | .bwd h w => w.reverse.append (.fwd h .nil)

theorem LatWalk.nonempty_of_eqvGen {s t : X.State}
    (h : Relation.EqvGen (fun u v => ∃ a, X.step u a v) s t) : Nonempty (LatWalk X s t) := by
  induction h with
  | rel _ _ e => obtain ⟨_, ha⟩ := e; exact ⟨.fwd ha .nil⟩
  | refl => exact ⟨.nil⟩
  | symm _ _ _ ih => obtain ⟨w⟩ := ih; exact ⟨w.reverse⟩
  | trans _ _ _ _ _ ih₁ ih₂ =>
    obtain ⟨w₁⟩ := ih₁; obtain ⟨w₂⟩ := ih₂; exact ⟨w₁.append w₂⟩

def LatWalk.project : ∀ {s t : X.State}, LatWalk X s t → ObsWalk X (X.view s) (X.view t)
  | _, _, .nil => .nil
  | _, _, .fwd (s := s) (t := t) (a := a) h w =>
    .fwd ⟨(X.obs s, a, X.obs t), ⟨s, t, h, rfl, rfl⟩⟩ rfl rfl w.project
  | _, _, .bwd (s := s) (t := t) (a := a) h w =>
    .bwd ⟨(X.obs t, a, X.obs s), ⟨t, s, h, rfl, rfl⟩⟩ rfl rfl w.project

theorem gain_equiv_one_iff_pin_holonomy {S : Pinned X} (α : Gain S G) :
    Gain.Equiv α (Gain.one S G) ↔
      ∀ (x y : X.Point), S.isPinObs x.val → S.isPinObs y.val →
        ∀ w : ObsWalk X x y, w.hol α = 1 := by
  constructor
  · intro h x y hx hy w
    rw [← w.hol_pin_invariant h hx hy]
    exact w.hol_one
  · intro hhol
    have reachObs (x : X.Point) : ∃ (x₀ : X.Point), S.isPinObs x₀.val ∧ Nonempty (ObsWalk X x₀ x) := by
      obtain ⟨t, ht⟩ := x.property
      obtain ⟨s, hs, hrel⟩ := S.reaches t
      obtain ⟨w⟩ := LatWalk.nonempty_of_eqvGen hrel
      refine ⟨X.view s, ⟨s, hs, rfl⟩, ?_⟩
      have hx : X.view t = x := Subtype.ext ht
      rw [← hx]
      exact ⟨w.project⟩
    choose x₀ hx₀ hw₀ using reachObs
    let fVal (x : X.Point) : G := (hw₀ x).some.hol α
    have f_eq {x₀' x : X.Point} (hx₀' : S.isPinObs x₀'.val) (w : ObsWalk X x₀' x) :
        fVal x = w.hol α := by
      have hcomb := hhol (x₀ x) x₀' (hx₀ x) hx₀' ((hw₀ x).some.append w.reverse)
      rw [ObsWalk.hol_append, ObsWalk.hol_reverse] at hcomb
      exact mul_inv_eq_one.mp hcomb
    refine ⟨⟨fVal, fun x hx => ?_⟩, fun e => ?_⟩
    · exact f_eq hx .nil
    · have hsrc := f_eq (hx₀ e.src) (hw₀ e.src).some
      have htgt := f_eq (hx₀ e.src) ((hw₀ e.src).some.append (.fwd e rfl rfl .nil))
      change (1 : G) = fVal e.src * α.val e * (fVal e.tgt)⁻¹
      rw [htgt, ObsWalk.hol_append, ObsWalk.hol, ObsWalk.hol, mul_one, ← hsrc, mul_inv_cancel]

/-! ### Part 3: Observation coarsening, functorial pullback, and exact realizability -/

def coarsenModel (X : WorldModelSite I O₁) (q : O₁ → O₂) : WorldModelSite I O₂ where
  State := X.State
  obs s := q (X.obs s)
  step := X.step

def coarsen (S : Pinned X) (q : O → O₂) : Pinned (coarsenModel X q) where
  pin := S.pin
  reaches := S.reaches

def fullModel (X : WorldModelSite I O) : WorldModelSite I X.State where
  State := X.State
  obs := id
  step := X.step

def full (S : Pinned X) : Pinned (fullModel X) where
  pin := S.pin
  reaches := S.reaches

def mapPoint {X : WorldModelSite I O₁} (q : O₁ → O₂) (x : X.Point) : (coarsenModel X q).Point :=
  ⟨q x.val, by obtain ⟨s, hs⟩ := x.property; exact ⟨s, congrArg q hs⟩⟩

def ObsWalk.map {X : WorldModelSite I O₁} (q : O₁ → O₂) :
    ∀ {x y : X.Point}, ObsWalk X x y → ObsWalk (coarsenModel X q) (mapPoint q x) (mapPoint q y)
  | _, _, .nil => .nil
  | _, _, .fwd (y := mid) e hx hy w =>
    let e' : Edge (coarsenModel X q) := ⟨(q e.val.1, e.val.2.1, q e.val.2.2), by
      obtain ⟨s, t, h, hs, ht⟩ := e.property
      exact ⟨s, t, h, congrArg q hs, congrArg q ht⟩⟩
    .fwd (y := mapPoint q mid) e'
      (Subtype.ext (congrArg q (congrArg Subtype.val hx)))
      (Subtype.ext (congrArg q (congrArg Subtype.val hy)))
      (w.map q)
  | _, _, .bwd (y := mid) e hy hx w =>
    let e' : Edge (coarsenModel X q) := ⟨(q e.val.1, e.val.2.1, q e.val.2.2), by
      obtain ⟨s, t, h, hs, ht⟩ := e.property
      exact ⟨s, t, h, congrArg q hs, congrArg q ht⟩⟩
    .bwd (y := mapPoint q mid) e'
      (Subtype.ext (congrArg q (congrArg Subtype.val hy)))
      (Subtype.ext (congrArg q (congrArg Subtype.val hx)))
      (w.map q)

def pullbackGain {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂)
    (α : Gain (S.coarsen q) G) : Gain S G where
  val e := α.val ⟨(q e.val.1, e.val.2.1, q e.val.2.2), by
    obtain ⟨s, t, h, hs, ht⟩ := e.property
    exact ⟨s, t, h, congrArg q hs, congrArg q ht⟩⟩
  loop_one e h := α.loop_one _ (congrArg q h)
  pin_one e hx hy := by
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨t, ht, hyt⟩ := hy
    exact α.pin_one _ ⟨s, hs, congrArg q hxs⟩ ⟨t, ht, congrArg q hyt⟩

theorem pullbackGain_equiv {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂)
    {α β : Gain (S.coarsen q) G} (h : Gain.Equiv α β) :
    Gain.Equiv (pullbackGain S q α) (pullbackGain S q β) := by
  obtain ⟨f, hf⟩ := h
  refine ⟨⟨fun x => f.val ⟨q x.val, by obtain ⟨s, hs⟩ := x.property; exact ⟨s, congrArg q hs⟩⟩,
    fun x hx => by
      obtain ⟨s, hs, hxs⟩ := hx
      exact f.property _ ⟨s, hs, congrArg q hxs⟩⟩, fun e => hf _⟩

theorem pullbackGain_hol {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂)
    (α : Gain (S.coarsen q) G) {x y : X.Point} (w : ObsWalk X x y) :
    w.hol (pullbackGain S q α) = (w.map q).hol α := by
  induction w with
  | nil => rfl
  | fwd e hx hy w ih =>
    change (pullbackGain S q α).val e * w.hol (pullbackGain S q α) = _
    rw [ih]; rfl
  | bwd e hy hx w ih =>
    change ((pullbackGain S q α).val e)⁻¹ * w.hol (pullbackGain S q α) = _
    rw [ih]; rfl

/-- Canonical pointed pullback `q* : H¹(X_C) → H¹(X_F)` induced by an observation coarsening `q`. -/
noncomputable def pullback {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂) :
    (S.coarsen q).ElemH1 G → S.ElemH1 G :=
  fun c => (S.elemH1EquivGainClass G).symm
    (Quotient.map (pullbackGain S q) (fun _ _ h => pullbackGain_equiv S q h)
      ((S.coarsen q).elemH1EquivGainClass G c))

theorem pullback_one {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂) :
    S.pullback q (1 : (S.coarsen q).ElemH1 G) = 1 := by
  unfold pullback
  rw [(S.coarsen q).elemH1EquivGainClass_one]
  apply (S.elemH1EquivGainClass G).injective
  rw [Equiv.apply_symm_apply, S.elemH1EquivGainClass_one]
  rfl

theorem pullback_id {X : WorldModelSite I O₁} (S : Pinned X) (c : S.ElemH1 G) :
    S.pullback id c = c := by
  unfold pullback
  apply (S.elemH1EquivGainClass G).injective
  rw [Equiv.apply_symm_apply]
  refine Quotient.inductionOn (S.elemH1EquivGainClass G c) fun α => ?_
  rfl

theorem pullback_comp {X : WorldModelSite I O₁} (S : Pinned X) (q₁ : O₁ → O₂) (q₂ : O₂ → O₃)
    (c : (S.coarsen (q₂ ∘ q₁)).ElemH1 G) :
    S.pullback (q₂ ∘ q₁) c = S.pullback q₁ ((S.coarsen q₁).pullback q₂ c) := by
  unfold pullback
  apply (S.elemH1EquivGainClass G).injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  refine Quotient.inductionOn ((S.coarsen (q₂ ∘ q₁)).elemH1EquivGainClass G c) fun α => ?_
  rfl

/-- Pull back elementary frames along an observation coarsening `q`. -/
def pullFrames {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂) (v : X.State → G)
    (p : ((S.coarsen q).target v).Frames (elementary (coarsenModel X q))) :
    (S.target v).Frames (elementary X) := fun i =>
  match i with
  | .inl x =>
    let xC : (coarsenModel X q).Point :=
      ⟨q x.val, by obtain ⟨s, hs⟩ := x.property; exact ⟨s, congrArg q hs⟩⟩
    ⟨fun _ => (p (.inl xC)).val ((point xC.val).view ()),
     fun z s hs hobs => by
       have hz : z.val = x.val := by obtain ⟨_, hz⟩ := z.property; exact hz.symm
       exact (p (.inl xC)).property.1 ((point xC.val).view ()) s hs (congrArg q (hobs.trans hz)),
     fun _ _ _ htr => by obtain ⟨_, _, hst, _, _⟩ := htr; exact False.elim hst⟩
  | .inr e =>
    let eC : Edge (coarsenModel X q) := ⟨(q e.val.1, e.val.2.1, q e.val.2.2), by
      obtain ⟨s, t, h, hs, ht⟩ := e.property
      exact ⟨s, t, h, congrArg q hs, congrArg q ht⟩⟩
    let mapPt (z : (probe (.inr e)).Point) : (probe (.inr eC)).Point :=
      ⟨q z.val, by
        obtain ⟨b, hb⟩ := z.property
        cases b
        · exact ⟨false, congrArg q hb⟩
        · exact ⟨true, congrArg q hb⟩⟩
    ⟨fun z => (p (.inr eC)).val (mapPt z),
     fun z s hs hobs =>
       (p (.inr eC)).property.1 (mapPt z) s hs (congrArg q hobs),
     fun u w m htr => by
       obtain ⟨b₁, b₂, ⟨rfl, rfl, rfl⟩, hu, hw⟩ := htr
       refine ⟨hu ▸ hw ▸ e.property, fun s t hst hs ht => ?_⟩
       dsimp only
       have hlaw := (p (.inr eC)).property.2
         ((probe (.inr eC)).view false) ((probe (.inr eC)).view true) e.val.2.1 (arc_trial _ _ _)
       have hu' : mapPt u = (probe (.inr eC)).view false := Subtype.ext (congrArg q hu.symm)
       have hw' : mapPt w = (probe (.inr eC)).view true := Subtype.ext (congrArg q hw.symm)
       rw [hu', hw']
       exact hlaw.2 s t hst (congrArg q (hs.trans hu.symm)) (congrArg q (ht.trans hw.symm))⟩

/-- Pulling back a realized class agrees with the obstruction of the same target on the finer model. -/
theorem pullback_realize {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂) (v : X.State → G)
    (p : ((S.coarsen q).target v).Frames (elementary (coarsenModel X q))) :
    S.pullback q (((S.coarsen q).target v).obstruction (elementary (coarsenModel X q)) p) =
      (S.target v).obstruction (elementary X) (pullFrames S q v p) := by
  unfold pullback
  apply (S.elemH1EquivGainClass G).injective
  rw [Equiv.apply_symm_apply]
  rfl

/-- Gain of a locally soluble latent target's transition cocycle on each edge. -/
theorem gainOf_transition_eq {S : Pinned X} (v : X.State → G)
    (p : (S.target v).Frames (elementary X)) (e : Edge X)
    {s t : X.State} (hst : X.step s e.val.2.1 t)
    (hs : X.obs s = e.val.1) (ht : X.obs t = e.val.2.2) :
    (gainOf ((S.target v).transition (elementary X) p)).val e =
      (p (.inl e.src)).val ((point e.val.1).view ()) * ((v s)⁻¹ * v t) *
        ((p (.inl e.tgt)).val ((point e.val.2.2).view ()))⁻¹ := by
  have hedge := ((p (.inr e)).property.2
    ((probe (.inr e)).view false) ((probe (.inr e)).view true) e.val.2.1 (arc_trial _ _ _)).2
    s t hst hs ht
  change ((p (.inr e)).val ((probe (.inr e)).view false) *
      ((p (.inl e.src)).val ((point e.val.1).view ()))⁻¹)⁻¹ *
    ((p (.inr e)).val ((probe (.inr e)).view true) *
      ((p (.inl e.tgt)).val ((point e.val.2.2).view ()))⁻¹) = _
  rw [← hedge]
  simp [mul_assoc]
  rfl

/-- Exact characterization of realizable cohomology classes: a class on `X` is
realized by a locally soluble latent target iff its pullback to full-state
observation `X_full` is trivial. -/
theorem realizable_iff_pullback_full_eq_one (S : Pinned X) (c : S.ElemH1 G) :
    S.Realizable c ↔ S.full.pullback X.obs c = 1 := by
  constructor
  · rintro ⟨v, p, rfl⟩
    refine (pullback_realize S.full X.obs v p).trans ?_
    apply ((S.full.target v).obstruction_iff_solution (elementary (fullModel X)) _).mpr
    exact ((S.full.target v).solution_iff).mpr
      (((S.full.target v).natural_iff_factors).mpr
        (((S.full.target v).factors_iff).mpr fun _ _ h => congrArg v h))
  · intro h1
    obtain ⟨α, hα⟩ := Quotient.exists_rep (S.elemH1EquivGainClass G c)
    have hc : c = (cocycleOf α).class := by
      apply (S.elemH1EquivGainClass G).injective
      rw [← hα]
      change _ = ⟦gainOf (cocycleOf α)⟧
      rw [gainOf_cocycleOf]
    have hfull : Gain.Equiv (pullbackGain S.full X.obs α) (Gain.one S.full G) := by
      have h2 := congrArg (S.full.elemH1EquivGainClass G) h1
      rw [S.full.elemH1EquivGainClass_one] at h2
      unfold pullback at h2
      rw [Equiv.apply_symm_apply] at h2
      change Quotient.map (pullbackGain S.full X.obs) _ (S.elemH1EquivGainClass G c) = 1 at h2
      rw [← hα] at h2
      exact Quotient.exact h2
    obtain ⟨f, hf⟩ := hfull
    let v : X.State → G := fun s => f.val ((fullModel X).view s)
    have hv_pin : ∀ s, S.pin s → v s = 1 := fun s hs =>
      f.property ((fullModel X).view s) ⟨s, hs, rfl⟩
    have hv_step : ∀ {s t a} (hst : X.step s a t),
        (v s)⁻¹ * v t = α.val ⟨(X.obs s, a, X.obs t), ⟨s, t, hst, rfl, rfl⟩⟩ := by
      intro s t a hst
      let eF : Edge (fullModel X) := ⟨(s, a, t), ⟨s, t, hst, rfl, rfl⟩⟩
      have heq := hf eF
      change (1 : G) = v s * α.val ⟨(X.obs s, a, X.obs t), ⟨s, t, hst, rfl, rfl⟩⟩ * (v t)⁻¹ at heq
      have hmul : v s * α.val ⟨(X.obs s, a, X.obs t), ⟨s, t, hst, rfl, rfl⟩⟩ = v t :=
        mul_inv_eq_one.mp heq.symm
      rw [← hmul, inv_mul_cancel_left]
    let p : (S.target v).Frames (elementary X) := fun i =>
      match i with
      | .inl x =>
        ⟨fun _ => 1, fun _ s hs _ => (hv_pin s hs).symm,
         fun _ _ _ htr => by obtain ⟨_, _, hst, _, _⟩ := htr; exact False.elim hst⟩
      | .inr e =>
        ⟨fun z => chartVal α (.inr e) z.val,
         fun z s hs hobs => by
           change chartVal α (.inr e) z.val = v s
           rw [hv_pin s hs]
           exact chartVal_pin α (.inr e) z.val z.property ⟨s, hs, hobs⟩,
         fun u w m htr => by
           obtain ⟨b₁, b₂, ⟨rfl, rfl, rfl⟩, hu, hw⟩ := htr
           refine ⟨hu ▸ hw ▸ e.property, fun s t hst hs ht => ?_⟩
           change chartVal α (.inr e) u.val * ((v s)⁻¹ * v t) = chartVal α (.inr e) w.val
           have hu' : u.val = e.val.1 := hu.symm
           have hw' : w.val = e.val.2.2 := hw.symm
           have hs' : X.obs s = e.val.1 := hs.trans hu'
           have ht' : X.obs t = e.val.2.2 := ht.trans hw'
           rw [hu', hw', chartVal_src, chartVal_tgt]
           have he : (⟨(X.obs s, e.val.2.1, X.obs t), ⟨s, t, hst, rfl, rfl⟩⟩ : Edge X) = e :=
             Subtype.ext (Prod.ext hs' (Prod.ext rfl ht'))
           rw [hv_step hst, he, ← canon_ratio α e, mul_inv_cancel_left]⟩
    refine ⟨v, p, ?_⟩
    rw [hc]
    apply (S.elemH1EquivGainClass G).injective
    change ⟦gainOf ((S.target v).transition (elementary X) p)⟧ = ⟦gainOf (cocycleOf α)⟧
    rw [gainOf_cocycleOf]
    congr 1
    ext e
    obtain ⟨s, t, hst, hs, ht⟩ := e.property
    rw [gainOf_transition_eq v p e hst hs ht]
    change (1 : G) * ((v s)⁻¹ * v t) * (1 : G)⁻¹ = α.val e
    have he : (⟨(X.obs s, e.val.2.1, X.obs t), ⟨s, t, hst, rfl, rfl⟩⟩ : Edge X) = e :=
      Subtype.ext (Prod.ext hs (Prod.ext rfl ht))
    rw [hv_step hst, he, one_mul, inv_one, mul_one]

/-- Holonomy form of exact realizability: a class on `X` is realized by a locally
soluble latent target iff its pin-to-pin holonomy vanishes on every projected
latent walk between pinned states. -/
theorem realizable_iff_latent_holonomy_one (S : Pinned X) (c : S.ElemH1 G) :
    S.Realizable c ↔
      ∀ (s t : X.State) (hs : S.pin s) (ht : S.pin t) (w : LatWalk X s t),
        w.project.classHol (S := S) c ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ = 1 := by
  rw [realizable_iff_pullback_full_eq_one]
  obtain ⟨α, hα⟩ := Quotient.exists_rep (S.elemH1EquivGainClass G c)
  have hL : S.full.pullback X.obs c = 1 ↔ Gain.Equiv (pullbackGain S.full X.obs α) (Gain.one S.full G) := by
    constructor
    · intro h
      have h2 := congrArg (S.full.elemH1EquivGainClass G) h
      rw [S.full.elemH1EquivGainClass_one] at h2
      unfold pullback at h2
      rw [Equiv.apply_symm_apply] at h2
      change Quotient.map (pullbackGain S.full X.obs) _ (S.elemH1EquivGainClass G c) = 1 at h2
      rw [← hα] at h2
      exact Quotient.exact h2
    · intro h
      apply (S.full.elemH1EquivGainClass G).injective
      rw [S.full.elemH1EquivGainClass_one]
      unfold pullback
      rw [Equiv.apply_symm_apply]
      change Quotient.map (pullbackGain S.full X.obs) _ (S.elemH1EquivGainClass G c) = 1
      rw [← hα]
      exact Quotient.sound h
  rw [hL, gain_equiv_one_iff_pin_holonomy]
  let toFull : ∀ {s t : X.State}, LatWalk X s t → LatWalk (fullModel X) s t := by
    intro s t w
    induction w with
    | nil => exact .nil
    | fwd h _ ih => exact .fwd h ih
    | bwd h _ ih => exact .bwd h ih
  have proj_hol : ∀ {s t : X.State} (w : LatWalk X s t),
      w.project.hol α = (toFull w).project.hol (pullbackGain S.full X.obs α) := by
    intro s t w
    induction w with
    | nil => rfl
    | fwd h w ih =>
      change α.val _ * w.project.hol α = α.val _ * (toFull w).project.hol (pullbackGain S.full X.obs α)
      rw [ih]; rfl
    | bwd h w ih =>
      change (α.val _)⁻¹ * w.project.hol α = (α.val _)⁻¹ * (toFull w).project.hol (pullbackGain S.full X.obs α)
      rw [ih]; rfl
  have full_walk_to_lat : ∀ {x y : (fullModel X).Point} (w : ObsWalk (fullModel X) x y),
      ∃ lw : LatWalk X x.val y.val, w.hol (pullbackGain S.full X.obs α) = lw.project.hol α := by
    intro x y w
    induction w with
    | nil => exact ⟨.nil, rfl⟩
    | @fwd x₁ y₁ z₁ e hx hy w ih =>
      obtain ⟨lw, hlw⟩ := ih
      obtain ⟨s, t, hst, hs, ht⟩ := e.property
      change s = e.val.1 at hs
      change t = e.val.2.2 at ht
      have hxs : x₁.val = s := (congrArg Subtype.val hx).symm.trans hs.symm
      have hyt : y₁.val = t := (congrArg Subtype.val hy).symm.trans ht.symm
      have hstep : X.step x₁.val e.val.2.1 y₁.val := hxs ▸ hyt ▸ hst
      refine ⟨.fwd hstep lw, ?_⟩
      change α.val _ * w.hol (pullbackGain S.full X.obs α) = α.val _ * lw.project.hol α
      rw [hlw]
      have h1 : e.val.1 = x₁.val := congrArg Subtype.val hx
      have h2 : e.val.2.2 = y₁.val := congrArg Subtype.val hy
      congr 1
      exact congrArg α.val (Subtype.ext (Prod.ext (congrArg X.obs h1) (Prod.ext rfl (congrArg X.obs h2))))
    | @bwd x₁ y₁ z₁ e hy hx w ih =>
      obtain ⟨lw, hlw⟩ := ih
      obtain ⟨s, t, hst, hs, ht⟩ := e.property
      change s = e.val.1 at hs
      change t = e.val.2.2 at ht
      have hys : y₁.val = s := (congrArg Subtype.val hy).symm.trans hs.symm
      have hxt : x₁.val = t := (congrArg Subtype.val hx).symm.trans ht.symm
      have hstep : X.step y₁.val e.val.2.1 x₁.val := hys ▸ hxt ▸ hst
      refine ⟨.bwd hstep lw, ?_⟩
      change (α.val _)⁻¹ * w.hol (pullbackGain S.full X.obs α) = (α.val _)⁻¹ * lw.project.hol α
      rw [hlw]
      have h1 : e.val.1 = y₁.val := congrArg Subtype.val hy
      have h2 : e.val.2.2 = x₁.val := congrArg Subtype.val hx
      congr 2
      exact congrArg α.val (Subtype.ext (Prod.ext (congrArg X.obs h1) (Prod.ext rfl (congrArg X.obs h2))))
  constructor
  · intro h s t hs ht w
    unfold ObsWalk.classHol
    rw [← hα]
    change w.project.hol α = 1
    rw [proj_hol w]
    exact h ((fullModel X).view s) ((fullModel X).view t) ⟨s, hs, rfl⟩ ⟨t, ht, rfl⟩ (toFull w).project
  · intro h x y hx hy w
    obtain ⟨s, hs, hxs⟩ := hx
    obtain ⟨t, ht, hyt⟩ := hy
    change s = x.val at hxs
    change t = y.val at hyt
    obtain ⟨lw, hlw⟩ := full_walk_to_lat w
    rw [hlw]
    have h1 := h x.val y.val (hxs ▸ hs) (hyt ▸ ht) lw
    unfold ObsWalk.classHol at h1
    rw [← hα] at h1
    exact h1

/-- Exact kernel characterization for observation refinement `q : O₁ → O₂`. -/
theorem kernel_iff_fine_holonomy_one {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂)
    (c : (S.coarsen q).ElemH1 G) :
    S.pullback q c = 1 ↔
      ∀ (x y : X.Point) (hx : S.isPinObs x.val) (hy : S.isPinObs y.val) (w : ObsWalk X x y),
        (w.map q).classHol (S := S.coarsen q) c
          (by obtain ⟨s, hs, h⟩ := hx; exact ⟨s, hs, congrArg q h⟩)
          (by obtain ⟨s, hs, h⟩ := hy; exact ⟨s, hs, congrArg q h⟩) = 1 := by
  obtain ⟨α, hα⟩ := Quotient.exists_rep ((S.coarsen q).elemH1EquivGainClass G c)
  have hL : S.pullback q c = 1 ↔ Gain.Equiv (pullbackGain S q α) (Gain.one S G) := by
    constructor
    · intro h
      have h2 := congrArg (S.elemH1EquivGainClass G) h
      rw [S.elemH1EquivGainClass_one] at h2
      unfold pullback at h2
      rw [Equiv.apply_symm_apply, ← hα] at h2
      exact Quotient.exact h2
    · intro h
      apply (S.elemH1EquivGainClass G).injective
      rw [S.elemH1EquivGainClass_one]
      unfold pullback
      rw [Equiv.apply_symm_apply, ← hα]
      exact Quotient.sound h
  rw [hL, gain_equiv_one_iff_pin_holonomy]
  constructor <;> intro h x y hx hy w
  · unfold ObsWalk.classHol
    rw [← hα]
    change (w.map q).hol α = 1
    rw [← pullbackGain_hol S q α w]
    exact h x y hx hy w
  · rw [pullbackGain_hol S q α w]
    have h1 := h x y hx hy w
    unfold ObsWalk.classHol at h1
    rw [← hα] at h1
    exact h1

/-- Exact preimage law: a coarse class is realizable iff its fine pullback is realizable. -/
theorem realizable_coarsen_iff {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂)
    (c : (S.coarsen q).ElemH1 G) :
    (S.coarsen q).Realizable c ↔ S.Realizable (S.pullback q c) := by
  rw [realizable_iff_pullback_full_eq_one, realizable_iff_pullback_full_eq_one]
  change S.full.pullback (q ∘ X.obs) c = 1 ↔ S.full.pullback X.obs (S.pullback q c) = 1
  rw [pullback_comp S.full X.obs q c]
  rfl

/-- Every class killed by any observation refinement is automatically realizable. -/
theorem kernel_subset_realizable {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂)
    {c : (S.coarsen q).ElemH1 G} (h : S.pullback q c = 1) :
    (S.coarsen q).Realizable c := by
  rw [realizable_coarsen_iff, h, realizable_iff_pullback_full_eq_one]
  exact pullback_one S.full X.obs

/-- A coarse-locally-soluble target is repaired by refinement `q` iff its coarse
class lies in `ker(q*) \ {1}`. -/
theorem repaired_iff_kernel {X : WorldModelSite I O₁} (S : Pinned X) (q : O₁ → O₂)
    (v : X.State → G) (p : ((S.coarsen q).target v).Frames (elementary (coarsenModel X q))) :
    (¬ UniquelyTranslatableAcrossModels ((S.coarsen q).target v) ∧
      UniquelyTranslatableAcrossModels (S.target v)) ↔
      (((S.coarsen q).target v).obstruction (elementary (coarsenModel X q)) p ≠ 1 ∧
        S.pullback q (((S.coarsen q).target v).obstruction (elementary (coarsenModel X q)) p) = 1) := by
  rw [((S.coarsen q).target v).translation_iff_H1 _ p,
      (S.target v).translation_iff_H1 _ (pullFrames S q v p),
      ← pullback_realize S q v p]
  rfl

/-! ### Part 4: Direct anchored spanning-tree normalization (Cavaleri–Donno benchmark) -/

/-- A rooted spanning tree on the observed graph of `X`, specified by depth and parent edges. -/
structure RootedTree (X : WorldModelSite I O) (x₀ : X.Point) where
  depth : X.Point → ℕ
  depth_root : depth x₀ = 0
  parentVert : (x : X.Point) → x ≠ x₀ → X.Point
  parentEdge : (x : X.Point) → x ≠ x₀ → Edge X
  parent_lt : ∀ x hx, depth (parentVert x hx) < depth x
  parentEdge_ends : ∀ x hx,
    ((parentEdge x hx).src = parentVert x hx ∧ (parentEdge x hx).tgt = x) ∨
    ((parentEdge x hx).src = x ∧ (parentEdge x hx).tgt = parentVert x hx)

namespace RootedTree
variable {x₀ : X.Point}

def isTree (T : RootedTree X x₀) (e : Edge X) : Prop :=
  ∃ (x : X.Point) (hx : x ≠ x₀), e = T.parentEdge x hx

theorem parentEdge_nonloop (T : RootedTree X x₀) (x : X.Point) (hx : x ≠ x₀) :
    (T.parentEdge x hx).val.1 ≠ (T.parentEdge x hx).val.2.2 := by
  intro h
  have hlt := T.parent_lt x hx
  have hpt : (T.parentEdge x hx).src = (T.parentEdge x hx).tgt := Subtype.ext h
  rcases T.parentEdge_ends x hx with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · have : T.parentVert x hx = x := hs.symm.trans (hpt.trans ht)
    rw [this] at hlt; exact Nat.lt_irrefl _ hlt
  · have : x = T.parentVert x hx := hs.symm.trans (hpt.trans ht)
    rw [← this] at hlt; exact Nat.lt_irrefl _ hlt

theorem parentEdge_injective (T : RootedTree X x₀) :
    ∀ {x y : X.Point} (hx : x ≠ x₀) (hy : y ≠ x₀), T.parentEdge x hx = T.parentEdge y hy → x = y := by
  intro x y hx hy heq
  have hxlt := T.parent_lt x hx
  have hylt := T.parent_lt y hy
  rcases T.parentEdge_ends x hx with ⟨hxs, hxt⟩ | ⟨hxs, hxt⟩ <;>
    rcases T.parentEdge_ends y hy with ⟨hys, hyt⟩ | ⟨hys, hyt⟩
  · rw [heq] at hxt; exact hxt.symm.trans hyt
  · rw [heq] at hxs hxt
    have h1 : T.parentVert x hx = y := hxs.symm.trans hys
    have h2 : x = T.parentVert y hy := hxt.symm.trans hyt
    rw [h1] at hxlt; rw [← h2] at hylt; omega
  · rw [heq] at hxs hxt
    have h1 : x = T.parentVert y hy := hxs.symm.trans hys
    have h2 : T.parentVert x hx = y := hxt.symm.trans hyt
    rw [h2] at hxlt; rw [← h1] at hylt; omega
  · rw [heq] at hxs; exact hxs.symm.trans hys

section TreeNorm
open scoped Classical

private noncomputable def treeFactorVal (T : RootedTree X x₀) {S : Pinned X} (α : Gain S G) :
    X.Point → G :=
  fun x => WellFounded.fix (InvImage.wf T.depth Nat.lt_wfRel.wf)
    (fun y rec =>
      if hy : y = x₀ then 1
      else
        let fp := rec (T.parentVert y hy) (T.parent_lt y hy)
        if (T.parentEdge y hy).src = T.parentVert y hy ∧ (T.parentEdge y hy).tgt = y then
          fp * α.val (T.parentEdge y hy)
        else
          fp * (α.val (T.parentEdge y hy))⁻¹) x

private theorem treeFactorVal_root (T : RootedTree X x₀) {S : Pinned X} (α : Gain S G) :
    T.treeFactorVal α x₀ = 1 := by
  unfold treeFactorVal
  rw [WellFounded.fix_eq]
  simp

private theorem treeFactorVal_step (T : RootedTree X x₀) {S : Pinned X} (α : Gain S G)
    (x : X.Point) (hx : x ≠ x₀) :
    T.treeFactorVal α x =
      if (T.parentEdge x hx).src = T.parentVert x hx ∧ (T.parentEdge x hx).tgt = x then
        T.treeFactorVal α (T.parentVert x hx) * α.val (T.parentEdge x hx)
      else
        T.treeFactorVal α (T.parentVert x hx) * (α.val (T.parentEdge x hx))⁻¹ := by
  unfold treeFactorVal
  rw [WellFounded.fix_eq]
  simp [hx]

private theorem treeFactor_cancels (T : RootedTree X x₀) {S : Pinned X} (α : Gain S G)
    (hpin : ∀ x : X.Point, S.isPinObs x.val ↔ x = x₀) :
    ∃! f : Switching S G, ∀ e : Edge X, T.isTree e →
      f.val e.src * α.val e * (f.val e.tgt)⁻¹ = 1 := by
  let f : Switching S G := ⟨T.treeFactorVal (S := S) α, fun x hx => by
    rw [(hpin x).mp hx]; exact T.treeFactorVal_root α⟩
  refine ⟨f, ?_, ?_⟩
  · rintro e ⟨x, hx, rfl⟩
    have hstep := T.treeFactorVal_step (S := S) α x hx
    rcases T.parentEdge_ends x hx with ⟨hs, ht⟩ | ⟨hs, ht⟩
    · have hfx : f.val x = f.val (T.parentVert x hx) * α.val (T.parentEdge x hx) := by
        change T.treeFactorVal (S := S) α x = _
        rw [hstep, if_pos ⟨hs, ht⟩]
      rw [hs, ht, hfx, mul_inv_cancel]
    · have hne : ¬ ((T.parentEdge x hx).src = T.parentVert x hx ∧ (T.parentEdge x hx).tgt = x) := by
        rintro ⟨h1, _⟩
        have : x = T.parentVert x hx := hs.symm.trans h1
        have hlt := T.parent_lt x hx
        rw [← this] at hlt; exact Nat.lt_irrefl _ hlt
      have hfx : f.val x = f.val (T.parentVert x hx) * (α.val (T.parentEdge x hx))⁻¹ := by
        change T.treeFactorVal (S := S) α x = _
        rw [hstep, if_neg hne]
      rw [hs, ht, hfx]
      simp [mul_assoc]
  · intro g hg
    apply Subtype.ext; funext x
    induction hn : T.depth x using Nat.strong_induction_on generalizing x with
    | h n ih =>
      by_cases hx : x = x₀
      · rw [hx, g.property x₀ ((hpin x₀).mpr rfl), f.property x₀ ((hpin x₀).mpr rfl)]
      · have hp : g.val (T.parentVert x hx) = f.val (T.parentVert x hx) :=
          ih (T.depth (T.parentVert x hx)) (hn ▸ T.parent_lt x hx) (T.parentVert x hx) rfl
        have hge := hg (T.parentEdge x hx) ⟨x, hx, rfl⟩
        have hfe : f.val (T.parentEdge x hx).src * α.val (T.parentEdge x hx) *
            (f.val (T.parentEdge x hx).tgt)⁻¹ = 1 := by
          have hstep := T.treeFactorVal_step (S := S) α x hx
          rcases T.parentEdge_ends x hx with ⟨hs, ht⟩ | ⟨hs, ht⟩
          · have hfx : f.val x = f.val (T.parentVert x hx) * α.val (T.parentEdge x hx) := by
              change T.treeFactorVal (S := S) α x = _; rw [hstep, if_pos ⟨hs, ht⟩]
            rw [hs, ht, hfx, mul_inv_cancel]
          · have hne : ¬ ((T.parentEdge x hx).src = T.parentVert x hx ∧ (T.parentEdge x hx).tgt = x) := by
              rintro ⟨h1, _⟩
              have hlt := T.parent_lt x hx; rw [← hs.symm.trans h1] at hlt; exact Nat.lt_irrefl _ hlt
            have hfx : f.val x = f.val (T.parentVert x hx) * (α.val (T.parentEdge x hx))⁻¹ := by
              change T.treeFactorVal (S := S) α x = _; rw [hstep, if_neg hne]
            rw [hs, ht, hfx]; simp [mul_assoc]
        rcases T.parentEdge_ends x hx with ⟨hs, ht⟩ | ⟨hs, ht⟩
        · rw [hs, ht, hp] at hge; rw [hs, ht] at hfe
          exact (mul_inv_eq_one.mp hge).symm.trans (mul_inv_eq_one.mp hfe)
        · rw [hs, ht, hp] at hge; rw [hs, ht] at hfe
          have h1 : g.val x * α.val (T.parentEdge x hx) = f.val (T.parentVert x hx) :=
            mul_inv_eq_one.mp hge
          have h2 : f.val x * α.val (T.parentEdge x hx) = f.val (T.parentVert x hx) :=
            mul_inv_eq_one.mp hfe
          exact mul_right_cancel (h1.trans h2.symm)

/-- Spanning-tree switching puts every cohomology class in a unique tree-normalized
form, indexed freely by non-tree, non-self-loop edges. -/
noncomputable def treeClassification (T : RootedTree X x₀) {S : Pinned X} (G : Type) [Group G]
    (hpin : ∀ x : X.Point, S.isPinObs x.val ↔ x = x₀) :
    S.ElemH1 G ≃ ({e : Edge X // e.val.1 ≠ e.val.2.2 ∧ ¬ T.isTree e} → G) := by
  let toFree (α : Gain S G) : {e : Edge X // e.val.1 ≠ e.val.2.2 ∧ ¬ T.isTree e} → G :=
    fun e =>
      let f := (T.treeFactor_cancels (S := S) α hpin).choose
      f.val e.val.src * α.val e.val * (f.val e.val.tgt)⁻¹
  have toFree_eq {α β : Gain S G} (h : Gain.Equiv α β) : toFree α = toFree β := by
    obtain ⟨g, hg⟩ := h
    let fβ := (T.treeFactor_cancels (S := S) β hpin).choose
    have hfβ : ∀ e : Edge X, T.isTree e → fβ.val e.src * β.val e * (fβ.val e.tgt)⁻¹ = 1 :=
      (T.treeFactor_cancels (S := S) β hpin).choose_spec.1
    let fg : Switching S G := ⟨fun x => fβ.val x * g.val x,
      fun x hx => by dsimp only; rw [fβ.property x hx, g.property x hx, one_mul]⟩
    have hfg : ∀ e, T.isTree e → fg.val e.src * α.val e * (fg.val e.tgt)⁻¹ = 1 := by
      intro e he
      have h1 := hfβ e he
      rw [hg e] at h1
      simpa [fg, mul_assoc] using h1
    have huniq : fg = (T.treeFactor_cancels (S := S) α hpin).choose :=
      (T.treeFactor_cancels (S := S) α hpin).choose_spec.2 fg hfg
    funext e
    dsimp only [toFree]
    rw [← huniq, hg e.val]
    change (fβ.val e.val.src * g.val e.val.src) * α.val e.val * (fβ.val e.val.tgt * g.val e.val.tgt)⁻¹ =
      fβ.val e.val.src * (g.val e.val.src * α.val e.val * (g.val e.val.tgt)⁻¹) * (fβ.val e.val.tgt)⁻¹
    simp [mul_assoc]
  let fromFree (u : {e : Edge X // e.val.1 ≠ e.val.2.2 ∧ ¬ T.isTree e} → G) : Gain S G :=
    { val := fun e =>
        if h : e.val.1 ≠ e.val.2.2 ∧ ¬ T.isTree e then u ⟨e, h⟩ else 1
      loop_one := fun e he => by simp [he]
      pin_one := fun e hx hy => by
        have h1 : e.src = x₀ := (hpin e.src).mp hx
        have h2 : e.tgt = x₀ := (hpin e.tgt).mp hy
        have hloop : e.val.1 = e.val.2.2 := (congrArg Subtype.val h1).trans (congrArg Subtype.val h2).symm
        simp [hloop] }
  have fromFree_cancel (u : {e : Edge X // e.val.1 ≠ e.val.2.2 ∧ ¬ T.isTree e} → G) :
      (T.treeFactor_cancels (S := S) (fromFree u) hpin).choose = ⟨fun _ => 1, fun _ _ => rfl⟩ := by
    symm
    apply (T.treeFactor_cancels (S := S) (fromFree u) hpin).choose_spec.2
    intro e he
    simp [fromFree, he]
  refine (S.elemH1EquivGainClass G).trans {
    toFun := Quotient.lift toFree (fun _ _ h => toFree_eq h)
    invFun := fun u => ⟦fromFree u⟧
    left_inv := fun q => Quotient.inductionOn q fun α => by
      apply Quotient.sound
      let f := (T.treeFactor_cancels (S := S) α hpin).choose
      have hf : ∀ e : Edge X, T.isTree e → f.val e.src * α.val e * (f.val e.tgt)⁻¹ = 1 :=
        (T.treeFactor_cancels (S := S) α hpin).choose_spec.1
      refine ⟨⟨fun x => (f.val x)⁻¹, fun x hx => by dsimp only; rw [f.property x hx, inv_one]⟩, fun e => ?_⟩
      change α.val e = (f.val e.src)⁻¹ * (fromFree (toFree α)).val e * ((f.val e.tgt)⁻¹)⁻¹
      rw [inv_inv]
      dsimp only [fromFree]
      split_ifs with h
      · change α.val e = (f.val e.src)⁻¹ * (f.val e.src * α.val e * (f.val e.tgt)⁻¹) * f.val e.tgt
        simp [mul_assoc]
      · rw [mul_one]
        by_cases hloop : e.val.1 = e.val.2.2
        · have hs : e.src = e.tgt := Subtype.ext hloop
          rw [α.loop_one e hloop, hs, inv_mul_cancel]
        · have htr : T.isTree e := by tauto
          have h1 := hf e htr
          calc
            α.val e = (f.val e.src)⁻¹ * (f.val e.src * α.val e * (f.val e.tgt)⁻¹) * f.val e.tgt := by
              simp [mul_assoc]
            _ = (f.val e.src)⁻¹ * f.val e.tgt := by rw [h1, mul_one]
    right_inv := fun u => by
      funext e
      change toFree (fromFree u) e = u e
      dsimp only [toFree]
      rw [fromFree_cancel]
      simp [fromFree, e.property]
  }

/-- Cavaleri–Donno anchored cycle-rank cardinality: for a finite loop-free observed
graph with a single pinned reading and a rooted spanning tree,
`|H¹| = |G|^(|E| - (|V| - 1))`. -/
theorem tree_class_count (T : RootedTree X x₀) {S : Pinned X} (G : Type) [Group G] [Finite G]
    [Finite (Edge X)] [Finite X.Point]
    (hpin : ∀ x : X.Point, S.isPinObs x.val ↔ x = x₀)
    (hloop : ∀ e : Edge X, e.val.1 ≠ e.val.2.2) :
    Nat.card (S.ElemH1 G) = Nat.card G ^ (Nat.card (Edge X) - (Nat.card X.Point - 1)) := by
  have eq1 : {e : Edge X // e.val.1 ≠ e.val.2.2 ∧ ¬ T.isTree e} ≃ {e : Edge X // ¬ T.isTree e} :=
    { toFun := fun e => ⟨e.val, e.property.2⟩
      invFun := fun e => ⟨e.val, hloop e.val, e.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have treeEquiv : {x : X.Point // x ≠ x₀} ≃ {e : Edge X // T.isTree e} := by
    refine {
      toFun := fun x => ⟨T.parentEdge x.val x.property, ⟨x.val, x.property, rfl⟩⟩
      invFun := fun e => ⟨e.property.choose, e.property.choose_spec.choose⟩
      left_inv := fun x => by
        apply Subtype.ext
        have h := (⟨x.val, x.property, rfl⟩ : T.isTree (T.parentEdge x.val x.property)).choose_spec.choose_spec
        exact T.parentEdge_injective _ x.property h.symm
      right_inv := fun e => by
        apply Subtype.ext
        exact e.property.choose_spec.choose_spec.symm }
  have hsum := Nat.card_congr (Equiv.sumCompl T.isTree)
  rw [Nat.card_sum] at hsum
  have hpt := Nat.card_congr (Equiv.sumCompl (fun x : X.Point => x = x₀))
  rw [Nat.card_sum] at hpt
  have hroot : Nat.card {x : X.Point // x = x₀} = 1 := Nat.card_unique
  have hnonroot : Nat.card {x : X.Point // x ≠ x₀} = Nat.card X.Point - 1 := by
    rw [← hpt, hroot, Nat.add_sub_cancel_left]
  have htree : Nat.card {e : Edge X // T.isTree e} = Nat.card X.Point - 1 := by
    rw [← Nat.card_congr treeEquiv, hnonroot]
  have hnontree : Nat.card {e : Edge X // ¬ T.isTree e} = Nat.card (Edge X) - (Nat.card X.Point - 1) := by
    rw [← hsum, htree, Nat.add_sub_cancel_left]
  rw [Nat.card_congr ((T.treeClassification G hpin).trans (Equiv.arrowCongr eq1 (Equiv.refl G))),
      Nat.card_fun, hnontree]

end TreeNorm
end RootedTree
end Pinned
end Grounding
