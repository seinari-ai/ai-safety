import Grounding.Realization
import Grounding.Orbit

/-! Realizable cohomology classes and functorial refinement for recurrent lifts.

1. On the four-state orbit over the two-state display, `H¹(elementary) ≃ G` and
   a class `h ∈ G` is realizable by a locally soluble latent target iff `h² = 1`.
   Hence `C₂` realizes 2/2 classes (4/8 pin-fixed targets), `C₃` realizes 1/3
   (3/27 targets, forcing every locally soluble `C₃`-target to descend), and the
   noncommutative group `S₃` realizes 4/6 classes (24/216 targets).
2. On an eight-state binary-counter tower (8-cycle → 4-cycle → 2-cycle),
   observation refinement induces `h ↦ h²` on `G`, with realizable subsets
   `{h | h⁴ = 1}` and `{h' | h'² = 1}`. For noncommutative `S₄`: 16/24 coarse
   classes are realizable, 10 lie in `ker(q*)` (9 repaired), 10 fine classes are
   realizable, only 4 lie in `im(q*)`, and fibres have sizes 10, 2, and 0 —
   refuting any product splitting outside the branching regime. -/

namespace Grounding.Recurrent
open WorldModelSite Pinned

/-! ### Auxiliary order-3 cyclic group `C3` -/

inductive C3
  | e | r | r2
  deriving DecidableEq

namespace C3

def mul : C3 → C3 → C3
  | e, x => x
  | x, e => x
  | r, r => r2
  | r, r2 => e
  | r2, r => e
  | r2, r2 => r

def inv : C3 → C3
  | e => e
  | r => r2
  | r2 => r

instance : Group C3 where
  mul := mul
  one := e
  inv := inv
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  inv_mul_cancel a := by cases a <;> rfl

instance : Fintype C3 where
  elems := {e, r, r2}
  complete a := by cases a <;> simp

theorem sq_eq_one_iff (x : C3) : x * x = 1 ↔ x = 1 := by
  cases x <;> decide

end C3

/-! ### Part 1: Four-state orbit over two-state display -/

abbrev M4 := Orbit.machine Orbit.phase

def orbit4Pinned : Pinned M4 where
  pin s := s = Orbit.origin
  reaches := (Orbit.content Orbit.phase).reaches

def e01 : Edge M4 := ⟨(false, (), true), ⟨(false, false), (true, false), rfl, rfl, rfl⟩⟩
def e10 : Edge M4 := ⟨(true, (), false), ⟨(true, false), (false, true), rfl, rfl, rfl⟩⟩

theorem M4_edge_cases (e : Edge M4) : e = e01 ∨ e = e10 := by
  obtain ⟨⟨x, a, y⟩, s, t, hst, hs, ht⟩ := e
  change t = Orbit.tick s at hst
  subst hst
  change s.1 = x at hs
  change (!s.1) = y at ht
  cases a
  rcases s with ⟨b, d⟩
  cases b <;> cases hs <;> cases ht
  · left; rfl
  · right; rfl

theorem M4_pin_iff (x : M4.Point) : orbit4Pinned.isPinObs x.val ↔ x.val = false := by
  constructor
  · rintro ⟨s, rfl, hs⟩; exact hs.symm
  · intro h; exact ⟨Orbit.origin, rfl, h.symm⟩

def orbit4GainOf {G : Type} [Group G] (h : G) : orbit4Pinned.Gain G where
  val e := if e.val.1 = false then 1 else h
  loop_one e he := by
    rcases M4_edge_cases e with rfl | rfl <;> cases he
  pin_one e hx hy := by
    rcases M4_edge_cases e with rfl | rfl
    · exact False.elim (Bool.noConfusion ((M4_pin_iff e01.tgt).mp hy))
    · exact False.elim (Bool.noConfusion ((M4_pin_iff e10.src).mp hx))

/-- On the two-state observed display, elementary Čech `H¹` is classified by the
observed cycle holonomy `h = α(0→1) · α(1→0) ∈ G`. -/
noncomputable def orbit4H1Equiv (G : Type) [Group G] : orbit4Pinned.ElemH1 G ≃ G := by
  refine (orbit4Pinned.elemH1EquivGainClass G).trans {
    toFun := Quotient.lift (fun α => α.val e01 * α.val e10) (by
      rintro α β ⟨f, hf⟩
      have hf0 : f.val e01.src = 1 := f.property e01.src ((M4_pin_iff e01.src).mpr rfl)
      have hsrc : e10.src = e01.tgt := Subtype.ext rfl
      have htgt : e10.tgt = e01.src := Subtype.ext rfl
      rw [hf e01, hf e10, hsrc, htgt, hf0]
      simp [mul_assoc])
    invFun := fun h => ⟦orbit4GainOf h⟧
    left_inv := fun q => Quotient.inductionOn q fun α => by
      apply Quotient.sound
      refine ⟨⟨fun x => if x.val = false then 1 else (α.val e01)⁻¹, fun x hx => by
        dsimp only; rw [if_pos ((M4_pin_iff x).mp hx)]⟩, fun e => ?_⟩
      rcases M4_edge_cases e with rfl | rfl
      · change α.val e01 = 1 * 1 * ((α.val e01)⁻¹)⁻¹
        simp
      · change α.val e10 = (α.val e01)⁻¹ * (α.val e01 * α.val e10) * (1 : G)⁻¹
        simp
    right_inv := fun h => by
      change (1 : G) * h = h
      exact one_mul h
  }

theorem orbit4H1Equiv_one (G : Type) [Group G] : orbit4H1Equiv G 1 = 1 := by
  unfold orbit4H1Equiv
  simp only [Equiv.trans_apply, orbit4Pinned.elemH1EquivGainClass_one]
  change (1 : G) * 1 = 1
  exact one_mul 1

theorem orbit4H1Equiv_symm_gain {G : Type} [Group G] (h : G) :
    orbit4Pinned.elemH1EquivGainClass G ((orbit4H1Equiv G).symm h) = ⟦orbit4GainOf h⟧ := by
  unfold orbit4H1Equiv
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

private def orbit4Cycle : LatWalk M4 Orbit.origin Orbit.origin :=
  .fwd (a := ()) (rfl : M4.step (false, false) () (true, false))
    (.fwd (a := ()) (rfl : M4.step (true, false) () (false, true))
      (.fwd (a := ()) (rfl : M4.step (false, true) () (true, true))
        (.fwd (a := ()) (rfl : M4.step (true, true) () (false, false)) .nil)))

/-- Exact realizability for the four-state orbit: a cohomology class `h ∈ G` is
realized by a locally soluble latent target iff `h² = 1`. -/
theorem orbit4_realizable_iff {G : Type} [Group G] (h : G) :
    orbit4Pinned.Realizable ((orbit4H1Equiv G).symm h) ↔ h * h = 1 := by
  constructor
  · intro hreal
    have hhol := (realizable_iff_latent_holonomy_one orbit4Pinned _).mp hreal
      Orbit.origin Orbit.origin rfl rfl orbit4Cycle
    have hval : orbit4Cycle.project.classHol (S := orbit4Pinned) ((orbit4H1Equiv G).symm h)
        ⟨Orbit.origin, rfl, rfl⟩ ⟨Orbit.origin, rfl, rfl⟩ = h * h := by
      unfold ObsWalk.classHol
      rw [orbit4H1Equiv_symm_gain]
      change (1 : G) * (h * (1 * (h * 1))) = h * h
      simp
    exact hval.symm.trans hhol
  · intro hsq
    rw [realizable_iff_pullback_full_eq_one]
    apply (orbit4Pinned.full.elemH1EquivGainClass G).injective
    rw [orbit4Pinned.full.elemH1EquivGainClass_one]
    unfold pullback
    rw [Equiv.apply_symm_apply]
    change Quotient.map (orbit4Pinned.full.pullbackGain M4.obs) _
        (orbit4Pinned.elemH1EquivGainClass G ((orbit4H1Equiv G).symm h)) = 1
    rw [orbit4H1Equiv_symm_gain]
    change Quotient.map (orbit4Pinned.full.pullbackGain M4.obs) _ ⟦orbit4GainOf h⟧ = ⟦Gain.one _ G⟧
    apply Quotient.sound
    let v : Orbit.State → G := fun s => if s.2 then h else 1
    refine ⟨⟨fun x => v x.val, fun x hx => by
      dsimp only
      obtain ⟨s, rfl, hs⟩ := hx
      change Orbit.origin = x.val at hs
      rw [← hs]; rfl⟩, fun e => ?_⟩
    obtain ⟨⟨s, a, t⟩, u, w, hst, hu, hw⟩ := e
    change u = s at hu; change w = t at hw
    subst s; subst t
    change w = Orbit.tick u at hst
    subst w
    change (1 : G) = v u * (if u.1 = false then 1 else h) * (v (Orbit.tick u))⁻¹
    rcases u with ⟨b, d⟩
    cases b <;> cases d
    · simp [v, Orbit.tick]
    · simp [v, Orbit.tick]
    · simp [v, Orbit.tick]
    · change (1 : G) = h * h * (1 : G)⁻¹
      rw [hsq, inv_one, mul_one]

/-- Prediction beyond observed-graph synchronization: on the four-state orbit,
every locally soluble `C3`-valued latent target must descend and translate uniquely,
even though `|H¹(elementary; C3)| = 3`. -/
theorem orbit4_C3_every_locally_soluble_descends (v : Orbit.State → C3)
    (p : (orbit4Pinned.target v).Frames (elementary M4)) :
    UniquelyTranslatableAcrossModels (orbit4Pinned.target v) := by
  rw [(orbit4Pinned.target v).translation_iff_H1 (elementary M4) p]
  set c : orbit4Pinned.ElemH1 C3 := (orbit4Pinned.target v).obstruction (elementary M4) p
  set h : C3 := orbit4H1Equiv C3 c
  have hreal : orbit4Pinned.Realizable ((orbit4H1Equiv C3).symm h) := by
    rw [show (orbit4H1Equiv C3).symm h = c from (orbit4H1Equiv C3).symm_apply_apply c]
    exact ⟨v, p, rfl⟩
  have hsq : h * h = 1 := (orbit4_realizable_iff h).mp hreal
  have hh1 : h = 1 := (C3.sq_eq_one_iff h).mp hsq
  apply (orbit4H1Equiv C3).injective
  exact hh1.trans (orbit4H1Equiv_one C3).symm

/-- Pin-fixed locally soluble targets on the four-state orbit are parametrized
bijectively by `(a, h) ∈ G × {h : G // h² = 1}`. -/
def orbit4LocallySolubleTargets (G : Type) [Group G] :=
  {v : Orbit.State → G // v Orbit.origin = 1 ∧
    Nonempty ((orbit4Pinned.target v).Frames (elementary M4))}

noncomputable def orbit4TargetsEquiv (G : Type) [Group G] :
    orbit4LocallySolubleTargets G ≃ G × {h : G // h * h = 1} where
  toFun v :=
    let a := v.val (true, false)
    let h := v.val (false, true)
    have hframes := v.property.2.some
    have h01_a : (hframes (.inr e01)).val ((probe (.inr e01)).view false) * a =
        (hframes (.inr e01)).val ((probe (.inr e01)).view true) := by
      have hlaw := ((hframes (.inr e01)).property.2
        ((probe (.inr e01)).view false) ((probe (.inr e01)).view true) () (arc_trial _ _ _)).2
        (false, false) (true, false) rfl rfl rfl
      change _ * ((v.val Orbit.origin)⁻¹ * a) = _ at hlaw
      rw [v.property.1, inv_one, one_mul] at hlaw
      exact hlaw
    have h01_b : (hframes (.inr e01)).val ((probe (.inr e01)).view false) *
        (h⁻¹ * v.val (true, true)) =
        (hframes (.inr e01)).val ((probe (.inr e01)).view true) := by
      exact ((hframes (.inr e01)).property.2
        ((probe (.inr e01)).view false) ((probe (.inr e01)).view true) () (arc_trial _ _ _)).2
        (false, true) (true, true) rfl rfl rfl
    have hv11 : v.val (true, true) = h * a := by
      have heq : h⁻¹ * v.val (true, true) = a := mul_left_cancel (h01_b.trans h01_a.symm)
      rw [← heq, mul_inv_cancel_left]
    have h10_a : (hframes (.inr e10)).val ((probe (.inr e10)).view false) * (a⁻¹ * h) =
        (hframes (.inr e10)).val ((probe (.inr e10)).view true) :=
      ((hframes (.inr e10)).property.2
        ((probe (.inr e10)).view false) ((probe (.inr e10)).view true) () (arc_trial _ _ _)).2
        (true, false) (false, true) rfl rfl rfl
    have h10_b : (hframes (.inr e10)).val ((probe (.inr e10)).view false) *
        ((v.val (true, true))⁻¹ * 1) =
        (hframes (.inr e10)).val ((probe (.inr e10)).view true) := by
      have hlaw := ((hframes (.inr e10)).property.2
        ((probe (.inr e10)).view false) ((probe (.inr e10)).view true) () (arc_trial _ _ _)).2
        (true, true) (false, false) rfl rfl rfl
      change _ * ((v.val (true, true))⁻¹ * v.val Orbit.origin) = _ at hlaw
      rw [v.property.1] at hlaw
      exact hlaw
    have hsq : h * h = 1 := by
      have heq : (h * a)⁻¹ * 1 = a⁻¹ * h := by
        rw [← hv11]; exact mul_left_cancel (h10_b.trans h10_a.symm)
      rw [mul_one, mul_inv_rev] at heq
      have hh : h⁻¹ = h := mul_left_cancel heq
      have hmul : h * h = h * h⁻¹ := congrArg (h * ·) hh.symm
      rwa [mul_inv_cancel] at hmul
    (a, ⟨h, hsq⟩)
  invFun ah :=
    let a := ah.1
    let h := ah.2.val
    let hsq := ah.2.property
    let v : Orbit.State → G := fun s =>
      match s with
      | (false, false) => 1
      | (true, false) => a
      | (false, true) => h
      | (true, true) => h * a
    ⟨v, rfl, ⟨fun i =>
      match i with
      | .inl x => ⟨fun _ => 1, fun z s hs _ => by subst hs; rfl,
          fun _ _ _ htr => by obtain ⟨_, _, hst, _, _⟩ := htr; exact False.elim hst⟩
      | .inr e =>
        ⟨fun z => if e.val.1 = false then (if z.val = false then 1 else a)
                  else (if z.val = false then 1 else h⁻¹ * a),
         fun z s hs hobs => by
           subst hs
           have hz : z.val = false := hobs.symm
           dsimp only
           rw [hz]
           split_ifs <;> first | rfl | contradiction,
         fun u w m htr => by
           obtain ⟨b₁, b₂, ⟨rfl, rfl, rfl⟩, hu, hw⟩ := htr
           refine ⟨hu ▸ hw ▸ e.property, fun s t hst hs ht => ?_⟩
           change t = Orbit.tick s at hst; subst hst
           rcases M4_edge_cases e with rfl | rfl
           · have hu' : u.val = false := hu.symm
             have hw' : w.val = true := hw.symm
             have hs' : s.1 = false := hs.trans hu'
             rcases s with ⟨b, d⟩
             cases hs'
             dsimp only
             rw [hu', hw']
             cases d
             · change (1 : G) * (1⁻¹ * a) = a; simp
             · change (1 : G) * (h⁻¹ * (h * a)) = a; simp
           · have hu' : u.val = true := hu.symm
             have hw' : w.val = false := hw.symm
             have hs' : s.1 = true := hs.trans hu'
             rcases s with ⟨b, d⟩
             cases hs'
             dsimp only
             rw [hu', hw']
             cases d
             · change (h⁻¹ * a) * (a⁻¹ * h) = 1
               simp [mul_assoc]
             · change (h⁻¹ * a) * ((h * a)⁻¹ * 1) = 1
               rw [mul_one, mul_inv_rev, ← mul_assoc, mul_assoc h⁻¹, mul_inv_cancel, mul_one]
               have hh : h⁻¹ = h := by rw [← mul_one h⁻¹, ← hsq, inv_mul_cancel_left]
               rw [hh, hsq]⟩⟩⟩
  left_inv v := by
    apply Subtype.ext; funext s
    have hframes := v.property.2.some
    have h01_a : (hframes (.inr e01)).val ((probe (.inr e01)).view false) * v.val (true, false) =
        (hframes (.inr e01)).val ((probe (.inr e01)).view true) := by
      have hlaw := ((hframes (.inr e01)).property.2
        ((probe (.inr e01)).view false) ((probe (.inr e01)).view true) () (arc_trial _ _ _)).2
        (false, false) (true, false) rfl rfl rfl
      change _ * ((v.val Orbit.origin)⁻¹ * v.val (true, false)) = _ at hlaw
      rw [v.property.1, inv_one, one_mul] at hlaw
      exact hlaw
    have h01_b : (hframes (.inr e01)).val ((probe (.inr e01)).view false) *
        ((v.val (false, true))⁻¹ * v.val (true, true)) =
        (hframes (.inr e01)).val ((probe (.inr e01)).view true) :=
      ((hframes (.inr e01)).property.2
        ((probe (.inr e01)).view false) ((probe (.inr e01)).view true) () (arc_trial _ _ _)).2
        (false, true) (true, true) rfl rfl rfl
    have hv11 : v.val (true, true) = v.val (false, true) * v.val (true, false) := by
      have heq : (v.val (false, true))⁻¹ * v.val (true, true) = v.val (true, false) :=
        mul_left_cancel (h01_b.trans h01_a.symm)
      rw [← heq, mul_inv_cancel_left]
    rcases s with ⟨b, d⟩
    cases b <;> cases d
    · exact v.property.1.symm
    · rfl
    · rfl
    · exact hv11.symm
  right_inv ah := by
    rcases ah with ⟨a, ⟨h, hsq⟩⟩
    rfl

/-- Exact realizable-class and pin-fixed target counts on the four-state orbit
for `C₂` (2/2, 4/8), `C₃` (1/3, 3/27), and noncommutative `S₃` (4/6, 24/216). -/
theorem orbit4_benchmark_counts :
    (Nat.card (orbit4Pinned.ElemH1 Polarity) = 2 ∧
     Nat.card {c : orbit4Pinned.ElemH1 Polarity // orbit4Pinned.Realizable c} = 2 ∧
     Nat.card (orbit4LocallySolubleTargets Polarity) = 4) ∧
    (Nat.card (orbit4Pinned.ElemH1 C3) = 3 ∧
     Nat.card {c : orbit4Pinned.ElemH1 C3 // orbit4Pinned.Realizable c} = 1 ∧
     Nat.card (orbit4LocallySolubleTargets C3) = 3) ∧
    (Nat.card (orbit4Pinned.ElemH1 (Equiv.Perm (Fin 3))) = 6 ∧
     Nat.card {c : orbit4Pinned.ElemH1 (Equiv.Perm (Fin 3)) // orbit4Pinned.Realizable c} = 4 ∧
     Nat.card (orbit4LocallySolubleTargets (Equiv.Perm (Fin 3))) = 24) := by
  have realCard : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Nat.card {c : orbit4Pinned.ElemH1 G // orbit4Pinned.Realizable c} =
        Fintype.card {h : G // h * h = 1} := fun G _ _ _ => by
    have e : {c : orbit4Pinned.ElemH1 G // orbit4Pinned.Realizable c} ≃ {h : G // h * h = 1} :=
      { toFun := fun c => ⟨orbit4H1Equiv G c.val, by
          have hc := c.property
          rw [← (orbit4H1Equiv G).symm_apply_apply c.val] at hc
          exact (orbit4_realizable_iff _).mp hc⟩
        invFun := fun h => ⟨(orbit4H1Equiv G).symm h.val, (orbit4_realizable_iff h.val).mpr h.property⟩
        left_inv := fun c => Subtype.ext ((orbit4H1Equiv G).symm_apply_apply c.val)
        right_inv := fun h => Subtype.ext ((orbit4H1Equiv G).apply_symm_apply h.val) }
    rw [Nat.card_congr e, Nat.card_eq_fintype_card]
  have targCard : ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      Nat.card (orbit4LocallySolubleTargets G) = Fintype.card G * Fintype.card {h : G // h * h = 1} :=
    fun G _ _ _ => by
      rw [Nat.card_congr (orbit4TargetsEquiv G), Nat.card_prod,
          Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have h2 : Fintype.card {h : Polarity // h * h = 1} = 2 := by decide
  have h3 : Fintype.card {h : C3 // h * h = 1} = 1 := by decide
  have hs3 : Fintype.card {h : Equiv.Perm (Fin 3) // h * h = 1} = 4 := by decide
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [Nat.card_congr (orbit4H1Equiv Polarity), Nat.card_eq_fintype_card]; decide
  · rw [realCard Polarity, h2]
  · rw [targCard Polarity, h2]; decide
  · rw [Nat.card_congr (orbit4H1Equiv C3), Nat.card_eq_fintype_card]; decide
  · rw [realCard C3, h3]
  · rw [targCard C3, h3]; decide
  · rw [Nat.card_congr (orbit4H1Equiv (Equiv.Perm (Fin 3))), Nat.card_eq_fintype_card]; decide
  · rw [realCard (Equiv.Perm (Fin 3)), hs3]
  · rw [targCard (Equiv.Perm (Fin 3)), hs3]; decide

/-! ### Part 2: Eight-state binary-counter refinement tower (8-cycle → 4-cycle → 2-cycle) -/

abbrev State8 := Bool × Bool × Bool

def origin8 : State8 := (false, false, false)

def tick8 (s : State8) : State8 :=
  (!s.1, s.2.1 ^^ s.1, s.2.2 ^^ (s.1 && s.2.1))

def obsMid (s : State8) : Bool × Bool := (s.1, s.2.1)

def modelMid : WorldModelSite Unit (Bool × Bool) where
  State := State8
  obs := obsMid
  step s _ t := t = tick8 s

abbrev modelCoarse : WorldModelSite Unit Bool := coarsenModel modelMid Prod.fst

def pinnedMid : Pinned modelMid where
  pin s := s = origin8
  reaches s := by
    let E : State8 → State8 → Prop := fun u v => ∃ a, modelMid.step u a v
    have step1 (u : State8) : Relation.EqvGen E u (tick8 u) := .rel _ _ ⟨(), rfl⟩
    have r1 : Relation.EqvGen E origin8 (true, false, false) := step1 origin8
    have r2 : Relation.EqvGen E origin8 (false, true, false) := .trans _ _ _ r1 (step1 _)
    have r3 : Relation.EqvGen E origin8 (true, true, false) := .trans _ _ _ r2 (step1 _)
    have r4 : Relation.EqvGen E origin8 (false, false, true) := .trans _ _ _ r3 (step1 _)
    have r5 : Relation.EqvGen E origin8 (true, false, true) := .trans _ _ _ r4 (step1 _)
    have r6 : Relation.EqvGen E origin8 (false, true, true) := .trans _ _ _ r5 (step1 _)
    have r7 : Relation.EqvGen E origin8 (true, true, true) := .trans _ _ _ r6 (step1 _)
    refine ⟨origin8, rfl, ?_⟩
    rcases s with ⟨b, d, z⟩
    cases b <;> cases d <;> cases z
    · exact .refl _
    · exact r4
    · exact r2
    · exact r6
    · exact r1
    · exact r5
    · exact r3
    · exact r7

abbrev pinnedCoarse : Pinned modelCoarse := pinnedMid.coarsen Prod.fst

def c01 : Edge modelCoarse := ⟨(false, (), true), ⟨origin8, tick8 origin8, rfl, rfl, rfl⟩⟩
def c10 : Edge modelCoarse := ⟨(true, (), false), ⟨(true, false, false), (false, true, false), rfl, rfl, rfl⟩⟩

theorem coarse_edge_cases (e : Edge modelCoarse) : e = c01 ∨ e = c10 := by
  obtain ⟨⟨x, a, y⟩, s, t, hst, hs, ht⟩ := e
  change t = tick8 s at hst; subst hst
  change s.1 = x at hs; change (!s.1) = y at ht
  cases a
  rcases s with ⟨b, d, z⟩
  cases b <;> cases hs <;> cases ht
  · left; rfl
  · right; rfl

theorem coarse_pin_iff (x : modelCoarse.Point) : pinnedCoarse.isPinObs x.val ↔ x.val = false := by
  constructor
  · rintro ⟨s, rfl, hs⟩; exact hs.symm
  · intro h; exact ⟨origin8, rfl, h.symm⟩

def coarseGainOf {G : Type} [Group G] (h : G) : pinnedCoarse.Gain G where
  val e := if e.val.1 = false then 1 else h
  loop_one e he := by rcases coarse_edge_cases e with rfl | rfl <;> cases he
  pin_one e hx hy := by
    rcases coarse_edge_cases e with rfl | rfl
    · exact False.elim (Bool.noConfusion ((coarse_pin_iff c01.tgt).mp hy))
    · exact False.elim (Bool.noConfusion ((coarse_pin_iff c10.src).mp hx))

noncomputable def coarseH1Equiv (G : Type) [Group G] : pinnedCoarse.ElemH1 G ≃ G := by
  refine (pinnedCoarse.elemH1EquivGainClass G).trans {
    toFun := Quotient.lift (fun α => α.val c01 * α.val c10) (by
      rintro α β ⟨f, hf⟩
      have hf0 : f.val c01.src = 1 := f.property c01.src ((coarse_pin_iff c01.src).mpr rfl)
      have hsrc : c10.src = c01.tgt := Subtype.ext rfl
      have htgt : c10.tgt = c01.src := Subtype.ext rfl
      rw [hf c01, hf c10, hsrc, htgt, hf0]
      simp [mul_assoc])
    invFun := fun h => ⟦coarseGainOf h⟧
    left_inv := fun q => Quotient.inductionOn q fun α => by
      apply Quotient.sound
      refine ⟨⟨fun x => if x.val = false then 1 else (α.val c01)⁻¹, fun x hx => by
        dsimp only; rw [if_pos ((coarse_pin_iff x).mp hx)]⟩, fun e => ?_⟩
      rcases coarse_edge_cases e with rfl | rfl
      · change α.val c01 = 1 * 1 * ((α.val c01)⁻¹)⁻¹; simp
      · change α.val c10 = (α.val c01)⁻¹ * (α.val c01 * α.val c10) * (1 : G)⁻¹; simp
    right_inv := fun h => by change (1 : G) * h = h; exact one_mul h
  }

theorem coarseH1Equiv_symm_gain {G : Type} [Group G] (h : G) :
    pinnedCoarse.elemH1EquivGainClass G ((coarseH1Equiv G).symm h) = ⟦coarseGainOf h⟧ := by
  unfold coarseH1Equiv
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

def m0 : Edge modelMid := ⟨((false, false), (), (true, false)), ⟨(false, false, false), (true, false, false), rfl, rfl, rfl⟩⟩
def m1 : Edge modelMid := ⟨((true, false), (), (false, true)), ⟨(true, false, false), (false, true, false), rfl, rfl, rfl⟩⟩
def m2 : Edge modelMid := ⟨((false, true), (), (true, true)), ⟨(false, true, false), (true, true, false), rfl, rfl, rfl⟩⟩
def m3 : Edge modelMid := ⟨((true, true), (), (false, false)), ⟨(true, true, false), (false, false, true), rfl, rfl, rfl⟩⟩

theorem mid_edge_cases (e : Edge modelMid) : e = m0 ∨ e = m1 ∨ e = m2 ∨ e = m3 := by
  obtain ⟨⟨x, a, y⟩, s, t, hst, hs, ht⟩ := e
  change t = tick8 s at hst; subst hst
  change obsMid s = x at hs; change obsMid (tick8 s) = y at ht
  cases a
  rcases s with ⟨b, d, z⟩
  cases b <;> cases d <;> cases hs <;> cases ht
  · left; rfl
  · right; right; left; rfl
  · right; left; rfl
  · right; right; right; rfl

theorem mid_pin_iff (x : modelMid.Point) : pinnedMid.isPinObs x.val ↔ x.val = (false, false) := by
  constructor
  · rintro ⟨s, rfl, hs⟩; exact hs.symm
  · intro h; exact ⟨origin8, rfl, h.symm⟩

def midGainOf {G : Type} [Group G] (h : G) : pinnedMid.Gain G where
  val e := if e.val.1 = (true, true) then h else 1
  loop_one e he := by rcases mid_edge_cases e with rfl | rfl | rfl | rfl <;> cases he
  pin_one e hx hy := by
    rcases mid_edge_cases e with rfl | rfl | rfl | rfl
    · exact False.elim (by have := (mid_pin_iff m0.tgt).mp hy; cases this)
    · exact False.elim (by have := (mid_pin_iff m1.src).mp hx; cases this)
    · exact False.elim (by have := (mid_pin_iff m2.src).mp hx; cases this)
    · exact False.elim (by have := (mid_pin_iff m3.src).mp hx; cases this)

noncomputable def midH1Equiv (G : Type) [Group G] : pinnedMid.ElemH1 G ≃ G := by
  refine (pinnedMid.elemH1EquivGainClass G).trans {
    toFun := Quotient.lift (fun α => α.val m0 * α.val m1 * α.val m2 * α.val m3) (by
      rintro α β ⟨f, hf⟩
      have hf0 : f.val m0.src = 1 := f.property m0.src ((mid_pin_iff m0.src).mpr rfl)
      have h1 : m1.src = m0.tgt := Subtype.ext rfl
      have h2 : m2.src = m1.tgt := Subtype.ext rfl
      have h3 : m3.src = m2.tgt := Subtype.ext rfl
      have h4 : m3.tgt = m0.src := Subtype.ext rfl
      rw [hf m0, hf m1, hf m2, hf m3, h1, h2, h3, h4, hf0]
      simp [mul_assoc])
    invFun := fun h => ⟦midGainOf h⟧
    left_inv := fun q => Quotient.inductionOn q fun α => by
      apply Quotient.sound
      let fVal : modelMid.Point → G := fun x =>
        match x.val with
        | (false, false) => 1
        | (true, false) => (α.val m0)⁻¹
        | (false, true) => (α.val m0 * α.val m1)⁻¹
        | (true, true) => (α.val m0 * α.val m1 * α.val m2)⁻¹
      refine ⟨⟨fVal, fun x hx => by
        dsimp only [fVal]; rw [(mid_pin_iff x).mp hx]⟩, fun e => ?_⟩
      rcases mid_edge_cases e with rfl | rfl | rfl | rfl
      · change α.val m0 = 1 * 1 * ((α.val m0)⁻¹)⁻¹; simp
      · change α.val m1 = (α.val m0)⁻¹ * 1 * ((α.val m0 * α.val m1)⁻¹)⁻¹; simp
      · change α.val m2 = (α.val m0 * α.val m1)⁻¹ * 1 * ((α.val m0 * α.val m1 * α.val m2)⁻¹)⁻¹
        simp [mul_assoc]
      · change α.val m3 = (α.val m0 * α.val m1 * α.val m2)⁻¹ *
          (α.val m0 * α.val m1 * α.val m2 * α.val m3) * (1 : G)⁻¹
        simp [mul_assoc]
    right_inv := fun h => by change (1 : G) * 1 * 1 * h = h; simp
  }

theorem midH1Equiv_symm_gain {G : Type} [Group G] (h : G) :
    pinnedMid.elemH1EquivGainClass G ((midH1Equiv G).symm h) = ⟦midGainOf h⟧ := by
  unfold midH1Equiv
  rw [Equiv.symm_trans_apply, Equiv.apply_symm_apply]
  rfl

/-- Under observation refinement `Prod.fst : (b, d) ↦ b`, the canonical pullback
`q* : H¹(2-cycle; G) → H¹(4-cycle; G)` is the squaring map `h ↦ h²`. -/
theorem tower_pullback_eq_sq {G : Type} [Group G] (h : G) :
    midH1Equiv G (pinnedMid.pullback Prod.fst ((coarseH1Equiv G).symm h)) = h * h := by
  unfold pullback midH1Equiv
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply]
  rw [coarseH1Equiv_symm_gain]
  change (1 : G) * h * 1 * h = h * h
  simp

private def cycle8 : LatWalk modelMid origin8 origin8 :=
  .fwd (a := ()) (rfl : modelMid.step (false, false, false) () (true, false, false))
    (.fwd (a := ()) (rfl : modelMid.step (true, false, false) () (false, true, false))
      (.fwd (a := ()) (rfl : modelMid.step (false, true, false) () (true, true, false))
        (.fwd (a := ()) (rfl : modelMid.step (true, true, false) () (false, false, true))
          (.fwd (a := ()) (rfl : modelMid.step (false, false, true) () (true, false, true))
            (.fwd (a := ()) (rfl : modelMid.step (true, false, true) () (false, true, true))
              (.fwd (a := ()) (rfl : modelMid.step (false, true, true) () (true, true, true))
                (.fwd (a := ()) (rfl : modelMid.step (true, true, true) () (false, false, false)) .nil)))))))

/-- Exact realizability at the 4-cycle intermediate level: `h'` is realizable iff `(h')² = 1`. -/
theorem tower_mid_realizable_iff {G : Type} [Group G] (h : G) :
    pinnedMid.Realizable ((midH1Equiv G).symm h) ↔ h * h = 1 := by
  constructor
  · intro hreal
    have hhol := (realizable_iff_latent_holonomy_one pinnedMid _).mp hreal
      origin8 origin8 rfl rfl cycle8
    have hval : cycle8.project.classHol (S := pinnedMid) ((midH1Equiv G).symm h)
        ⟨origin8, rfl, rfl⟩ ⟨origin8, rfl, rfl⟩ = h * h := by
      unfold ObsWalk.classHol
      rw [midH1Equiv_symm_gain]
      change (1 : G) * (1 * (1 * (h * (1 * (1 * (1 * (h * 1))))))) = h * h
      simp
    exact hval.symm.trans hhol
  · intro hsq
    rw [realizable_iff_pullback_full_eq_one]
    apply (pinnedMid.full.elemH1EquivGainClass G).injective
    rw [pinnedMid.full.elemH1EquivGainClass_one]
    unfold pullback
    rw [Equiv.apply_symm_apply]
    change Quotient.map (pinnedMid.full.pullbackGain modelMid.obs) _
        (pinnedMid.elemH1EquivGainClass G ((midH1Equiv G).symm h)) = 1
    rw [midH1Equiv_symm_gain]
    change Quotient.map (pinnedMid.full.pullbackGain modelMid.obs) _ ⟦midGainOf h⟧ = ⟦Gain.one _ G⟧
    apply Quotient.sound
    let v : State8 → G := fun s => if s.2.2 then h else 1
    refine ⟨⟨fun x => v x.val, fun x hx => by
      dsimp only
      obtain ⟨s, rfl, hs⟩ := hx
      change origin8 = x.val at hs
      rw [← hs]; rfl⟩, fun e => ?_⟩
    obtain ⟨⟨s, a, t⟩, u, w, hst, hu, hw⟩ := e
    change u = s at hu; change w = t at hw
    subst s; subst t
    change w = tick8 u at hst; subst w
    change (1 : G) = v u * (if obsMid u = (true, true) then h else 1) * (v (tick8 u))⁻¹
    rcases u with ⟨b, d, z⟩
    cases b <;> cases d <;> cases z
    · simp [v, obsMid, tick8]
    · simp [v, obsMid, tick8]
    · simp [v, obsMid, tick8]
    · simp [v, obsMid, tick8]
    · simp [v, obsMid, tick8]
    · simp [v, obsMid, tick8]
    · simp [v, obsMid, tick8]
    · change (1 : G) = h * h * (1 : G)⁻¹
      rw [hsq, inv_one, mul_one]

/-- Exact realizability at the 2-cycle coarse level follows immediately from the
preimage law `Realizable_C = (q*)⁻¹(Realizable_M)`: `h` is realizable iff `h⁴ = 1`. -/
theorem tower_coarse_realizable_iff {G : Type} [Group G] (h : G) :
    pinnedCoarse.Realizable ((coarseH1Equiv G).symm h) ↔ h * h * h * h = 1 := by
  rw [realizable_coarsen_iff pinnedMid Prod.fst]
  have hpb : pinnedMid.pullback Prod.fst ((coarseH1Equiv G).symm h) =
      (midH1Equiv G).symm (h * h) := by
    apply (midH1Equiv G).injective
    rw [Equiv.apply_symm_apply]
    exact tower_pullback_eq_sq h
  rw [hpb, tower_mid_realizable_iff]
  simp only [mul_assoc]

/-- Noncommutative `S₄` tower statistics:
- `|H¹(2-cycle; S₄)| = 24`, `|Realizable_C| = 16` (strict image; 8 3-cycles excluded),
- `|ker(q*)| = 10` (9 nontrivial obstructions repaired),
- `|Realizable_M| = 10`, while `|q*(Realizable_C)| = 4` (6 single transpositions unlocked),
- fibres of `q*` over `Realizable_M` have sizes 10 (over `1`), 2 (over `(0 2)(1 3)`),
  and 0 (over `(0 1)`), refuting any product splitting. -/
theorem tower_S4_structure :
    let S4 := Equiv.Perm (Fin 4)
    Nat.card (pinnedCoarse.ElemH1 S4) = 24 ∧
    Nat.card {c : pinnedCoarse.ElemH1 S4 // pinnedCoarse.Realizable c} = 16 ∧
    Nat.card {c : pinnedCoarse.ElemH1 S4 // pinnedMid.pullback Prod.fst c = 1} = 10 ∧
    Nat.card {c : pinnedMid.ElemH1 S4 // pinnedMid.Realizable c} = 10 ∧
    Nat.card {c : pinnedMid.ElemH1 S4 //
      ∃ d : pinnedCoarse.ElemH1 S4, pinnedCoarse.Realizable d ∧ pinnedMid.pullback Prod.fst d = c} = 4 ∧
    Nat.card {d : pinnedCoarse.ElemH1 S4 //
      pinnedMid.pullback Prod.fst d = (midH1Equiv S4).symm (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3)} = 2 ∧
    (pinnedMid.Realizable ((midH1Equiv S4).symm (Equiv.swap (0 : Fin 4) 1)) ∧
      ¬ ∃ d : pinnedCoarse.ElemH1 S4,
        pinnedMid.pullback Prod.fst d = (midH1Equiv S4).symm (Equiv.swap (0 : Fin 4) 1)) := by
  let S4 := Equiv.Perm (Fin 4)
  have hmid1 : midH1Equiv S4 1 = 1 := by
    unfold midH1Equiv
    simp only [Equiv.trans_apply, pinnedMid.elemH1EquivGainClass_one]
    change (1 : S4) * 1 * 1 * 1 = 1
    simp
  have hpb_eq (d : pinnedCoarse.ElemH1 S4) :
      midH1Equiv S4 (pinnedMid.pullback Prod.fst d) =
        coarseH1Equiv S4 d * coarseH1Equiv S4 d := by
    have h := tower_pullback_eq_sq (coarseH1Equiv S4 d)
    rwa [(coarseH1Equiv S4).symm_apply_apply] at h
  have eRealC : {c : pinnedCoarse.ElemH1 S4 // pinnedCoarse.Realizable c} ≃
      {h : S4 // h * h * h * h = 1} :=
    { toFun := fun c => ⟨coarseH1Equiv S4 c.val, by
        have hc := c.property
        rw [← (coarseH1Equiv S4).symm_apply_apply c.val] at hc
        exact (tower_coarse_realizable_iff _).mp hc⟩
      invFun := fun h => ⟨(coarseH1Equiv S4).symm h.val, (tower_coarse_realizable_iff h.val).mpr h.property⟩
      left_inv := fun c => Subtype.ext ((coarseH1Equiv S4).symm_apply_apply c.val)
      right_inv := fun h => Subtype.ext ((coarseH1Equiv S4).apply_symm_apply h.val) }
  have eKer : {c : pinnedCoarse.ElemH1 S4 // pinnedMid.pullback Prod.fst c = 1} ≃
      {h : S4 // h * h = 1} :=
    { toFun := fun c => ⟨coarseH1Equiv S4 c.val, by
        rw [← hpb_eq c.val, c.property, hmid1]⟩
      invFun := fun h => ⟨(coarseH1Equiv S4).symm h.val, by
        apply (midH1Equiv S4).injective
        rw [hmid1, tower_pullback_eq_sq, h.property]⟩
      left_inv := fun c => Subtype.ext ((coarseH1Equiv S4).symm_apply_apply c.val)
      right_inv := fun h => Subtype.ext ((coarseH1Equiv S4).apply_symm_apply h.val) }
  have eRealM : {c : pinnedMid.ElemH1 S4 // pinnedMid.Realizable c} ≃
      {h : S4 // h * h = 1} :=
    { toFun := fun c => ⟨midH1Equiv S4 c.val, by
        have hc := c.property
        rw [← (midH1Equiv S4).symm_apply_apply c.val] at hc
        exact (tower_mid_realizable_iff _).mp hc⟩
      invFun := fun h => ⟨(midH1Equiv S4).symm h.val, (tower_mid_realizable_iff h.val).mpr h.property⟩
      left_inv := fun c => Subtype.ext ((midH1Equiv S4).symm_apply_apply c.val)
      right_inv := fun h => Subtype.ext ((midH1Equiv S4).apply_symm_apply h.val) }
  have eImg : {c : pinnedMid.ElemH1 S4 //
      ∃ d : pinnedCoarse.ElemH1 S4, pinnedCoarse.Realizable d ∧ pinnedMid.pullback Prod.fst d = c} ≃
      {h' : S4 // ∃ h : S4, h * h * h * h = 1 ∧ h * h = h'} :=
    { toFun := fun c => ⟨midH1Equiv S4 c.val, by
        obtain ⟨d, hd, hEq⟩ := c.property
        refine ⟨coarseH1Equiv S4 d, ?_, ?_⟩
        · rw [← (coarseH1Equiv S4).symm_apply_apply d] at hd
          exact (tower_coarse_realizable_iff _).mp hd
        · rw [← hEq]; exact (hpb_eq d).symm⟩
      invFun := fun h' => ⟨(midH1Equiv S4).symm h'.val, by
        obtain ⟨h, h4, hsq⟩ := h'.property
        refine ⟨(coarseH1Equiv S4).symm h, (tower_coarse_realizable_iff h).mpr h4, ?_⟩
        apply (midH1Equiv S4).injective
        rw [Equiv.apply_symm_apply, tower_pullback_eq_sq, hsq]⟩
      left_inv := fun c => Subtype.ext ((midH1Equiv S4).symm_apply_apply c.val)
      right_inv := fun h => Subtype.ext ((midH1Equiv S4).apply_symm_apply h.val) }
  have eFib2 : {d : pinnedCoarse.ElemH1 S4 //
      pinnedMid.pullback Prod.fst d = (midH1Equiv S4).symm (Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3)} ≃
      {h : S4 // h * h = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 1 3} :=
    { toFun := fun d => ⟨coarseH1Equiv S4 d.val, by
        rw [← hpb_eq d.val, d.property, Equiv.apply_symm_apply]⟩
      invFun := fun h => ⟨(coarseH1Equiv S4).symm h.val, by
        apply (midH1Equiv S4).injective
        rw [Equiv.apply_symm_apply, tower_pullback_eq_sq, h.property]⟩
      left_inv := fun d => Subtype.ext ((coarseH1Equiv S4).symm_apply_apply d.val)
      right_inv := fun h => Subtype.ext ((coarseH1Equiv S4).apply_symm_apply h.val) }
  have hV4_iff (h' : S4) :
      (∃ h : S4, h * h * h * h = 1 ∧ h * h = h') ↔
        (h' = 1 ∨ h' = Equiv.swap 0 1 * Equiv.swap 2 3 ∨
         h' = Equiv.swap 0 2 * Equiv.swap 1 3 ∨ h' = Equiv.swap 0 3 * Equiv.swap 1 2) := by
    let s1 : S4 := Equiv.swap 0 1 * Equiv.swap 2 3
    let s2 : S4 := Equiv.swap 0 2 * Equiv.swap 1 3
    let s3 : S4 := Equiv.swap 0 3 * Equiv.swap 1 2
    constructor
    · rintro ⟨h, h4, rfl⟩
      let y : S4 := h * h
      have hy2 : ∀ i : Fin 4, y (y i) = i := fun i => congrArg (fun p : S4 => p i) h4
      by_cases hy1 : y = 1
      · left; exact hy1
      · -- A nontrivial involution in S₄ that is a square must be fixed-point-free.
        have hnofix : ∀ a : Fin 4, y a ≠ a := by
          intro a ha
          have hex : ∃ b : Fin 4, y b ≠ b := by
            by_contra hall
            exact hy1 (Equiv.ext fun b => Classical.not_not.mp fun hb => hall ⟨b, hb⟩)
          obtain ⟨b, hb⟩ := hex
          have hyc : y (y b) = b := hy2 b
          have hmoved : ∀ u : Fin 4, y u ≠ u → u = b ∨ u = y b := by
            intro u hu
            have hu_ne_a : u ≠ a := fun h' => hu (h' ▸ ha)
            have hba : b ≠ a := fun h' => hb (h' ▸ ha)
            have hyba : y b ≠ a := fun h' => hba (y.injective (h'.trans ha.symm))
            by_contra hnot
            have hub : u ≠ b := fun h' => hnot (Or.inl h')
            have huyb : u ≠ y b := fun h' => hnot (Or.inr h')
            have hyu_ne_a : y u ≠ a := fun h' => hu_ne_a (y.injective (h'.trans ha.symm))
            have hyu_ne_b : y u ≠ b := fun h' => huyb (y.injective (h'.trans hyc.symm))
            have hyu_ne_yb : y u ≠ y b := fun h' => hub (y.injective h')
            have hfour : ∀ (p q r x y' : Fin 4), p ≠ q → p ≠ r → q ≠ r →
                x ≠ p → x ≠ q → x ≠ r → y' ≠ p → y' ≠ q → y' ≠ r → x = y' := by
              intro p q r x y' hpq hpr hqr hxp hxq hxr hyp hyq hyr
              apply Fin.ext
              have := Fin.val_ne_of_ne hpq; have := Fin.val_ne_of_ne hpr
              have := Fin.val_ne_of_ne hqr; have := Fin.val_ne_of_ne hxp
              have := Fin.val_ne_of_ne hxq; have := Fin.val_ne_of_ne hxr
              have := Fin.val_ne_of_ne hyp; have := Fin.val_ne_of_ne hyq
              have := Fin.val_ne_of_ne hyr
              omega
            exact hu (hfour a b (y b) (y u) u hba.symm hyba.symm hb.symm
              hyu_ne_a hyu_ne_b hyu_ne_yb hu_ne_a hub huyb)
          have hhb_moved : y (h b) ≠ h b := by
            intro heq
            have hcomm : y (h b) = h (y b) := rfl
            rw [hcomm] at heq
            exact hb (h.injective heq)
          rcases hmoved (h b) hhb_moved with h1 | h2
          · exact hb (show h (h b) = b by rw [h1, h1])
          · have hhc_moved : y (h (y b)) ≠ h (y b) := by
              intro heq
              have hcomm : y (h (y b)) = h (y (y b)) := rfl
              rw [hcomm, hyc] at heq
              exact hb (h.injective heq.symm)
            rcases hmoved (h (y b)) hhc_moved with h3 | h4'
            · exact hb (show h (h b) = b by rw [h2, h3])
            · exact hb (h.injective (h4'.trans h2.symm))
        have hcase : ∀ (f : Fin 4 → Fin 4), (∀ i, f (f i) = i) → (∀ i, f i ≠ i) →
            (∀ i, f i = s1 i) ∨ (∀ i, f i = s2 i) ∨ (∀ i, f i = s3 i) := by
          intro f hff hnf
          have h0 : f 0 = 1 ∨ f 0 = 2 ∨ f 0 = 3 := by
            have := Fin.val_ne_of_ne (hnf 0)
            have hv : (f 0).val = 1 ∨ (f 0).val = 2 ∨ (f 0).val = 3 := by omega
            rcases hv with hv | hv | hv
            · left; exact Fin.ext hv
            · right; left; exact Fin.ext hv
            · right; right; exact Fin.ext hv
          rcases h0 with h0 | h0 | h0
          · left
            have h1 : f 1 = 0 := by rw [← h0, hff 0]
            have h2 : f 2 = 3 := by
              have h20 : f 2 ≠ 0 := fun e => by
                have := congrArg f e; rw [hff, h0] at this; exact absurd this (by decide)
              have h21 : f 2 ≠ 1 := fun e => by
                have := congrArg f e; rw [hff, h1] at this; exact absurd this (by decide)
              have := Fin.val_ne_of_ne h20; have := Fin.val_ne_of_ne h21
              have := Fin.val_ne_of_ne (hnf 2)
              exact Fin.ext (by omega)
            have h3 : f 3 = 2 := by rw [← h2, hff 2]
            intro i
            match i with
            | 0 => exact h0.trans (by decide)
            | 1 => exact h1.trans (by decide)
            | 2 => exact h2.trans (by decide)
            | 3 => exact h3.trans (by decide)
          · right; left
            have h2 : f 2 = 0 := by rw [← h0, hff 0]
            have h1 : f 1 = 3 := by
              have h10 : f 1 ≠ 0 := fun e => by
                have := congrArg f e; rw [hff, h0] at this; exact absurd this (by decide)
              have h12 : f 1 ≠ 2 := fun e => by
                have := congrArg f e; rw [hff, h2] at this; exact absurd this (by decide)
              have := Fin.val_ne_of_ne h10; have := Fin.val_ne_of_ne h12
              have := Fin.val_ne_of_ne (hnf 1)
              exact Fin.ext (by omega)
            have h3 : f 3 = 1 := by rw [← h1, hff 1]
            intro i
            match i with
            | 0 => exact h0.trans (by decide)
            | 1 => exact h1.trans (by decide)
            | 2 => exact h2.trans (by decide)
            | 3 => exact h3.trans (by decide)
          · right; right
            have h3 : f 3 = 0 := by rw [← h0, hff 0]
            have h1 : f 1 = 2 := by
              have h10 : f 1 ≠ 0 := fun e => by
                have := congrArg f e; rw [hff, h0] at this; exact absurd this (by decide)
              have h13 : f 1 ≠ 3 := fun e => by
                have := congrArg f e; rw [hff, h3] at this; exact absurd this (by decide)
              have := Fin.val_ne_of_ne h10; have := Fin.val_ne_of_ne h13
              have := Fin.val_ne_of_ne (hnf 1)
              exact Fin.ext (by omega)
            have h2 : f 2 = 1 := by rw [← h1, hff 1]
            intro i
            match i with
            | 0 => exact h0.trans (by decide)
            | 1 => exact h1.trans (by decide)
            | 2 => exact h2.trans (by decide)
            | 3 => exact h3.trans (by decide)
        rcases hcase y hy2 hnofix with he | he | he
        · right; left; exact Equiv.ext he
        · right; right; left; exact Equiv.ext he
        · right; right; right; exact Equiv.ext he
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 2 * Equiv.swap 2 1 * Equiv.swap 1 3, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 2 * Equiv.swap 2 3, by decide, by decide⟩
      · exact ⟨Equiv.swap 0 1 * Equiv.swap 1 3 * Equiv.swap 3 2, by decide, by decide⟩
  have h4_iff (h : S4) : (h * h * h * h = 1) ↔ (∀ i : Fin 4, h (h (h (h i))) = i) :=
    ⟨fun h4 i => congrArg (fun p : S4 => p i) h4, fun hi => Equiv.ext hi⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Nat.card_congr (coarseH1Equiv S4), Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr eRealC, Nat.card_congr (Equiv.subtypeEquivRight h4_iff),
        Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr eKer, Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr eRealM, Nat.card_eq_fintype_card]; decide
  · rw [Nat.card_congr eImg, Nat.card_congr (Equiv.subtypeEquivRight hV4_iff),
        Nat.card_eq_fintype_card]
    decide
  · rw [Nat.card_congr eFib2, Nat.card_eq_fintype_card]; decide
  · rw [tower_mid_realizable_iff]; decide
  · rintro ⟨d, hd⟩
    have hsq : coarseH1Equiv S4 d * coarseH1Equiv S4 d = Equiv.swap (0 : Fin 4) 1 := by
      rw [← hpb_eq d, hd, Equiv.apply_symm_apply]
    have hno : ∀ h : S4, h * h ≠ Equiv.swap (0 : Fin 4) 1 := by decide
    exact hno (coarseH1Equiv S4 d) hsq

/-- No product splitting of realizable classes exists for the `S₄` recurrent tower
(even ignoring compatibility with `q*`, `10` does not divide `16`). -/
theorem tower_S4_no_product_splitting :
    ¬ ∃ (K : Type),
        Nonempty ({c : pinnedCoarse.ElemH1 (Equiv.Perm (Fin 4)) // pinnedCoarse.Realizable c} ≃
          {c : pinnedMid.ElemH1 (Equiv.Perm (Fin 4)) // pinnedMid.Realizable c} × K) := by
  rintro ⟨K, ⟨e⟩⟩
  have hst := tower_S4_structure
  have hcard := Nat.card_congr e
  rw [Nat.card_prod, hst.2.1, hst.2.2.2.1] at hcard
  omega

end Grounding.Recurrent
