import Debate.Game
import Mathlib.Algebra.Order.Pi

/-! The bounded guarantee regions are compact and convex even though the
exact risk vectors at a strategic reply need not form a convex set. -/
noncomputable section
namespace Debate.Arena
open Set
variable {W : Type}

abbrev Vec (W : Type) := W → ℝ

def blend (p : ℝ) (x y : Vec W) : Vec W := fun w => avg p (x w) (y w)
def answer (I : W → Band) (x y : Vec W) : Vec W := fun w => (I w).worst (x w) (y w)

def attainable (g : Arena W) := Set.range (@risk W g)

lemma compact_attainable (g : Arena W) : IsCompact g.attainable := by
  induction g with
  | pay f =>
    have h : attainable (.pay f) = {fun w => (f w : ℝ)} := by
      ext x
      constructor
      · rintro ⟨s,rfl⟩; cases s; rfl
      · rintro rfl; exact ⟨.done, rfl⟩
    rw [h]; exact isCompact_singleton
  | pick l r ih jh =>
    let f := fun z : ℝ × Vec W × Vec W => blend z.1 z.2.1 z.2.2
    have h : attainable (.pick l r) =
        f '' ((Icc (0:ℝ) 1) ×ˢ l.attainable ×ˢ r.attainable) := by
      ext x
      constructor
      · rintro ⟨s,rfl⟩
        cases s with
        | mix p u v => exact ⟨(p,risk u,risk v),⟨p.2, ⟨u,rfl⟩, ⟨v,rfl⟩⟩,rfl⟩
      · rintro ⟨⟨p,x,y⟩,⟨hp,⟨u,rfl⟩,⟨v,rfl⟩⟩,rfl⟩
        exact ⟨.mix ⟨p,hp⟩ u v,rfl⟩
    rw [h]
    apply (isCompact_Icc.prod (ih.prod jh)).image
    unfold f blend avg
    fun_prop
  | hear I l r ih jh =>
    let f := fun z : Vec W × Vec W => answer I z.1 z.2
    have h : attainable (.hear I l r) = f '' (l.attainable ×ˢ r.attainable) := by
      ext x
      constructor
      · rintro ⟨s,rfl⟩
        cases s with
        | follow u v => exact ⟨(risk u,risk v),⟨⟨u,rfl⟩, ⟨v,rfl⟩⟩,rfl⟩
      · rintro ⟨⟨x,y⟩,⟨⟨u,rfl⟩,⟨v,rfl⟩⟩,rfl⟩
        exact ⟨.follow u v,rfl⟩
    rw [h]
    apply (ih.prod jh).image
    unfold f answer Band.worst avg
    fun_prop

/-- Upper closure: one plan suffices simultaneously for all coordinates. -/
def guarantees (g : Arena W) : Set (Vec W) := {x | ∃ s : Plan g, risk s ≤ x}

lemma upper (g : Arena W) {x y : Vec W} (hx : x ∈ g.guarantees) (h : x ≤ y) :
    y ∈ g.guarantees := by
  obtain ⟨s,hs⟩ := hx
  exact ⟨s,hs.trans h⟩

lemma pick_join (l r : Arena W) :
    (pick l r).guarantees = convexJoin ℝ l.guarantees r.guarantees := by
  ext x
  rw [mem_convexJoin]
  constructor
  · rintro ⟨s,hs⟩
    cases s with
    | mix p u v =>
      let d := x - risk (.mix p u v)
      have hd : 0 ≤ d := sub_nonneg.mpr hs
      refine ⟨risk u+d,⟨u,le_add_of_nonneg_right hd⟩, risk v+d,
        ⟨v,le_add_of_nonneg_right hd⟩,p,1-p,p.2.1,sub_nonneg.mpr p.2.2,by ring,?_⟩
      funext w
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, d, Pi.sub_apply, risk, avg]
      ring
  · rintro ⟨a,⟨s,hs⟩,b,⟨t,ht⟩,p,q,hp,hq,h,rfl⟩
    have hp' : p ∈ Icc (0:ℝ) 1 := ⟨hp,by linarith⟩
    refine ⟨.mix ⟨p,hp'⟩ s t, fun w => ?_⟩
    change avg p (risk s w) (risk t w) ≤ p * a w + q * b w
    rw [show q = 1-p by linarith]
    exact avg_mono hp' (hs w) (ht w)

lemma convex_guarantees (g : Arena W) : Convex ℝ g.guarantees := by
  induction g with
  | pay f =>
    have h : (pay f).guarantees = Ici (fun w => (f w : ℝ)) := by
      ext x
      constructor
      · rintro ⟨s,hs⟩; cases s; exact hs
      · exact fun hx => ⟨.done,hx⟩
    rw [h]; exact convex_Ici _
  | pick l r ih jh => rw [pick_join]; exact ih.convexJoin jh
  | hear I l r ih jh =>
    rintro x ⟨s,hx⟩ y ⟨t,hy⟩ a b ha hb he
    cases s with | follow s₁ s₂ =>
    cases t with | follow t₁ t₂ =>
    obtain ⟨u,hu⟩ := ih (show risk s₁ ∈ l.guarantees from ⟨s₁,le_rfl⟩)
      (show risk t₁ ∈ l.guarantees from ⟨t₁,le_rfl⟩) ha hb he
    obtain ⟨v,hv⟩ := jh (show risk s₂ ∈ r.guarantees from ⟨s₂,le_rfl⟩)
      (show risk t₂ ∈ r.guarantees from ⟨t₂,le_rfl⟩) ha hb he
    refine ⟨.follow u v, fun w => ?_⟩
    obtain ⟨p,hp,h⟩ := (I w).attains (risk u w) (risk v w)
    rw [risk, ← h]
    refine (avg_mono ((I w).bounds hp) (hu w) (hv w)).trans ?_
    have h₁ := ((I w).le_worst hp (risk s₁ w) (risk s₂ w)).trans (hx w)
    have h₂ := ((I w).le_worst hp (risk t₁ w) (risk t₂ w)).trans (hy w)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left h₁ ha)
      (mul_le_mul_of_nonneg_left h₂ hb))
    unfold avg; ring

/-- Truncation loses no plan and yields a compact domain for minimax. -/
def region (g : Arena W) : Set (Vec W) := g.guarantees ∩ Icc 0 1

lemma in_region {g : Arena W} (s : Plan g) : risk s ∈ g.region :=
  ⟨⟨s,le_rfl⟩, fun w => (risk_bounds s w).1, fun w => (risk_bounds s w).2⟩

lemma region_nonempty (g : Arena W) : g.region.Nonempty := ⟨_, in_region g.defaultPlan⟩
lemma region_convex (g : Arena W) : Convex ℝ g.region :=
  g.convex_guarantees.inter (convex_Icc _ _)

lemma region_compact (g : Arena W) : IsCompact g.region := by
  let f := fun z : Vec W × Vec W => fun w => max (z.1 w) (z.2 w)
  have h : g.region = f '' (g.attainable ×ˢ Icc 0 1) := by
    ext x
    constructor
    · rintro ⟨⟨s,hs⟩,hx⟩
      exact ⟨(risk s,x),⟨⟨s,rfl⟩,hx⟩,funext fun w => max_eq_right (hs w)⟩
    · rintro ⟨⟨z,y⟩,⟨⟨s,rfl⟩,hy⟩,rfl⟩
      exact ⟨⟨s,fun _ => le_max_left _ _⟩,fun w => (hy.1 w).trans (le_max_right _ _),
        fun w => max_le (risk_bounds s w).2 (hy.2 w)⟩
  rw [h]
  apply (g.compact_attainable.prod isCompact_Icc).image
  unfold f
  fun_prop

end Debate.Arena
