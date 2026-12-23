import Recovery

/-! A uniform penalty for fixing both queries before seeing either bit.
No compactness, differentiation or uniqueness hypotheses. Costs are divided by
world distance. `margin` is a lower bound on the excess of the *sum* of risks. -/
noncomputable section
namespace Recovery
open Finset

variable (P : Params)
def delta := P.p - value P
def slope := P.k^2 - 1
def margin := slope P * delta P ^ 2

lemma delta_pos : 0 < delta P := by
  have e : delta P = P.h * (P.p * (opt P - P.k)^2) := by
    have u := (opt_spec P).2
    have up : 0 < opt P := best_pos _ _ _
    change P.p - (P.p*(P.p+(1-P.p))-P.h*gain P P.p (1-P.p) (opt P)) = _
    unfold gain
    rw [show (1-P.k/opt P)*(1-P.p) = (opt P-P.k)*opt P*P.p by
      rw [← u]; field_simp]
    ring
  rw [e]
  exact mul_pos P.hh (mul_pos (pp P) (sq_pos_of_pos (sub_pos.mpr (opt_spec P).1)))

lemma margin_pos (hk : 1 < P.k) : 0 < margin P :=
  mul_pos (show 0 < slope P by unfold slope; nlinarith) (sq_pos_of_pos (delta_pos P))

lemma slope_nn : 0 ≤ slope P := by unfold slope; nlinarith [P.hk]
lemma slope_bound : slope P * P.p ≤ 1 := by unfold slope; linarith [P.active,pp P]
lemma delta_le : delta P ≤ P.p := by
  have h := (opt_spec P).1.le
  have hh := (pp P).trans_le (le_hi h)
  have t : 0 < 1-P.p := by linarith [half P]
  unfold delta value
  rw [exact_cost]
  exact sub_le_self _ (add_nonneg (mul_pos (pp P) hh).le (mul_pos t (lo_pos h)).le)
lemma margin_le : margin P ≤ delta P := by
  have h := (mul_le_mul_of_nonneg_left (delta_le P) (slope_nn P)).trans (slope_bound P)
  unfold margin
  linarith only [mul_le_mul_of_nonneg_right h (delta_pos P).le]

variable {P} {c d u L : ℝ}

/-- The loss sum of AND is monotone in either error. Its larger coefficient
multiplies the second error, so push that error down on the arc. -/
def both (a b c d : ℝ) := a*c + b + d - b*d

lemma tilt (hu : P.k ≤ u) : P.k^2*(P.p-lo P u) ≤ hi P u-P.p := by
  have e : P.k*u*(P.p-lo P u) = hi P u-P.p := by
    have up := (kp P).trans_le hu
    unfold hi lo; field_simp; ring
  rw [← e, sq]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu (kp P).le)
    (sub_nonneg.mpr (lo_le hu))

lemma arc_total (hu : P.k ≤ u) : 2*P.p ≤ hi P u + lo P u := by
  have m := mul_nonneg (slope_nn P) (sub_nonneg.mpr (lo_le hu))
  unfold slope at m
  linarith [tilt hu]

lemma exp_total (q : Experiment P) : 2*P.p ≤ q.a + q.b := by
  rcases q.covered with h|⟨u,hu,h|h⟩
  · exact (half P).le.trans_eq h.symm
  all_goals linarith [h.1,h.2,arc_total hu]

def Experiment.reflect (q : Experiment P) : Experiment P := by
  refine ⟨q.b,q.a,q.h₁,q.h₀,by linarith [q.ordered],?_⟩
  rcases q.covered with t|⟨u,hu,h|h⟩
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨u,hu,Or.inr h.symm⟩
  · exact Or.inr ⟨u,hu,Or.inl h.symm⟩

def ArcBound (P : Params) (L : ℝ) := ∀ u v, P.k ≤ u → P.k ≤ v →
  L ≤ both (hi P u) (lo P u) (hi P v) (lo P v)

lemma ArcBound.le (h : ArcBound P L) : L ≤ 2*P.p := by
  have t := h _ _ le_rfl le_rfl
  rw [(basic P).1,(basic P).2] at t
  unfold both at t; linarith

private lemma push (q : Experiment P) (hs : L ≤ 2*P.p) (ht : 2*P.p ≤ c+d) (ho : c+d ≤ 1)
    (h : ∀ u, P.k ≤ u → hi P u + lo P u ≤ 1 → L ≤ both (hi P u) (lo P u) c d) :
    L ≤ both q.a q.b c d := by
  have r := reduce q (A := 0) (B := 1) (C := c) (D := d) (L := L)
    (by linarith [half P]) (hs.trans ht) (by
      intro u hu i
      have w := h u hu i
      have m := mul_nonneg (sub_nonneg.mpr ((lo_le hu).trans (le_hi hu))) (sub_nonneg.mpr ho)
      unfold both at w; unfold mix; constructor <;> linarith)
  unfold mix at r; unfold both; linarith

lemma ArcBound.and (h : ArcBound P L) (x y : Experiment P) : L ≤ both x.a x.b y.a y.b := by
  apply push x h.le (exp_total y) y.ordered
  intro u hu i
  rw [show both (hi P u) (lo P u) y.a y.b = both y.a y.b (hi P u) (lo P u) by unfold both; ring]
  apply push y h.le (arc_total hu) i
  exact fun v hv _ => h v u hv hu

/-- Even arbitrary metric estimates cannot beat the best of AND, OR and either bit. -/
lemma ArcBound.lower (h : ArcBound P L) {Q : Type} (E : Q → Experiment P) (t : Tree Q) (same : t.zero.query = t.one.query) :
    L ≤ minus (fun q => (E q).a) t + plus (fun q => (E q).b) t := by
  let x := E t.query
  let y := E t.one.query
  have a : x.b ≤ 1-x.a := by linarith [x.ordered]
  have b : x.a ≤ 1-x.b := by linarith [x.ordered]
  have c : y.b ≤ 1-y.a := by linarith [y.ordered]
  have d : y.a ≤ 1-y.b := by linarith [y.ordered]
  have l := terminal t.zero.zero (mul_nonneg (x.h₁.trans a) (y.h₁.trans c)) (mul_nonneg x.h₁ y.h₁)
  have r := terminal t.one.one (mul_nonneg x.h₀ y.h₀) (mul_nonneg (x.h₀.trans b) (y.h₀.trans d))
  rw [min_eq_right (mul_le_mul a c y.h₁ (x.h₁.trans a))] at l
  rw [min_eq_left (mul_le_mul b d y.h₀ (x.h₀.trans b))] at r
  have u := terminal t.zero.one (mul_nonneg (x.h₁.trans a) y.h₀) (mul_nonneg x.h₁ (y.h₀.trans d))
  have v := terminal t.one.zero (mul_nonneg x.h₀ (y.h₁.trans c)) (mul_nonneg (x.h₀.trans b) y.h₁)
  have ab := h.and x y
  have ba : L ≤ both x.b x.a y.b y.a := h.and x.reflect y.reflect
  unfold both at ab ba
  unfold minus plus neg pos mix
  rw [same]
  change _ ≤ (1-x.a)*((1-y.a)*_+y.a*_)+x.a*((1-y.a)*_+y.a*_)+
    ((1-x.b)*((1-y.b)*_+y.b*_)+x.b*((1-y.b)*_+y.b*_))
  rcases min_choice ((1-x.a)*y.a) (x.b*(1-y.b)) with g|g <;>
    rcases min_choice (x.a*(1-y.a)) ((1-x.b)*y.b) with f|f <;>
    rw [g] at u <;> rw [f] at v <;>
    linarith only [l,r,u,v,h.le,exp_total x,exp_total y,ab,ba]

def FixedGuarantee {Q : Type} {E : Q → Experiment P} (F : Laws E) (S : Strategy Q) (z : ℝ) : Prop :=
  (∀ i, (S.t i).zero.query = (S.t i).one.query) ∧
  (∀ r ∈ F.minusSet, ∑ i, S.w i * minus r (S.t i) ≤ z) ∧
  (∀ r ∈ F.plusSet, ∑ i, S.w i * plus r (S.t i) ≤ z)

def fixed {Q : Type} {E : Q → Experiment P} (F : Laws E) : Set ℝ := {z | ∃ S, FixedGuarantee F S z}

theorem ArcBound.bound (w : ArcBound P L) {Q : Type} {E : Q → Experiment P} (F : Laws E) :
    L/2 ∈ lowerBounds (fixed F) := by
  rintro z ⟨S,h,h₀,h₁⟩
  specialize h₀ _ F.left
  specialize h₁ _ F.right
  have l := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (w.lower E (S.t i) (h i)) (S.nonneg i))
  simp only [← sum_mul, S.total, one_mul, mul_add, sum_add_distrib] at l
  linarith

/-- Interpolate the support with the trivial bound at the lower error. -/
private lemma blend (hu : P.k ≤ u) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ P.p) :
    value P + slope P*r*(delta P-(P.p-lo P u)) ≤ P.p*hi P u + (1-P.p)*lo P u := by
  have f := (follow (pp P) (by linarith [half P] : P.p ≤ 1-P.p) hu).1
  have g := mul_nonneg (pp P).le (sub_nonneg.mpr ((lo_le hu).trans (le_hi hu)))
  have s := (mul_le_mul_of_nonneg_left hr' (slope_nn P)).trans (slope_bound P)
  unfold delta value
  linarith only [mul_nonneg (mul_nonneg (slope_nn P) hr) g,
    mul_le_mul_of_nonneg_left f (sub_nonneg.mpr s)]

lemma margin_arc (P : Params) : ArcBound P (2*value P + margin P) := by
  intro u v h i
  have hc : P.p-lo P v ≤ hi P v-P.p := by linarith [arc_total i]
  have cross := mul_le_mul (tilt h) hc (sub_nonneg.mpr (lo_le i)) (sub_nonneg.mpr (le_hi h))
  have g := blend h (delta_pos P).le (delta_le P)
  have t := blend i (sub_nonneg.mpr (lo_le h)) (sub_le_self _ (lo_pos h).le)
  unfold margin both; unfold slope at *
  linarith only [cross,g,t]

theorem fixed_bound {Q : Type} {E : Q → Experiment P} (F : Laws E) :
    value P + margin P/2 ∈ lowerBounds (fixed F) := by
  rw [show value P + margin P/2 = (2*value P + margin P)/2 by ring]
  exact (margin_arc P).bound F
end Recovery
#print axioms Recovery.fixed_bound
