import Debate.Channel

/-!
# Exact dual game

At a public reply the adversary splits *each* hidden world's mass in its
own interval. The verifier is allowed to optimize separately on the two
resulting mass vectors in the dual recursion. Sion justifies that order of
play, even at equality. In the actual game the verifier sees just the bit.
-/
noncomputable section
namespace Debate.Arena
open Set
variable {W : Type} [Fintype W]

def cost (m x : Vec W) := ∑ w, m w * x w

lemma cost_mono {m x y : Vec W} (hm : 0 ≤ m) (h : x ≤ y) : cost m x ≤ cost m y :=
  Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h w) (hm w)

lemma cost_avg (m x y : Vec W) (p : ℝ) : cost m (blend p x y) = avg p (cost m x) (cost m y) := by
  simp only [cost, blend, avg, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intros; ring

private theorem minimizer (g : Arena W) (m : Vec W) : ∃ x ∈ g.region, IsMinOn (cost m) g.region x :=
  g.region_compact.exists_isMinOn g.region_nonempty (by unfold cost; fun_prop)

/-- Best cost integrated against arbitrary (unnormalized) mass. -/
def value (g : Arena W) (m : Vec W) := cost m (g.minimizer m).choose

variable {m : Vec W} {l r g : Arena W}

lemma value_le (m : Vec W) {x : Vec W} (hx : x ∈ g.region) : g.value m ≤ cost m x :=
  (g.minimizer m).choose_spec.2 hx

lemma optimal (g : Arena W) (hm : 0 ≤ m) : ∃ s : Plan g, cost m (risk s) = g.value m := by
  obtain ⟨s,hs⟩ := (g.minimizer m).choose_spec.1.1
  exact ⟨s,le_antisymm (cost_mono hm hs) (value_le _ (in_region s))⟩

lemma value_nonneg (g : Arena W) (hm : 0 ≤ m) : 0 ≤ g.value m := by
  obtain ⟨s,hs⟩ := g.optimal hm
  rw [← hs]
  exact Finset.sum_nonneg fun w _ => mul_nonneg (hm w) (risk_bounds s w).1

lemma value_pay (f : W → Coin) (hm : 0 ≤ m) :
    (pay f).value m = cost m (fun w => (f w : ℝ)) := by
  obtain ⟨s,hs⟩ := (pay f).optimal hm
  cases s; exact hs.symm

lemma value_pick (l r : Arena W) (hm : 0 ≤ m) :
    (pick l r).value m = min (l.value m) (r.value m) := by
  obtain ⟨s,hs⟩ := l.optimal hm
  obtain ⟨t,ht⟩ := r.optimal hm
  have up (p : Coin) : (pick l r).value m ≤ avg p (l.value m) (r.value m) := by
    rw [← hs, ← ht, ← cost_avg]
    exact value_le m (in_region (.mix p s t))
  apply le_antisymm
  · exact le_min (by simpa [one,avg] using up one) (by simpa [zero,avg] using up zero)
  · obtain ⟨u,hu⟩ := (pick l r).optimal hm
    cases u with
    | mix p u v =>
      rw [← hu]
      change _ ≤ cost m (blend p (risk u) (risk v))
      rw [cost_avg]
      have h₁ := (min_le_left (l.value m) (r.value m)).trans (value_le m (in_region u))
      have h₂ := (min_le_right (l.value m) (r.value m)).trans (value_le m (in_region v))
      simpa using avg_mono p.2 h₁ h₂

private lemma saddle {X Y : Type} [TopologicalSpace X] [AddCommGroup X] [Module ℝ X]
    [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [TopologicalSpace Y] [AddCommGroup Y] [Module ℝ Y]
    [IsTopologicalAddGroup Y] [ContinuousSMul ℝ Y]
    {A : Set X} {B : Set Y} (an : A.Nonempty) (ac : Convex ℝ A) (ak : IsCompact A)
    (bn : B.Nonempty) (bc : Convex ℝ B) (bk : IsCompact B) (f : X → Y → ℝ)
    (fc : Continuous (fun z : X × Y => f z.1 z.2))
    (fx : ∀ x x' y (a b : ℝ), a + b = 1 →
      f (a • x + b • x') y = a * f x y + b * f x' y)
    (fy : ∀ x y y' (a b : ℝ), a + b = 1 →
      f x (a • y + b • y') = a * f x y + b * f x y') :
    ∃ x ∈ A, ∃ y ∈ B, IsSaddlePointOn A B f x y := by
  refine Sion.exists_isSaddlePointOn an ac ak (fun y _ => ?_) (fun y _ => ?_)
    bc bn bk (fun x _ => ?_) (fun x _ => ?_)
  · exact (fc.comp (continuous_id.prodMk (continuous_const (y := y)))).continuousOn.lowerSemicontinuousOn
  · exact ConvexOn.quasiconvexOn ⟨ac,fun x _ x' _ a b _ _ e => le_of_eq (fx x x' y a b e)⟩
  · exact (fc.comp ((continuous_const (y := x)).prodMk continuous_id)).continuousOn.upperSemicontinuousOn
  · exact ConcaveOn.quasiconcaveOn ⟨bc,fun y _ y' _ a b _ _ e => ge_of_eq (fy x y y' a b e)⟩

/-- Possible assignments of a response probability to *each* hidden state. -/
def box (I : W → Band) : Set (Vec W) := Icc (fun w => (I w).lo) (fun w => (I w).hi)

omit [Fintype W] in
lemma mem_box {I : W → Band} {p : Vec W} : p ∈ box I ↔ ∀ w, p w ∈ (I w).allows :=
  ⟨fun h w => ⟨h.1 w, h.2 w⟩,fun h => ⟨fun w => (h w).1,fun w => (h w).2⟩⟩

omit [Fintype W] in
lemma box_unit {I : W → Band} {p : Vec W} (h : p ∈ box I) : p ∈ Icc (0 : Vec W) 1 :=
  ⟨fun w => ((I w).bounds (mem_box.mp h w)).1, fun w => ((I w).bounds (mem_box.mp h w)).2⟩

def leftMass (m p : Vec W) : Vec W := fun w => m w * p w
def rightMass (m p : Vec W) : Vec W := fun w => m w * (1-p w)

omit [Fintype W] in
lemma split_nonneg {I : W → Band} {p : Vec W} (hm : 0 ≤ m) (h : p ∈ box I) :
    0 ≤ leftMass m p ∧ 0 ≤ rightMass m p :=
  ⟨fun w => mul_nonneg (hm w) ((box_unit h).1 w),
   fun w => mul_nonneg (hm w) (sub_nonneg.mpr ((box_unit h).2 w))⟩

def bill (m : Vec W) (z : Vec W × Vec W) (p : Vec W) :=
  cost (leftMass m p) z.1 + cost (rightMass m p) z.2

lemma bill_eq (m p x y : Vec W) : bill m (x,y) p = cost m (fun w => avg (p w) (x w) (y w)) := by
  simp only [bill, cost, leftMass, rightMass, avg, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intros; ring

private lemma split_saddle (I : W → Band) (l r : Arena W) (m : Vec W) :
    ∃ z ∈ l.region ×ˢ r.region, ∃ p ∈ box I,
      IsSaddlePointOn (l.region ×ˢ r.region) (box I) (bill m) z p := by
  apply saddle (l.region_nonempty.prod r.region_nonempty) (l.region_convex.prod r.region_convex)
    (l.region_compact.prod r.region_compact) (nonempty_Icc.mpr (fun w => (I w).ordered))
    (convex_Icc _ _) isCompact_Icc
  · unfold bill cost leftMass rightMass; fun_prop
  · intro x y p a b _
    simp only [bill, cost, leftMass, rightMass, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
      Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intros; ring
  · intro x p q a b h
    simp only [bill, cost, leftMass, rightMass, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro w _
    rw [show b = 1-a by linarith]; ring

variable {I : W → Band} {p : Vec W}

lemma split_le (l r : Arena W) (hm : 0 ≤ m) (hp : p ∈ box I) :
    l.value (leftMass m p) + r.value (rightMass m p) ≤ (hear I l r).value m := by
  obtain ⟨s,hs⟩ := (hear I l r).optimal hm
  cases s with
  | follow u v =>
    rw [← hs]
    refine (add_le_add (value_le _ (in_region u)) (value_le _ (in_region v))).trans ?_
    change bill m (risk u,risk v) p ≤ _
    rw [bill_eq]
    exact cost_mono hm fun w => (I w).le_worst (mem_box.mp hp w) _ _

/-- Exact Bellman equality, with a maximizing dual action. -/
theorem value_hear (I : W → Band) (l r : Arena W) (hm : 0 ≤ m) :
    ∃ p ∈ box I, (hear I l r).value m =
      l.value (leftMass m p) + r.value (rightMass m p) := by
  obtain ⟨⟨x,y⟩,⟨⟨⟨s,hs⟩,_⟩,⟨⟨t,ht⟩,_⟩⟩,p,hp,h⟩ := split_saddle I l r m
  obtain ⟨hl,hr⟩ := split_nonneg hm hp
  obtain ⟨u,hu⟩ := l.optimal hl
  obtain ⟨v,hv⟩ := r.optimal hr
  choose q hq hmax using fun w => (I w).attains (risk s w) (risk t w)
  refine ⟨p,hp,le_antisymm ?_ (split_le _ _ hm hp)⟩
  have hh := h (risk u,risk v) ⟨in_region u,in_region v⟩ q (mem_box.mpr hq)
  rw [bill_eq, bill, hu, hv] at hh
  refine (value_le m (in_region (Plan.follow (I := I) s t))).trans (le_trans ?_ hh)
  apply cost_mono hm
  intro w
  rw [risk, ← hmax]
  exact avg_mono ((I w).bounds (hq w)) (hs w) (ht w)

/-- Finite recursion independent of the syntax of plans. No limiting slack. -/
def budget : Arena W → Vec W → ℝ → Prop
  | .pay f, u, c => cost u (fun w => (f w : ℝ)) ≤ c
  | .pick a b, u, c => budget a u c ∨ budget b u c
  | .hear J a b, u, c => ∀ q ∈ box J, ∃ d : ℝ,
      budget a (leftMass u q) d ∧ budget b (rightMass u q) (c-d)

theorem budget_iff (g : Arena W) (hm : 0 ≤ m) (c : ℝ) : g.budget m c ↔ g.value m ≤ c := by
  induction g generalizing m c with
  | pay f => rw [budget,value_pay f hm]
  | pick a b ih jh => rw [budget,ih hm,jh hm,value_pick a b hm,min_le_iff]
  | hear I a b ih jh =>
    rw [budget]
    constructor
    · intro h
      obtain ⟨p,hp,he⟩ := value_hear I a b hm
      obtain ⟨d,h₁,h₂⟩ := h p hp
      obtain ⟨hl,hr⟩ := split_nonneg hm hp
      linarith [(ih hl d).mp h₁,(jh hr (c-d)).mp h₂]
    · intro h p hp
      obtain ⟨hl,hr⟩ := split_nonneg hm hp
      exact ⟨_,(ih hl _).mpr le_rfl, (jh hr _).mpr (le_sub_iff_add_le'.mpr ((split_le a b hm hp).trans h))⟩

/-- A common feasible plan exists iff *every* nonnegative price supports
its promised risk vector. A failed inequality is a lower-bound certificate. -/
theorem price_iff (g : Arena W) (b : Vec W) :
    g.Meets b ↔ ∀ m : Vec W, 0 ≤ m → g.value m ≤ cost m b := by
  rw [meets_iff]
  constructor
  · rintro ⟨s,h⟩ m hm
    exact (value_le m (in_region s)).trans (cost_mono hm h)
  · intro h
    let f := fun x u : Vec W => cost u (x-b)
    have saddle' : ∃ x ∈ g.region, ∃ u ∈ Icc (0 : Vec W) 1,
        IsSaddlePointOn g.region (Icc 0 1) f x u := by
      apply saddle g.region_nonempty g.region_convex g.region_compact
        (nonempty_Icc.mpr zero_le_one) (convex_Icc _ _) isCompact_Icc
      · unfold f cost; fun_prop
      · intro x y p a d e
        simp only [f,cost,Pi.sub_apply, Pi.add_apply,Pi.smul_apply,smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro w _
        rw [show d = 1-a by linarith]; ring
      · intro x p q a d _
        simp only [f,cost,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
          Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intros; ring
    obtain ⟨x,⟨⟨s,hs⟩,_⟩,u,hu,hsad⟩ := saddle'
    obtain ⟨t,ht⟩ := g.optimal hu.1
    have h₀ : f (risk t) u ≤ 0 := by
      have h' : cost u (risk t) ≤ cost u b := ht.trans_le (h u hu.1)
      simpa [f,cost,mul_sub,Finset.sum_sub_distrib] using sub_nonpos.mpr h'
    refine ⟨s, fun w => (hs w).trans ?_⟩
    classical
    let e : Vec W := fun v => if v = w then 1 else 0
    have he : e ∈ Icc (0:Vec W) 1 := by
      constructor <;> intro v <;> by_cases hv : v = w <;> simp [e,hv]
    have hw := (hsad _ (in_region t) _ he).trans h₀
    simpa [f,cost,e] using hw

/-- Exact decision procedure as a real-arithmetic sentence. -/
theorem finite_iff (g : Arena W) (b : Vec W) :
    g.Meets b ↔ ∀ m : Vec W, 0 ≤ m → g.budget m (cost m b) := by
  rw [price_iff]
  exact forall_congr' fun m => forall_congr' fun hm => (budget_iff g hm _).symm

end Debate.Arena
