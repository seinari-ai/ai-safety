import Secants

/-! # Euler transport for a continuous gradient graph

The vector field need not generate a unique flow. For each tolerance we obtain
a continuous approximate passage, with distance bounded independently of that
tolerance. All error estimates use continuous secants, including on the diagonal.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical RealInnerProductSpace
namespace EDim

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Chord data on a ball. The equation is imposed at every point of that ball. -/
structure Graph (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  o : E
  r : ℝ
  pos : 0 < r
  q : E → ℝ
  H : E → ℝ
  A : E → E → E
  D : E → E → E
  ca : Continuous (Function.uncurry A)
  cd : Continuous (Function.uncurry D)
  sq : ∀ x ∈ closedBall o (4*r), ∀ y ∈ closedBall o (4*r), q y - q x = ⟪A x y, y-x⟫
  sh : ∀ x y, H y - H x = ⟪D x y, y-x⟫
  eq : ∀ x ∈ closedBall o (4*r), H (A x x) = 0

namespace Graph
variable (g : Graph E)

def a (x : E) := g.A x x
def b (x v : E) := g.D (g.a x) v
def P (x v : E) := g.q x - ⟪x,v⟫
def pen (y : E) := ‖y-g.o‖ ^ 2
def F (t : ℝ) (x y v : E) := g.P x v + (⟪y,v⟫ - g.q y) - t * g.H v - g.pen y

lemma a_cont : Continuous g.a := g.ca.comp₂ continuous_id continuous_id
lemma b_cont : Continuous (Function.uncurry g.b) :=
  g.cd.comp₂ (g.a_cont.comp continuous_fst) continuous_snd

lemma work {x : E} (hx : x ∈ closedBall g.o (4*g.r)) (v : E) :
    g.H v = ⟪g.b x v,v-g.a x⟫ := by
  have h := g.sh (g.a x) v
  rw [show g.H (g.a x) = 0 from g.eq x hx,sub_zero] at h
  exact h

def step (h : ℝ) (x v : E) := x - h • g.b x v

def defect (h : ℝ) (x v : E) := ⟪g.b x v, g.a x - g.A x (g.step h x v)⟫

lemma defect_cont : Continuous fun z : ℝ × E × E => g.defect z.1 z.2.1 z.2.2 := by
  have cb : Continuous fun z : ℝ × E × E => g.b z.2.1 z.2.2 := g.b_cont.comp continuous_snd
  have cx : Continuous fun z : ℝ × E × E => g.step z.1 z.2.1 z.2.2 :=
    continuous_snd.fst.sub (continuous_fst.smul cb)
  exact cb.inner ((g.a_cont.comp continuous_snd.fst).sub (g.ca.comp₂ continuous_snd.fst cx))

lemma step_eq {x v : E} {h : ℝ} (hx : x ∈ closedBall g.o (4*g.r))
    (hy : g.step h x v ∈ closedBall g.o (4*g.r)) :
    g.P (g.step h x v) v - g.P x v - h*g.H v = h*g.defect h x v := by
  have e := g.sq x hx _ hy
  rw [show g.step h x v - x = -(h • g.b x v) from by unfold step; abel,
    inner_neg_right,real_inner_smul_right,real_inner_comm (g.b x v)] at e
  unfold P defect
  rw [g.work hx v, inner_sub_right,inner_sub_right,
    show ⟪g.step h x v,v⟫ = ⟪x,v⟫ - h * ⟪g.b x v,v⟫ from by
      rw [step,inner_sub_left,real_inner_smul_left]]
  linarith

def walk (h : ℝ) : ℕ → E → E → E
  | 0, x, _ => x
  | n+1, x, v => g.step h (walk h n x v) v

lemma walk_cont (h : ℝ) (n : ℕ) : Continuous (Function.uncurry (g.walk h n)) := by
  induction n with
  | zero => exact continuous_fst
  | succ n ih => exact ih.sub (continuous_const.smul (g.b_cont.comp₂ ih continuous_snd))

lemma walk_estimate {R B δ : ℝ} {n : ℕ} {h : ℝ}
    (bound : ∀ x ∈ closedBall g.o (4*g.r), ∀ v ∈ closedBall (0:E) R, ‖g.b x v‖ ≤ B)
    (err : ∀ x ∈ closedBall g.o (4*g.r), ∀ v ∈ closedBall (0:E) R, |g.defect h x v| ≤ δ)
    (hb : 0 < B) (small : n * |h| * B ≤ g.r)
    {x v : E} (hx : x ∈ closedBall g.o (3*g.r)) (hv : v ∈ closedBall (0:E) R) :
    dist (g.walk h n x v) x ≤ n * |h| * B ∧
    |g.P (g.walk h n x v) v - g.P x v - (n * h) * g.H v| ≤ n * |h| * δ := by
  induction n with
  | zero => simp [walk]
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,one_mul,add_mul] at small ⊢
    have hh : 0 ≤ |h| * B := by positivity
    obtain ⟨dd,ee⟩ := ih (by linarith)
    let y := g.walk h n x v
    have dy : y ∈ closedBall g.o (4*g.r) := by
      rw [mem_closedBall] at hx ⊢
      exact (dist_triangle y x g.o).trans ((add_le_add dd hx).trans (by linarith))
    have ds : dist (g.step h y v) y ≤ |h| * B := by
      rw [step,dist_self_sub_left,norm_smul,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (bound y dy v hv) (abs_nonneg _)
    have de : dist (g.step h y v) x ≤ n * |h| * B + |h| * B :=
      (dist_triangle _ y x).trans ((add_le_add ds dd).trans_eq (add_comm _ _))
    refine ⟨de,?_⟩
    have dh : g.step h y v ∈ closedBall g.o (4*g.r) := by
      rw [mem_closedBall] at hx ⊢
      exact (dist_triangle _ x g.o).trans ((add_le_add de hx).trans (by linarith))
    have es : |g.P (g.step h y v) v - g.P y v - h*g.H v| ≤ |h| * δ := by
      rw [g.step_eq dy dh,abs_mul]
      exact mul_le_mul_of_nonneg_left (err y dy v hv) (abs_nonneg _)
    rw [walk,add_mul,one_mul,add_mul _ _ δ]
    rw [show g.P (g.step h y v) v - g.P x v - (n*h+h)*g.H v =
      (g.P y v - g.P x v - (n*h)*g.H v) + (g.P (g.step h y v) v - g.P y v - h*g.H v) by ring]
    exact (abs_add_le _ _).trans (add_le_add ee es)

/-- Transport through a signed time interval. Both time directions are available
    with the same spatial margin and an arbitrarily small energy error. -/
theorem passage [FiniteDimensional ℝ E] {R B t ε : ℝ}
    (bound : ∀ x ∈ closedBall g.o (4*g.r), ∀ v ∈ closedBall (0:E) R, ‖g.b x v‖ ≤ B)
    (hb : 0 < B) (small : |t| * B ≤ g.r) (he : 0 < ε) :
    ∃ W : E → E → E, Continuous (Function.uncurry W) ∧
      ∀ x ∈ closedBall g.o (3*g.r), ∀ v ∈ closedBall (0:E) R,
        dist (W x v) x ≤ g.r ∧ ∀ y s, g.F (s+t) (W x v) y v ≤ g.F s x y v + ε := by
  let := FiniteDimensional.proper_real E
  let δ := ε / (|t|+1)
  have hδ : 0 < δ := by unfold δ; positivity
  have k := (isCompact_closedBall g.o (4*g.r)).prod (isCompact_closedBall (0:E) R)
  have ea : ∀ᶠ h in 𝓝 (0:ℝ), ∀ z ∈ closedBall g.o (4*g.r) ×ˢ closedBall (0:E) R,
      |g.defect h z.1 z.2| < δ := by
    apply uniform_near k
    intro z _
    exact g.defect_cont.abs.continuousAt.eventually_lt continuousAt_const
      (by simpa [defect,step,a] using hδ)
  obtain ⟨n,hn,en⟩ := ((eventually_gt_atTop (0:ℕ)).and
    ((tendsto_const_div_atTop_nhds_zero_nat t).eventually ea)).exists
  let h := t/(n:ℝ)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have nh : n*h = t := mul_div_cancel₀ t hn'.ne'
  have na : n*|h| = |t| := by rw [← nh, abs_mul, abs_of_pos hn']
  refine ⟨g.walk h n,g.walk_cont _ _,fun x hx v hv => ?_⟩
  have err : ∀ x ∈ closedBall g.o (4*g.r), ∀ v ∈ closedBall (0:E) R, |g.defect h x v| ≤ δ :=
    fun x hx v hv => (en (x,v) ⟨hx,hv⟩).le
  obtain ⟨dd,ee⟩ := g.walk_estimate (n := n) bound err hb (by rw [na]; exact small) hx hv
  rw [na] at dd
  rw [na,nh] at ee
  refine ⟨dd.trans small,fun y s => ?_⟩
  have hle : |t| * δ ≤ ε := by
    have u : (|t|+1)*δ = ε := mul_div_cancel₀ ε (by positivity)
    linarith
  have hu := (le_abs_self _).trans (ee.trans hle)
  unfold F
  linarith

end Graph
end EDim
