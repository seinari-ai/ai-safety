import Propagation

/-! # Descent and linking for the straight characteristic lemma

The descent direction is the negative gradient of `F + pen`. We keep the
penalty at the *new* point. This avoids differentiating the penalty and makes
the gain a continuous expression in the step size, including at zero.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical RealInnerProductSpace
namespace EDim.Graph

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (g : Graph E)

abbrev Triple (E : Type) := E × E × E

def dir (t : ℝ) (z : Triple E) : Triple E :=
  (z.2.2 - g.a z.1, g.a z.2.1 - z.2.2, z.1 - z.2.1 + t • g.D z.2.2 z.2.2)

def move (t h : ℝ) (z : Triple E) : Triple E := z + h • g.dir t z

def gain (t h : ℝ) (z : Triple E) : ℝ :=
  let w := g.move t h z
  let d := g.dir t z
  ⟪z.2.2 - g.A z.1 w.1,d.1⟫ + ⟪g.A z.2.1 w.2.1 - z.2.2,d.2.1⟫ +
    ⟪w.1 - w.2.1 + t • g.D z.2.2 w.2.2,d.2.2⟫ + g.pen w.2.1

lemma dir_cont (t : ℝ) : Continuous (g.dir t) :=
  (continuous_snd.snd.sub (g.a_cont.comp continuous_fst)).prodMk
    (((g.a_cont.comp continuous_snd.fst).sub continuous_snd.snd).prodMk
      ((continuous_fst.sub continuous_snd.fst).add
        (continuous_const.smul (g.cd.comp₂ continuous_snd.snd continuous_snd.snd))))

lemma move_cont (t : ℝ) : Continuous fun p : ℝ × Triple E => g.move t p.1 p.2 :=
  continuous_snd.add (continuous_fst.smul ((g.dir_cont t).comp continuous_snd))

lemma gain_cont (t : ℝ) : Continuous fun p : ℝ × Triple E => g.gain t p.1 p.2 := by
  have m := g.move_cont t
  have d := (g.dir_cont t).comp (continuous_snd (X := ℝ))
  exact ((((continuous_snd.snd.snd.sub (g.ca.comp₂ continuous_snd.fst m.fst)).inner d.fst).add
    (((g.ca.comp₂ continuous_snd.snd.fst m.snd.fst).sub continuous_snd.snd.snd).inner d.snd.fst)).add
    (((m.fst.sub m.snd.fst).add (continuous_const.smul
      (g.cd.comp₂ continuous_snd.snd.snd m.snd.snd))).inner d.snd.snd)).add
    ((m.snd.fst.sub continuous_const).norm.pow 2)

@[simp] lemma move_zero (t : ℝ) (z : Triple E) : g.move t 0 z = z := by simp [move]

lemma gain_zero (t : ℝ) (z : Triple E) : g.gain t 0 z =
    ‖(g.dir t z).1‖ ^ 2 + ‖(g.dir t z).2.1‖ ^ 2 + ‖(g.dir t z).2.2‖ ^ 2 + g.pen z.2.1 := by
  simp only [gain,move_zero,dir,a,real_inner_self_eq_norm_sq]

lemma gain_pos {t : ℝ} (fail : g.a (g.o - t • g.D (g.a g.o) (g.a g.o)) ≠ g.a g.o)
    (z : Triple E) : 0 < g.gain t 0 z := by
  rw [gain_zero,pen]
  by_contra! h
  have he := h.antisymm (by positivity)
  rw [add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _),
      add_eq_zero_iff_of_nonneg (by positivity) (sq_nonneg _),
      add_eq_zero_iff_of_nonneg (sq_nonneg _) (sq_nonneg _)] at he
  simp only [sq_eq_zero_iff,norm_eq_zero] at he
  rcases z with ⟨x,y,v⟩
  obtain ⟨⟨⟨hx,hy⟩,hv⟩,ho⟩ := he
  change v - g.a x = 0 at hx
  change g.a y - v = 0 at hy
  change x - y + t • g.D v v = 0 at hv
  change y - g.o = 0 at ho
  rw [sub_eq_zero] at hx hy ho
  subst y
  rw [← hy] at hx hv
  apply fail
  have heq : x = g.o - t • g.D (g.a g.o) (g.a g.o) := by
    apply sub_eq_zero.mp
    rw [← hv]; abel
  rw [← heq,← hx]

private lemma secant_algebra {x y v X Y V u w p A B D : E} {h t : ℝ}
    (hx : X = x + h • u) (hy : Y = y + h • w) (hv : V = v + h • p) :
    ⟪A,X-x⟫ - ⟪B,Y-y⟫ + ⟪Y,V⟫ - ⟪X,V⟫ - (⟪y,v⟫ - ⟪x,v⟫) - t * ⟪D,V-v⟫ =
    -h * (⟪v-A,u⟫ + ⟪B-v,w⟫ + ⟪X-Y+t • D,p⟫) := by
  subst X Y V
  simp only [add_sub_cancel_left,inner_add_right,inner_add_left,inner_sub_left,
    real_inner_smul_right,real_inner_smul_left]
  rw [real_inner_comm v u,real_inner_comm v w]
  ring

lemma descent {z : Triple E} {t h : ℝ} (hh : h ≤ 1)
    (hx : z.1 ∈ closedBall g.o (4*g.r)) (hy : z.2.1 ∈ closedBall g.o (4*g.r))
    (hx' : (g.move t h z).1 ∈ closedBall g.o (4*g.r))
    (hy' : (g.move t h z).2.1 ∈ closedBall g.o (4*g.r)) :
    let w := g.move t h z
    g.F t w.1 w.2.1 w.2.2 ≤ g.F t z.1 z.2.1 z.2.2 + g.pen z.2.1 - h * g.gain t h z := by
  let w := g.move t h z
  let d := g.dir t z
  have e := secant_algebra (h := h) (t := t) (A := g.A z.1 w.1) (B := g.A z.2.1 w.2.1)
    (D := g.D z.2.2 w.2.2) (show w.1 = z.1 + h • d.1 from rfl)
    (show w.2.1 = z.2.1 + h • d.2.1 from rfl) (show w.2.2 = z.2.2 + h • d.2.2 from rfl)
  rw [← g.sq _ hx _ hx',← g.sq _ hy _ hy',← g.sh _ _] at e
  have hp : 0 ≤ (1-h) * g.pen w.2.1 := mul_nonneg (sub_nonneg.mpr hh) (sq_nonneg _)
  dsimp only [F,P,gain]
  linarith only [e,hp]

def box (R : ℝ) : Set (Triple E) :=
  closedBall g.o (2*g.r) ×ˢ closedBall g.o g.r ×ˢ closedBall (0:E) R

lemma uniform_drop [FiniteDimensional ℝ E] {t R : ℝ} (hr : 0 < R)
    (fail : g.a (g.o - t • g.D (g.a g.o) (g.a g.o)) ≠ g.a g.o) :
    ∃ ε > 0, ∃ M : Triple E → Triple E, Continuous M ∧ ∀ z ∈ g.box R,
      dist (M z).1 z.1 ≤ g.r ∧ dist (M z).2.1 z.2.1 ≤ g.r ∧ dist (M z).2.2 z.2.2 ≤ 1 ∧
      g.F t (M z).1 (M z).2.1 (M z).2.2 ≤ g.F t z.1 z.2.1 z.2.2 + g.pen z.2.1 - 3*ε := by
  let := FiniteDimensional.proper_real E
  have gr := g.pos
  have k : IsCompact (g.box R) := (isCompact_closedBall _ _).prod
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
  have non : (g.box R).Nonempty := ⟨(g.o,g.o,0),mem_closedBall_self (by positivity),
    mem_closedBall_self gr.le,mem_closedBall_self hr.le⟩
  have cg : Continuous (g.gain t 0) := (g.gain_cont t).comp₂ continuous_const continuous_id
  obtain ⟨z₀,_,hmin⟩ := k.exists_isMinOn non cg.continuousOn
  let η := g.gain t 0 z₀ / 2
  have hη := g.gain_pos fail z₀
  have ev : ∀ᶠ h in 𝓝 (0:ℝ), ∀ z ∈ g.box R, dist (g.move t h z).1 z.1 < g.r ∧
      dist (g.move t h z).2.1 z.2.1 < g.r ∧ dist (g.move t h z).2.2 z.2.2 < 1 ∧
      η < g.gain t h z := by
    apply uniform_near k
    intro z hz
    have m := g.move_cont t
    have h1 := (m.fst.dist continuous_snd.fst).continuousAt (x := ((0:ℝ),z))
    have h2 := (m.snd.fst.dist continuous_snd.snd.fst).continuousAt (x := ((0:ℝ),z))
    have h3 := (m.snd.snd.dist continuous_snd.snd.snd).continuousAt (x := ((0:ℝ),z))
    have h4 := (g.gain_cont t).continuousAt (x := ((0:ℝ),z))
    exact (h1.eventually_lt continuousAt_const (by simpa using gr)).and
      ((h2.eventually_lt continuousAt_const (by simpa using gr)).and
        ((h3.eventually_lt continuousAt_const (by simp)).and
          (continuousAt_const.eventually_lt h4 (by dsimp [η]; exact (half_lt_self hη).trans_le (hmin hz)))))
  obtain ⟨h,hp,hh,hm⟩ := (eventually_mem_nhdsWithin.and
    (((eventually_lt_nhds (show (0:ℝ) < 1 from zero_lt_one)).and ev).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  change 0 < h at hp
  have he : 0 < η := half_pos hη
  refine ⟨h*η/3,by positivity,g.move t h,(g.move_cont t).comp₂ continuous_const continuous_id,
    fun z hz => ?_⟩
  obtain ⟨hx,hy,hv,hg⟩ := hm z hz
  refine ⟨hx.le,hy.le,hv.le,?_⟩
  have hx₀ := mem_closedBall.mp hz.1
  have hy₀ := mem_closedBall.mp hz.2.1
  have hx' : (g.move t h z).1 ∈ closedBall g.o (4*g.r) := mem_closedBall.mpr
    ((dist_triangle _ z.1 _).trans (by linarith))
  have hy' : (g.move t h z).2.1 ∈ closedBall g.o (4*g.r) := mem_closedBall.mpr
    ((dist_triangle _ z.2.1 _).trans (by linarith))
  have hstep := g.descent hh.le (mem_closedBall.mpr (by linarith : dist z.1 g.o ≤ 4*g.r))
    (mem_closedBall.mpr (by linarith)) hx' hy'
  linarith only [hstep,mul_lt_mul_of_pos_left hg hp]

variable [FiniteDimensional ℝ E]

/-- The forward passage, descent and reverse passage would push an entire
    linking family into the negative sublevel set. -/
lemma negative_family {t R B : ℝ} (hr : 0 < R)
    (bound : ∀ x ∈ closedBall g.o (4*g.r), ∀ v ∈ closedBall (0:E) (R+1), ‖g.b x v‖ ≤ B)
    (hb : 0 < B) (small : |t| * B ≤ g.r)
    (fail : g.a (g.o - t • g.D (g.a g.o) (g.a g.o)) ≠ g.a g.o) :
    ∃ L : E × E → Triple E, Continuous L ∧ ∀ z ∈ closedBall g.o g.r ×ˢ closedBall (0:E) R,
      (L z).1 ∈ closedBall g.o (4*g.r) ∧ dist (L z).2.1 z.1 ≤ g.r ∧ dist (L z).2.2 z.2 ≤ 1 ∧
      g.F 0 (L z).1 (L z).2.1 (L z).2.2 < 0 := by
  obtain ⟨ε,he,M,cm,em⟩ := g.uniform_drop hr fail
  obtain ⟨W,cw,ew⟩ := g.passage bound hb small he
  obtain ⟨U,cu,eu⟩ := g.passage (t := -t) bound hb (by rwa [abs_neg]) he
  let Z (z : E × E) := (W z.1 z.2,z)
  let Y := M ∘ Z
  let L (z : E × E) := (U (Y z).1 (Y z).2.2,(Y z).2)
  have cy : Continuous Y := cm.comp (cw.prodMk continuous_id)
  refine ⟨L,(cu.comp₂ cy.fst cy.snd.snd).prodMk cy.snd,fun z hz => ?_⟩
  have gr := g.pos
  obtain ⟨dw,fw⟩ := ew z.1 (closedBall_subset_closedBall (by linarith) hz.1) z.2
    (closedBall_subset_closedBall (by linarith) hz.2)
  have h₂ : (Z z).1 ∈ closedBall g.o (2*g.r) := by
    apply mem_closedBall.mpr
    exact (dist_triangle _ z.1 _).trans ((add_le_add dw (mem_closedBall.mp hz.1)).trans (by linarith))
  obtain ⟨dm,dy,dv,fm⟩ := em (Z z) ⟨h₂,hz⟩
  have h₃ : (Y z).1 ∈ closedBall g.o (3*g.r) := by
    apply mem_closedBall.mpr
    exact (dist_triangle _ (Z z).1 _).trans ((add_le_add dm (mem_closedBall.mp h₂)).trans (by linarith))
  have hv : (Y z).2.2 ∈ closedBall (0:E) (R+1) := by
    apply mem_closedBall.mpr
    exact (dist_triangle _ z.2 _).trans ((add_le_add dv (mem_closedBall.mp hz.2)).trans (by linarith))
  obtain ⟨du,fu⟩ := eu _ h₃ _ hv
  have h₄ : (L z).1 ∈ closedBall g.o (4*g.r) := by
    apply mem_closedBall.mpr
    exact (dist_triangle _ (Y z).1 _).trans ((add_le_add du (mem_closedBall.mp h₃)).trans (by linarith))
  refine ⟨h₄,dy,dv,?_⟩
  specialize fw z.1 0
  specialize fu (Y z).2.1 t
  have fe : g.F 0 z.1 z.1 z.2 = -g.pen z.1 := by unfold F P; ring
  rw [zero_add,fe] at fw
  rw [add_neg_cancel] at fu
  change g.F t (Y z).1 (Y z).2.1 (Y z).2.2 ≤ g.F t (W z.1 z.2) z.1 z.2 + g.pen z.1 - 3*ε at fm
  exact fu.trans_lt (by linarith only [fw,fm,he])

/-- A negative family cannot exist. -/
lemma link {R : ℝ} (hr : 0 < R)
    (ha : ∀ x ∈ closedBall g.o (4*g.r), ‖g.A g.o x‖ + 1 ≤ R)
    {L : E × E → Triple E} (cl : Continuous L)
    (hl : ∀ z ∈ closedBall g.o g.r ×ˢ closedBall (0:E) R,
      (L z).1 ∈ closedBall g.o (4*g.r) ∧ dist (L z).2.1 z.1 ≤ g.r ∧ dist (L z).2.2 z.2 ≤ 1 ∧
      g.F 0 (L z).1 (L z).2.1 (L z).2.2 < 0) : False := by
  let T (z : E × E) := ((g.o - (L z).2.1) + z.1,(g.A g.o (L z).1 - (L z).2.2) + z.2)
  have ct : Continuous T := ((continuous_const.sub cl.snd.fst).add continuous_fst).prodMk
    (((g.ca.comp₂ continuous_const cl.fst).sub cl.snd.snd).add continuous_snd)
  let S := closedBall g.o g.r ×ˢ closedBall (0:E) R
  have mt : MapsTo T S S := by
    intro z hz
    obtain ⟨hx,hy,hv,_⟩ := hl z hz
    constructor
    · change (g.o - (L z).2.1) + z.1 ∈ _
      rw [mem_closedBall,dist_eq_norm,show g.o - (L z).2.1 + z.1 - g.o = z.1 - (L z).2.1 by abel,
        norm_sub_rev,← dist_eq_norm]
      exact hy
    · change (g.A g.o (L z).1 - (L z).2.2) + z.2 ∈ _
      rw [mem_closedBall,dist_zero_right,show g.A g.o (L z).1 - (L z).2.2 + z.2 =
        g.A g.o (L z).1 + (z.2 - (L z).2.2) by abel]
      have he : ‖z.2 - (L z).2.2‖ ≤ 1 := by rw [norm_sub_rev,← dist_eq_norm]; exact hv
      exact (norm_add_le _ _).trans ((add_le_add le_rfl he).trans (ha _ hx))
  obtain ⟨z,hz,ht⟩ := fixed_product g.pos hr ct.continuousOn mt
  obtain ⟨hx,_,_,hf⟩ := hl z hz
  have hy : g.o - (L z).2.1 + z.1 = z.1 := congrArg Prod.fst ht
  have hv : g.A g.o (L z).1 - (L z).2.2 + z.2 = z.2 := congrArg Prod.snd ht
  rw [add_eq_right,sub_eq_zero] at hy hv
  have he := g.sq g.o (mem_closedBall_self (by linarith [g.pos])) _ hx
  rw [← hy,← hv,F,pen,sub_self,norm_zero,zero_pow (by decide : (2:ℕ) ≠ 0),P] at hf
  rw [inner_sub_right,real_inner_comm (L z).1,real_inner_comm g.o] at he
  linarith

/-- Propagation along a straight line for short times, including both signs. -/
theorem local_line : ∀ᶠ t : ℝ in 𝓝 0,
    g.a (g.o - t • g.D (g.a g.o) (g.a g.o)) = g.a g.o := by
  let := FiniteDimensional.proper_real E
  have k := isCompact_closedBall g.o (4*g.r)
  have ca : Continuous fun x => g.A g.o x := g.ca.comp₂ continuous_const continuous_id
  obtain ⟨C,hc⟩ := k.exists_bound_of_continuousOn ca.continuousOn
  let R := |C|+1
  obtain ⟨D,hd⟩ := (k.prod (isCompact_closedBall (0:E) (R+1))).exists_bound_of_continuousOn
    g.b_cont.continuousOn
  let B := |D|+1
  have hr : 0 < R := by unfold R; positivity
  have hb : 0 < B := by unfold B; positivity
  have ha : ∀ x ∈ closedBall g.o (4*g.r), ‖g.A g.o x‖ + 1 ≤ R :=
    fun x hx => add_le_add ((hc x hx).trans (le_abs_self _)) le_rfl
  have bound : ∀ x ∈ closedBall g.o (4*g.r), ∀ v ∈ closedBall (0:E) (R+1), ‖g.b x v‖ ≤ B :=
    fun x hx v hv => (hd (x,v) ⟨hx,hv⟩).trans ((le_abs_self _).trans (lt_add_one _).le)
  have c : Continuous (fun t : ℝ => |t| * B) := continuous_id.abs.mul continuous_const
  filter_upwards [c.continuousAt.eventually_lt (x₀ := (0:ℝ)) continuousAt_const
    (show |(0:ℝ)| * B < g.r by simpa using g.pos)] with t ht
  by_contra fail
  obtain ⟨L,cl,hl⟩ := g.negative_family hr bound hb ht.le fail
  exact g.link hr ha cl hl

end EDim.Graph

namespace EDim
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]

/-- A C¹ solution of an autonomous Hamilton–Jacobi equation transports its
    gradient along straight characteristics. The Hamiltonian need not be convex. -/
theorem characteristic {U : Set E} {q H : E → ℝ} {a d : E → E} (ho : IsOpen U)
    (ca : ContinuousOn a U) (cq : ∀ x ∈ U, HasGradientAt q (a x) x)
    (cd : Continuous d) (ch : ∀ v, HasGradientAt H (d v) v)
    (eq : ∀ x ∈ U, H (a x) = 0) {o : E} (hu : o ∈ U) :
    ∀ᶠ t : ℝ in 𝓝 0, a (o - t • d (a o)) = a o := by
  obtain ⟨δ,hδ,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hu)
  let r := δ/4
  have hr : 0 < r := by unfold r; positivity
  have hr' : 0 < 4*r := by positivity
  have sub : closedBall o (4*r) ⊆ U := (closedBall_subset_closedBall (by unfold r; linarith)).trans hsub
  obtain ⟨A,cA,hA,sA⟩ := chord_local hr' (ca.mono sub) (fun z hz => cq z (sub hz))
  let g : Graph E := {
    o, r, pos := hr, q, H, A, D := chord d, ca := cA, cd := chord_cont cd, sq := sA
    sh := fun x y => chord_eval convex_univ cd (fun v _ => ch v) (mem_univ x) (mem_univ y)
    eq := fun x hx => by rw [hA x hx]; exact eq x (sub hx) }
  have hgo : g.a o = a o := hA o (mem_closedBall_self hr'.le)
  have c : Continuous fun t : ℝ => o - t • d (a o) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have lim : Tendsto (fun t : ℝ => o - t • d (a o)) (𝓝 0) (𝓝 o) := by
    simpa using c.tendsto 0
  have hball := lim.eventually (closedBall_mem_nhds (x := o) hr' :
    ∀ᶠ p in 𝓝 o, p ∈ closedBall o (4*r))
  have ev := g.local_line
  change ∀ᶠ t : ℝ in 𝓝 0, g.a (o - t • chord d (g.a o) (g.a o)) = g.a o at ev
  simp only [hgo,chord_self] at ev
  filter_upwards [ev,hball] with t ht hb
  exact (hA _ hb).symm.trans ht

end EDim
