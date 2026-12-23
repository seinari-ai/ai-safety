import TargetReports.Kernel

/-! # Compact contact certificates

The price map of a positive law covers the entire dual. Adding a multiple
of the center makes a coefficient vector nonnegative without changing its
price. Thus every linear functional is bounded above on every risk sublevel.
We keep both supporting forms, rather than selecting a differentiable loss. -/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Plane

variable {Y : Type} [Fintype Y] {a m q : ℝ} {y : Vector Y} {p : Law Y}
  {L : Loss ℝ E} {ψ : E → ℝ}

theorem Test.cont (h : Test a L ψ) (x : ℝ) : Continuous (L x) :=
  continuousOn_univ.mp ((h.convex x).continuousOn isOpen_univ)

theorem Test.risk_cont (h : Test a L ψ) (y w : Vector Y) : Continuous (risk (L ∘ y) w) :=
  continuous_finsetSum _ (fun i _ => continuous_const.mul (h.cont (y i)))

theorem Test.compact (h : Test a L ψ) (hp : ∀ i, 0 < p.val i)
    (F : Flat id (L ∘ y) p.val) (hs : Function.Surjective F.plane.price) (r : ℝ) :
    IsCompact {u | risk (L ∘ y) p.val u ≤ r} := by
  choose b hb using h.floor
  have bound (f : Dual ℝ E) : ∃ B, ∀ u, risk (L ∘ y) p.val u ≤ r → f u ≤ B := by
    obtain ⟨x,hx⟩ := hs f
    obtain ⟨c,_,hc⟩ := Supported.domination (q := -x) p.property.1 (fun i hi => ((hp i).ne' hi).elim)
    let z := x + c • p.val
    have hz (i) : 0 ≤ z i := neg_le_iff_add_nonneg'.mp (hc i)
    have he : F.plane.price z = f := by simp [z,hx,F.balance]
    obtain ⟨d,hd,hu⟩ := Supported.domination (q := z) p.property.1 (fun i hi => ((hp i).ne' hi).elim)
    let w := d • p.val - z
    refine ⟨d*r - (∑ i, w i * b (y i)) - F.plane.value z,fun u hr => ?_⟩
    have h₁ : risk F.plane.eval z u ≤ risk (L ∘ y) z u := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (F.below i u) (hz i)
    have h₂ : (∑ i, w i * b (y i)) ≤ risk (L ∘ y) w u := Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hb (y i) u) (sub_nonneg.mpr (hu i))
    rw [Panel.risk_eval,he] at h₁
    unfold w at h₂
    rw [risk_sub,risk_smul] at h₂
    unfold w; linarith [mul_le_mul_of_nonneg_left hr hd.le]
  choose B hB using fun i : Fin 2 => bound (LinearMap.proj i)
  choose C hC using fun i : Fin 2 => bound (-LinearMap.proj i)
  obtain ⟨s,hs⟩ := (finite_range fun i => max (B i) (C i)).bddAbove
  refine (isCompact_closedBall (0 : E) (max s 0)).of_isClosed_subset
    (isClosed_le (h.risk_cont y _) continuous_const) (fun u hu => ?_)
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  have hh : max (B i) (C i) ≤ max s 0 := (hs (mem_range_self i)).trans (le_max_left _ _)
  rw [Real.norm_eq_abs,abs_le]
  exact ⟨neg_le.mp ((hC i u hu).trans ((le_max_right _ _).trans hh)),
    (hB i u hu).trans ((le_max_left _ _).trans hh)⟩

theorem Test.touch (h : Test a L ψ) (hp : ∀ i, 0 < p.val i)
    (F : Flat id (L ∘ y) p.val) (hs : Function.Surjective F.plane.price) :
    ∃ u, ∀ i, F.plane.eval i u = L (y i) u := by
  let f := risk (L ∘ y) p.val
  obtain ⟨u,hu,hm⟩ := (h.compact hp F hs (f 0)).exists_isMinOn ⟨0,show f 0 ≤ f 0 from le_rfl⟩
    (h.risk_cont y p.val).continuousOn
  have he : f u ≤ F.plane.value p.val := by
    by_contra! hlt
    obtain ⟨v,hv⟩ := F.contact _ (sub_pos.mpr hlt)
    rw [add_sub_cancel] at hv
    exact hv.not_ge (hm (hv.le.trans hu))
  have hle (i : Y) (_ : i ∈ Finset.univ) : p.val i * F.plane.eval i u ≤ p.val i * L (y i) u :=
    mul_le_mul_of_nonneg_left (F.below i u) (hp i).le
  have heq : risk F.plane.eval p.val u = f u := by
    rw [Panel.risk_eval,F.balance,LinearMap.zero_apply,add_zero]
    exact le_antisymm (F.lower p.property.1 F.balance u) he
  exact ⟨u,fun i => mul_left_cancel₀ (hp i).ne' ((Finset.sum_eq_sum_iff_of_le hle).mp heq i
    (Finset.mem_univ i))⟩

abbrev Form := E →L[ℝ] ℝ
abbrev Chart := E × Form × Form

def cost (a m q x : ℝ) (z : Chart) (w : E) :=
  (col a m q x).1 * z.2.1 w + (col a m q x).2 * z.2.2 w

def Touch (a m q : ℝ) (L : Loss ℝ E) (x : ℝ) (z : Chart) :=
  ∀ w, L x z.1 + cost a m q x z (w-z.1) ≤ L x w

def Global (a m q : ℝ) (L : Loss ℝ E) (z : Chart) := ∀ x, x ≠ q → Touch a m q L x z

theorem Test.contacts (h : Test a L ψ) (hy : ∀ i, y i ≠ q) (hp : ∀ i, 0 < p.val i)
    (hs : stat a m q y p.val = 0) {i j : Y} (hi : y i < y j) (hj : y j < q) :
    ∃ z, ∀ i, Touch a m q L (y i) z := by
  obtain ⟨F⟩ := flat_exists (L := L ∘ y) (fun i => h.convex _) p.property.1 ((h.correct y).finite p)
  have hr := onto h.lt hi hj m
  obtain ⟨T,hT⟩ := Plane.factor _ _ (kernel h hy hp hs F) hr
  have sur : Function.Surjective F.plane.price := by
    intro f
    obtain ⟨w,hw⟩ := hr (T.symm f)
    exact ⟨w,by rw [hT,hw,T.apply_symm_apply]⟩
  obtain ⟨u,hu⟩ := h.touch hp F sur
  let z : Chart := (u,LinearMap.toContinuousLinearMap (T (1,0)),LinearMap.toContinuousLinearMap (T (0,1)))
  refine ⟨z,fun k w => ?_⟩
  have he : F.plane.slope k = T (col a m q (y k)) := by
    rw [← stat_one a m q y k,← hT]
    ext; simp [Panel.price,LinearMap.sum_apply,Pi.single_apply,ite_smul]
  have hc (d : E) : cost a m q (y k) z d = F.plane.slope k d := by
    unfold cost; rw [he]; generalize col a m q (y k) = b
    have hh : b = b.1 • ((1,0) : Pair) + b.2 • ((0,1) : Pair) := by ext <;> simp
    conv_rhs => rw [hh,map_add,map_smul,map_smul]
    rfl
  change L (y k) u + cost a m q (y k) z (w-u) ≤ L (y k) w
  rw [← hu,hc,Panel.eval,map_sub]
  have hh : F.plane.offset k + F.plane.slope k w ≤ L (y k) w := F.below k w
  linarith

end ConvexReports.Targets.Plane
