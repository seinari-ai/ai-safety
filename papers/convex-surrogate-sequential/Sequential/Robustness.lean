import Sequential.Horizon

/-!
# Local and uniform calibration on compact signal balls

A positive decision gap that persists for nearby laws is equivalent to
uniform value calibration. Pointwise gaps have this property, for example,
under a uniform bound on how much pairwise risk comparisons can change.
-/

noncomputable section
open ConvexReports Set Module Filter Topology
open scoped Classical
namespace Sequential.Plan

variable {V Q Y A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Y]
    {S : Survey V Q Y} {ss : List (Slot Q)} {W : Scores V A} {p : Plan S.law A ss}

def around (p : Plan S.law A ss) (W : Scores V A) :=
  ∀ x : Ball V, ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, ∀ a, p.reaches y δ a → a ∈ target W x

/-- Local calibration can be checked without any condition on the decoder. -/
def sensitivity (C : ℝ) : {ss : List (Slot Q)} → Plan S.law A ss → Prop
  | _, .done _ => True
  | _, .ask t k => (∀ (x y : Ball V) (u v : t.domain),
      risk t.loss (S.law t.query x) u - risk t.loss (S.law t.query x) v ≤
      risk t.loss (S.law t.query y) u - risk t.loss (S.law t.query y) v + C * dist y x) ∧
      ∀ u, sensitivity C (k u)

theorem sensitivity.move {C : ℝ} (h : p.sensitivity C) {x y : Ball V}
    {δ : ℝ} {a : A} (hr : p.reaches y δ a) : p.reaches x (δ + C * dist y x) a := by
  induction p with
  | done => exact hr
  | ask t _ ih =>
    obtain ⟨u,hu,he⟩ := hr
    refine ⟨u,fun v => ?_,ih u (h.2 u) he⟩
    linarith [h.1 x y u v,hu v]

theorem calibrates.around {C : ℝ} (h : p.calibrates (target W)) (hc : 0 < C)
    (hs : p.sensitivity C) : p.around W := by
  intro x
  obtain ⟨δ,hd,he⟩ := h x
  refine ⟨δ/2,half_pos hd,Metric.eventually_nhds_iff.mpr
    ⟨δ/2/C,div_pos (half_pos hd) hc,fun y hy a ha => he a (p.reaches_mono ?_ (hs.move ha))⟩⟩
  linarith [(lt_div_iff₀' hc).mp hy]

variable [FiniteDimensional ℝ V] [Fintype A]

theorem uniform.around (h : p.uniform W) : p.around W := by
  intro x
  let B := {ij : A × A // W ij.1 x.val < W ij.2 x.val}
  let gap (b : B) := W b.val.2 x.val - W b.val.1 x.val
  obtain ⟨ε,hε,he⟩ := (finite_range gap).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := (0 : ℝ)) (by rintro _ ⟨b,rfl⟩; exact sub_pos.mpr b.property)
  obtain ⟨δ,hd,hu⟩ := h _ (half_pos hε)
  have hn : ∀ᶠ y : Ball V in 𝓝 x, ∀ b : B,
      W b.val.1 y.val + ε/2 < W b.val.2 y.val := by
    refine eventually_all.mpr fun b => ?_
    have hb : ε ≤ W b.val.2 x.val - W b.val.1 x.val := he _ (mem_range_self b)
    exact (isOpen_lt (((W b.val.1).continuous_of_finiteDimensional.comp continuous_subtype_val).add
      continuous_const) ((W b.val.2).continuous_of_finiteDimensional.comp continuous_subtype_val)).mem_nhds
      (show W b.val.1 x.val + ε/2 < W b.val.2 x.val by linarith)
  refine ⟨δ,hd,hn.mono fun y hy a ha b => le_of_not_gt fun hlt => ?_⟩
  exact (hy ⟨(a,b),hlt⟩).not_ge (hu _ _ ha b)

theorem around.uniform (h : p.around W) : p.uniform W := by
  have hc : IsCompact {x : V | ‖x‖ ≤ 1} := by
    simpa [Metric.closedBall] using isCompact_closedBall (0 : V) 1
  let _ : CompactSpace (Ball V) := isCompact_iff_compactSpace.mp hc
  intro ε he
  let good := fun (δ : ℝ) (x : Ball V) =>
    ∀ a, p.reaches x δ a → ∀ b, W b x.val ≤ W a x.val + ε
  have loc (x : Ball V) : ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ y in 𝓝 x, good δ y := by
    obtain ⟨δ,hd,hx⟩ := h x
    have ho : ∀ᶠ y : Ball V in 𝓝 x, ∀ i : A, ∀ j : A, W i x.val ≤ W j x.val →
        W i y.val < W j y.val + ε := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun hij => ?_
      exact (isOpen_lt ((W i).continuous_of_finiteDimensional.comp continuous_subtype_val)
        (((W j).continuous_of_finiteDimensional.comp continuous_subtype_val).add continuous_const)).mem_nhds
        (show W i x.val < W j x.val + ε from hij.trans_lt (lt_add_of_pos_right _ he))
    exact ⟨δ,hd,(hx.and ho).mono fun _ hh a ha b => (hh.2 b a (hh.1 a ha b)).le⟩
  choose d hd hl using loc
  obtain ⟨t,_,ht⟩ := isCompact_univ.elim_nhds_subcover (fun x => {y | good (d x) y})
    (fun x _ => hl x)
  obtain ⟨δ,hδ,hmin⟩ := (finite_range fun x : t => d x).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := (0 : ℝ)) (by rintro _ ⟨x,rfl⟩; exact hd _)
  refine ⟨δ,hδ,fun x a ha => ?_⟩
  obtain ⟨y,hy,hh⟩ := mem_iUnion₂.mp (ht (mem_univ x))
  have hs : δ ≤ d y := hmin _ (mem_range_self (⟨y,hy⟩ : t))
  exact hh a (p.reaches_mono hs ha)

theorem local_iff : p.around W ↔ p.uniform W := ⟨around.uniform,uniform.around⟩

end Sequential.Plan
