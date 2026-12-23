import SmoothRates.Tie

/-! The lower half of the one-coordinate law, with optional smoothness. -/
noncomputable section
open Set Filter Topology Module ConvexReports
namespace SmoothRates
variable {Y A E : Type*} [Fintype Y] [Nonempty Y] [Finite A] {c : ℝ} {T : Loss Y A}
    {Δ : Law Y → A → ℝ}

section Normed
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Loss Y E} {ψ : E → A}

/-- Linear transfer with strict convexity forces a direction along which all
outcomes decrease, on the entire report space. -/
theorem must_escape (hs : Switches T) (hd : Beats T Δ)
    (hc : ∀ y, StrictConvexOn ℝ univ (L y)) (ht : Transfer mass Δ L ψ c) :
    ∃ d : E, ‖d‖ = 1 ∧ Recedes L d := by
  have hv : ConvexLoss L := fun y => (hc y).convexOn
  obtain ⟨p,hp,h⟩ := no_unique hs hd hv ht
  refine escape hv ht.finite hp ?_
  rintro ⟨x,hx⟩
  exact h x hx (fun v hv => (strict_risk hc p).eq_of_isMinOn
    (fun u _ => hx u) (fun u _ => hv u) (mem_univ x) (mem_univ v))

/-- This also forbids strict convexity with attainment at any single law. -/
theorem nowhere (hs : Switches T) (hd : Beats T Δ)
    (hc : ∀ y, StrictConvexOn ℝ univ (L y)) (ht : Transfer mass Δ L ψ c)
    (p : Law Y) (x : E) : ¬ Best L (mass p) x := by
  intro hx
  obtain ⟨d,hd,he⟩ := must_escape hs hd hc ht
  have hv : risk L (mass p) (x+d) ≤ risk L (mass p) x :=
    Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by simpa using he y x 1 zero_le_one)
      (p.property.1 y)
  have eq := (strict_risk hc p).eq_of_isMinOn (x := x) (y := x+d)
    (fun u _ => hx u) (fun u _ => hv.trans (hx u)) (mem_univ _) (mem_univ _)
  simp [show d = 0 from add_left_cancel (eq.symm.trans (add_zero x).symm)] at hd

/-- Exact dimension drop; same coefficient, even with discontinuous links. -/
theorem drop (hs : Switches T) (hd : Beats T Δ)
    (hc : ∀ y, StrictConvexOn ℝ univ (L y)) (ht : Transfer mass Δ L ψ c) :
    ∃ V : Submodule ℝ E, finrank ℝ V + 1 = finrank ℝ E ∧
      ∃ (K : Loss Y V) (φ : V → A), ConvexLoss K ∧ Transfer mass Δ K φ c := by
  obtain ⟨d,hd,he⟩ := must_escape hs hd hc ht
  obtain ⟨V,hv,h⟩ := transversal (show d ≠ 0 by intro e; simp [e] at hd)
  have H := vertex_floor ht.finite
  obtain ⟨φ,hφ⟩ := he.transfer H V h ht
  exact ⟨V,hv,_,φ,he.convex H V (fun y => (hc y).convexOn),hφ⟩

end Normed

section Hilbert
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Loss Y E} {ψ : E → A} {M : ℝ}

omit [FiniteDimensional ℝ E] in
theorem Window.complement {f : E → ℝ} (h : Window 0 M f) :
    ConvexOn ℝ univ (fun z => M * ‖z‖^2 - f z) := by
  apply of_tangents
  intro x
  obtain ⟨g,hg⟩ := h x
  refine ⟨tilt M x - g,fun z => ?_⟩
  rw [LinearMap.sub_apply]; linarith [(hg z).2,tilt_eq M x z]

omit [Fintype Y] [Nonempty Y] in
theorem Recedes.window {d : E} (h : Recedes L d) (H : ∀ y, ∃ a, ∀ x, a ≤ L y x)
    (V : Submodule ℝ E) (hM : 0 ≤ M) (hw : ∀ y, Window 0 M (L y)) (y : Y) :
    Window 0 M (Recedes.atEnd L d V y) := by
  apply sandwich hM (h.convex H V (fun i => (hw i).convex le_rfl) y)
  let f (t : ℝ) (u : V) := L y (u.val + t • d)
  have ht (t : ℝ) : Window 0 M (f t) := by
    intro x
    obtain ⟨g,hg⟩ := hw y (x.val + t • d)
    refine ⟨g.comp V.subtype,fun z => ?_⟩
    have hh := hg (z.val + t • d)
    rw [add_sub_add_right_eq_sub,← Submodule.coe_sub,Submodule.norm_coe] at hh
    exact hh
  have hl (u : V) : Tendsto (fun t => M * ‖u‖^2 - f t u) atTop
      (𝓝 (M * ‖u‖^2 - Recedes.atEnd L d V y u)) := tendsto_const_nhds.sub (h.limit H V y u)
  refine ⟨convex_univ,fun u _ v _ a b ha hb hab => ?_⟩
  exact le_of_tendsto_of_tendsto (hl _) (((hl u).const_mul a).add ((hl v).const_mul b))
    (Eventually.of_forall fun t => (ht t).complement.2 (mem_univ u) (mem_univ v) ha hb hab)

/-- The directional limit inherits the very same gradient Lipschitz constant. -/
theorem drop_smooth (hs : Switches T) (hd : Beats T Δ)
    (hc : ∀ y, StrictConvexOn ℝ univ (L y)) (ht : Transfer mass Δ L ψ c)
    (hM : 0 ≤ M) (hm : ∀ y, Smooth (2*M) (L y)) :
    ∃ V : Submodule ℝ E, finrank ℝ V + 1 = finrank ℝ E ∧
      ∃ (K : Loss Y V) (φ : V → A), ConvexLoss K ∧ Transfer mass Δ K φ c ∧
      ∀ y, Smooth (2*M) (K y) := by
  obtain ⟨d,hd,he⟩ := must_escape hs hd hc ht
  obtain ⟨V,hv,h⟩ := transversal (show d ≠ 0 by intro e; simp [e] at hd)
  have H := vertex_floor ht.finite
  obtain ⟨φ,hφ⟩ := he.transfer H V h ht
  have hw (y : Y) : Window 0 M (L y) := by
    refine fun x => ⟨(fderiv ℝ (L y) x).toLinearMap,fun z => ?_⟩
    rw [zero_mul]
    exact ⟨support_deriv (hc y).convexOn ((hm y).1 x) z,(hm y).sharp (hc y).convexOn hM _ _⟩
  exact ⟨V,hv,_,φ,he.convex H V (fun y => (hc y).convexOn),hφ,
    fun y => (he.window H V hM hw y).smooth le_rfl hM⟩

theorem no_strong {m : ℝ} (hs : Switches T) (hd : Beats T Δ) (hm : 0 < m)
    (hc : ∀ y, StrongConvexOn univ m (L y)) (ht : Transfer mass Δ L ψ c) : False := by
  obtain ⟨x,hx⟩ := strong_min hm (strong_risk hc stdSimplex.barycenter)
  exact nowhere hs hd (fun y => (hc y).strictConvexOn hm) ht _ x hx
end Hilbert
end SmoothRates
