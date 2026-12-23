import SmoothRates.Strong

/-!
# Escaping a full-support conditional risk

If a full-support risk has no minimizer, one unit direction decreases every
outcome loss weakly at every report. Finiteness on the vertices is essential.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates
variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- If there is no minimizing report, a ray from zero stays below the
initial level. Compactness is used on the sphere of directions. -/
theorem ray [FiniteDimensional ℝ E] {f : E → ℝ} (hc : ConvexOn ℝ univ f)
    (hn : ¬ ∃ x, ∀ z, f x ≤ f z) : ∃ d : E, ‖d‖ = 1 ∧ ∀ t : ℝ, 0 < t → f (t • d) ≤ f 0 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hf := continuousOn_univ.mp (hc.continuousOn isOpen_univ)
  let U (r : Set.Ioi (0:ℝ)) := {d : E | f 0 < f (r.val • d)}
  have ho (r) : IsOpen (U r) := isOpen_lt continuous_const (hf.comp (continuous_const.smul continuous_id))
  have hd : Directed (· ⊆ ·) U := by
    apply directed_of_isDirected_le
    intro r s hrs d h
    change f 0 < f (r.val • d) at h
    change f 0 < f (s.val • d)
    by_contra! hl
    have ha := div_nonneg (show 0 < r.val from r.property).le (show 0 < s.val from s.property).le
    have hb := sub_nonneg.mpr ((div_le_one (show 0 < s.val from s.property)).mpr hrs)
    have he := hc.2 (mem_univ (s.val • d)) (mem_univ 0) ha hb (by ring)
    rw [smul_smul,div_mul_cancel₀ _ (show 0 < s.val from s.property).ne',smul_zero,add_zero,smul_eq_mul,smul_eq_mul] at he
    linarith [mul_le_mul_of_nonneg_left hl ha]
  by_contra! nh
  have hh : Metric.sphere (0 : E) 1 ⊆ ⋃ r, U r := by
    intro d h
    obtain ⟨r,hr,hr'⟩ := nh d (by simpa using h)
    exact mem_iUnion.mpr ⟨⟨r,hr⟩,hr'⟩
  obtain ⟨r,h⟩ := (isCompact_sphere (0:E) 1).elim_directed_cover U ho hh hd
  obtain ⟨v,hv,hb⟩ := (isCompact_closedBall (0:E) r.val).exists_isMinOn
    ⟨0,Metric.mem_closedBall_self r.property.le⟩ hf.continuousOn
  have hi : dist v 0 < r.val := by
    apply lt_of_le_of_ne (Metric.mem_closedBall.mp hv)
    intro he
    rw [dist_zero_right] at he
    have he' : r.val⁻¹ • v ∈ Metric.sphere (0:E) 1 := by
      rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr r.property),
        he,inv_mul_cancel₀ r.property.ne']
    have hl : f 0 < f (r.val • r.val⁻¹ • v) := h he'
    rw [smul_inv_smul₀ r.property.ne'] at hl
    exact hl.not_ge (hb (Metric.mem_closedBall_self r.property.le))
  exact hn ⟨v,(fun z => IsMinOn.of_isLocalMin_of_convex_univ
    (hb.isLocalMin (Metric.closedBall_mem_nhds_of_mem hi)) hc z)⟩

variable [Fintype Y] {L : Loss Y E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem vertex_floor (hf : ∀ p : Law Y, FiniteRisk L (mass p)) : ∀ y, ∃ a, ∀ x, a ≤ L y x := by
  classical
  intro y
  obtain ⟨a,ha⟩ := hf ⟨_,single_mem_stdSimplex ℝ y⟩
  refine ⟨a,fun x => ?_⟩
  simpa [mass,risk,Pi.single_apply] using ha (mem_range_self x)

def Recedes (L : Loss Y E) (d : E) := ∀ y x, ∀ t : ℝ, 0 ≤ t → L y (x+t • d) ≤ L y x

/-- A risk controls each supported recession slope through its outcome
floors. Supporting functionals avoid any uniform continuity at infinity. -/
theorem escape_support [FiniteDimensional ℝ E] (hc : ConvexLoss L) (hf : ∀ p : Law Y, FiniteRisk L (mass p))
    {p : Law Y} (hn : ¬ ∃ x, Best L (mass p) x) :
    ∃ d : E, ‖d‖ = 1 ∧ ∀ y, 0 < mass p y → ∀ x t, (0:ℝ) ≤ t → L y (x+t • d) ≤ L y x := by
  obtain ⟨d,hd,he⟩ := ray (convex_risk hc p) hn
  choose a ha using vertex_floor hf
  let B := ∑ y, mass p y * a y
  have bound (y : Y) (s : ℝ) (hs : 0 < s) :
      mass p y * (L y (s • d) - a y) ≤ risk L (mass p) 0 - B := by
    have h := Finset.single_le_sum (s := Finset.univ) (f := fun i => mass p i * (L i (s • d) - a i))
      (fun i _ => mul_nonneg (p.property.1 i) (sub_nonneg.mpr (ha i _))) (Finset.mem_univ y)
    simp_rw [mul_sub,Finset.sum_sub_distrib] at h
    exact (show mass p y * (L y (s • d) - a y) ≤ risk L (mass p) (s • d) - B by
      rw [mul_sub]; exact h).trans (sub_le_sub (he s hs) le_rfl)
  refine ⟨d,hd,fun y hy x t ht => ?_⟩
  obtain ⟨g,b,hg,hb⟩ := outcome_support (hc y) (x+t • d)
  have hgd : g d ≤ 0 := by
    by_contra! hh
    let c := (risk L (mass p) 0 - B) / mass p y + a y - b
    obtain ⟨s,hs⟩ := exists_gt (max (c / g d) 0)
    obtain ⟨hs',hs⟩ := max_lt_iff.mp hs
    have h := (le_div_iff₀' hy).mpr (bound y s hs)
    have hi := hg (s • d)
    rw [map_smul,smul_eq_mul] at hi
    have hj := (div_lt_iff₀ hh).mp hs'
    unfold c at hj; linarith
  rw [map_add,map_smul,smul_eq_mul] at hb
  linarith [hg x,mul_nonpos_of_nonneg_of_nonpos ht hgd]

theorem escape [FiniteDimensional ℝ E] (hc : ConvexLoss L) (hf : ∀ p : Law Y, FiniteRisk L (mass p))
    {p : Law Y} (hp : ∀ y, 0 < mass p y) (hn : ¬ ∃ x, Best L (mass p) x) :
    ∃ d : E, ‖d‖ = 1 ∧ Recedes L d := by
  obtain ⟨d,hd,h⟩ := escape_support hc hf hn
  exact ⟨d,hd,fun y => h y (hp y)⟩

end SmoothRates
