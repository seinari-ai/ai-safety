import SmoothRates.Power

/-!
# A nonattained face costs a coordinate

The two conflicting vertices can witness the obstruction even if some
other outcome does not recede. No regularity of the link is used.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates

variable {Y A E : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Loss Y E} {ψ : E → A} {Γ : Law Y → Set A}
section Vertices
variable [DecidableEq Y]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem atom_risk (L : Loss Y E) (y : Y) (x : E) :
    risk L (mass (stdSimplex.vertex y)) x = L y x := by
  classical
  simp [mass,risk,Pi.single_apply]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem anchor (hc : Calibrated mass Γ L ψ) (y : Y) :
    ∃ x, ∀ v, L y v ≤ L y x → ψ v ∈ Γ (stdSimplex.vertex y) := by
  obtain ⟨_,x,ε,he,h⟩ := hc (stdSimplex.vertex y)
  refine ⟨x,fun v hv => by_contra fun hn => ?_⟩
  have hk := h v hn
  rw [atom_risk,atom_risk] at hk; linarith

theorem positive_dim (hc : Calibrated mass Γ L ψ) {y z : Y}
    (h : ∀ a ∈ Γ (stdSimplex.vertex y), a ∉ Γ (stdSimplex.vertex z)) : 0 < finrank ℝ E := by
  rw [finrank_pos_iff]
  by_contra! hs
  obtain ⟨x,hx⟩ := anchor hc y
  obtain ⟨v,hv⟩ := anchor hc z
  exact h _ (hx x le_rfl) (hv x (by rw [Subsingleton.elim x v]))

/-- A shared improving ray would lead to a report correct at both vertices
on a line. This applies to every calibrated convex loss. -/
theorem nonattained_face (hl : ConvexLoss L) (hc : Calibrated mass Γ L ψ) {p : Law Y}
    (hn : ¬ ∃ x, Best L (mass p) x) {y z : Y} (hy : 0 < mass p y) (hz : 0 < mass p z)
    (h : ∀ a ∈ Γ (stdSimplex.vertex y), a ∉ Γ (stdSimplex.vertex z)) : 2 ≤ finrank ℝ E := by
  by_contra! ht
  obtain ⟨d,hd,he⟩ := escape_support hl (fun q => (hc q).1) hn
  obtain ⟨V,hv,hh⟩ := transversal (show d ≠ 0 by intro e; simp [e] at hd)
  have : Subsingleton V := finrank_zero_iff.mp (show finrank ℝ V = 0 by omega)
  obtain ⟨x,hx⟩ := anchor hc y
  obtain ⟨v,hv⟩ := anchor hc z
  obtain ⟨u,t,rfl⟩ := hh x
  obtain ⟨w,s,rfl⟩ := hh v
  rw [Subsingleton.elim w u] at hv
  rcases le_total t s with hts|hst
  · have hh := he y hy (u.val+t • d) (s-t) (by linarith)
    rw [add_assoc,← add_smul,add_sub_cancel] at hh
    exact h _ (hx _ hh) (hv _ le_rfl)
  · have hh := he z hz (u.val+s • d) (t-s) (by linarith)
    rw [add_assoc,← add_smul,add_sub_cancel] at hh
    exact h _ (hx _ le_rfl) (hv _ hh)

end Vertices

/-- A single attained risk on the support blocks escape under uniqueness. -/
theorem attained_on_support (S : Single L) (hf : ∀ p : Law Y, FiniteRisk L (mass p))
    {p q : Law Y} (h : Supported (mass q) (mass p)) {u : E} (hu : Best L (mass q) u) :
    ∃ v, Best L (mass p) v := by
  by_contra hn
  obtain ⟨d,hd,he⟩ := escape_support S.convex hf hn
  have hv : risk L (mass q) (u+d) ≤ risk L (mass q) u := by
    apply Finset.sum_le_sum
    intro y _
    rcases (q.property.1 y).eq_or_lt with hz|hz
    · change mass q y * _ ≤ mass q y * _
      rw [show mass q y = 0 from hz.symm]; simp
    have hp : 0 < mass p y := lt_of_le_of_ne (p.property.1 y) (fun e => hz.ne' (h y e.symm))
    exact mul_le_mul_of_nonneg_left (by simpa using he y hp u 1 zero_le_one) hz.le
  have eq := S.unique q u hu (u+d) (fun w => hv.trans (hu w))
  simp [show d = 0 from add_left_cancel (eq.symm.trans (add_zero u).symm)] at hd

end SmoothRates
