import WhiteBox.Pointed

/-! At every margin and every bias, finite linear feasibility tests characterize
verification of candidate patch and row designs. -/

namespace WhiteBox
open Module
noncomputable section

namespace Trial
variable {F D I J A Y : Type} [Fintype F] [Fintype D] [Fintype I]
  [AddCommGroup Y] [Module ℝ Y] {p q b f : ℕ} {w : Trial F D (Vec J)} {R : SAE D J}

/-- Each choice of support, coordinate and sign is one conjunction of weak
linear constraints. All patches and rows are fixed when checking the design. -/
def Face (w : Trial F D (Vec J)) (R : SAE D J) (T : Small w.Branch w.s)
    (i : w.Branch) (d : D) (sign : Bool) (X : w.Weights) : Prop :=
  (∀ t ∉ T.val, X t = 0) ∧
  (∀ t c, -w.ε ≤ X t c ∧ X t c ≤ w.ε) ∧
  (∀ t, R.activeMap (X t) = 0 ∧ ∀ j, R.bias j ≤ 0 → dot (R.rows j) (X t) ≤ -R.bias j) ∧
  w.margin ≤ w.gain * (if sign then X i d else -X i d)

variable (h : w.Regular) (hm : w.monitor = R.monitor)
include h hm

theorem faces (X : w.Weights) :
    w.Bad X ∧ w.report X = w.report 0 ↔ ∃ T i d sign, w.Face R T i d sign X := by
  have he : ‖X‖ ≤ w.ε ↔ ∀ t c, -w.ε ≤ X t c ∧ X t c ≤ w.ε := by
    simp only [pi_norm_le_iff_of_nonneg h.tolerance,Real.norm_eq_abs,abs_le]
  have hv : w.margin ≤ w.gain*‖X‖ ↔ ∃ i d, ∃ s : Bool,
      w.margin ≤ w.gain * (if s then X i d else -X i d) := by
    constructor
    · intro hx
      have hg := pos_of_mul_pos_left (h.positive.trans_le hx) (norm_nonneg _)
      have hp := div_pos h.positive hg
      have hn := not_lt.mpr ((div_le_iff₀' hg).mpr hx)
      simp only [pi_norm_lt_iff hp,not_forall,not_lt,Real.norm_eq_abs,le_abs] at hn
      obtain ⟨i,d,hd⟩ := hn
      rcases hd with hd|hd
      · exact ⟨i,d,true,(div_le_iff₀' hg).mp hd⟩
      · exact ⟨i,d,false,(div_le_iff₀' hg).mp hd⟩
    · rintro ⟨i,d,s,hs⟩
      apply hs.trans
      apply mul_le_mul_of_nonneg_left _ (show 0 ≤ w.gain by unfold gain; positivity)
      refine le_trans ?_ ((norm_le_pi_norm (X i) d).trans (norm_le_pi_norm X i))
      rw [Real.norm_eq_abs]
      cases s
      · exact neg_le_abs _
      · exact le_abs_self _
  constructor
  · rintro ⟨hb,ho⟩
    obtain ⟨⟨T,hT⟩,_,hg⟩ := (bad_iff h _).mp hb
    obtain ⟨hn,hc⟩ := (same_polytope h hm _).mp ⟨hb.2.2.1,ho⟩
    obtain ⟨i,d,s,hs⟩ := hv.mp hg
    exact ⟨T,i,d,s,hT,he.mp hn,hc,hs⟩
  · rintro ⟨T,i,d,s,hT,hn,hc,hs⟩
    obtain ⟨hf,ho⟩ := (same_polytope h hm _).mpr ⟨he.mpr hn,hc⟩
    exact ⟨(bad_iff h _).mpr ⟨⟨T,hT⟩,(fidelity_iff h _).mp hf,hv.mpr ⟨i,d,s,hs⟩⟩,ho⟩

/-- A minimax criterion valid even in the gap between the local cone radius and
reconstruction radius. Inspectors may choose arbitrary linear vector patches. -/
theorem polytope_law (P : A → w.Weights →ₗ[ℝ] Y) :
    CanAudit P w.report w.Bad I p q b f ↔
      ∃ (L : Finset I) (S : I → Finset A) (a : I → Fin q → Row w.Weights),
      Fintype.card I ≤ L.card + b ∧ (∀ i, (S i).card ≤ p) ∧
      ∀ K ⊆ L, f < K.card → ∀ T i d sign, ¬∃ X, w.Face R T i d sign X ∧ Silent P S a K X := by
  rw [normal_form]
  constructor
  · rintro ⟨L,S,a,hL,hS,ha⟩
    refine ⟨L,S,a,hL,hS,fun K hK hk T i d s => ?_⟩
    rintro ⟨x,hf,hs⟩
    obtain ⟨hb,ho⟩ := (faces h hm x).mpr ⟨T,i,d,s,hf⟩
    exact ha K hK hk x hb ho hs
  · rintro ⟨L,S,a,hL,hS,ha⟩
    refine ⟨L,S,a,hL,hS,fun K hK hk x hx ho hs => ?_⟩
    obtain ⟨T,i,d,s,hf⟩ := (faces h hm x).mp ⟨hx,ho⟩
    exact ha K hK hk T i d s ⟨x,hf,hs⟩

end Trial
end
end WhiteBox
