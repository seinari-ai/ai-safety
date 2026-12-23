import ScalarDesign.Center

/-!
Across n outcomes, count one base affine form per outcome and T additional
forms. Their within-outcome differences are one linear map D plus offsets.
If D loses rank, every bounded risk factors through its image. If D is
onto, translate every difference to zero at once: all risks share a minimum.
-/

open Set Module ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign.Pieces
open Center

variable {Y K T I A : Type*} [Fintype Y] [Fintype K] [Fintype T]
    {P : I → V Y} {Γ : I → Set A} {L : Loss Y (V K)} {ψ : V K → A}

/-- One base affine form and the maximum of zero and all increments owned by y.
Encoding each maximum by a least-upper-bound test avoids an empty-index case. -/
structure Chart (L : Loss Y (V K)) (T : Type*) where
  D : V K →ₗ[ℝ] V T
  a : V T
  owner : T → Y
  b : V Y
  s : Y → V K →ₗ[ℝ] ℝ
  le : ∀ y u r, L y u ≤ b y + s y u + r ↔
    0 ≤ r ∧ ∀ t, owner t = y → a t + D u t ≤ r

omit [Fintype K] [Fintype T] in
theorem minimum {u v : V K} {p : V Y} (hb : FiniteRisk L p)
    (h : ∀ c : ℝ, 0 ≤ c → ∀ y,
      L y (u + c • (v-u)) = L y u + c * (L y v - L y u)) :
    risk L p u ≤ risk L p v := by
  by_contra! hn
  obtain ⟨m,hm⟩ := hb
  let c := (risk L p u - m + 1) / (risk L p u - risk L p v)
  have hc : 0 ≤ c := div_nonneg (by linarith [show m ≤ risk L p u from hm (mem_range_self u)])
    (sub_nonneg.mpr hn.le)
  have hmul : c * (risk L p u - risk L p v) = risk L p u - m + 1 :=
    div_mul_cancel₀ _ (sub_pos.mpr hn).ne'
  have he : risk L p (u+c • (v-u)) = risk L p u + c * (risk L p v - risk L p u) := by
    simp only [risk,← Finset.sum_sub_distrib,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    rw [h c hc y]; ring
  linarith [show m ≤ risk L p (u+c • (v-u)) from hm (mem_range_self _)]

namespace Chart
variable (C : Chart L T)
omit [Fintype Y] [Fintype K] [Fintype T] in
theorem shift {u v : V K} (h : C.D v = C.D u) (y : Y) :
    L y v = L y u + (C.s y v - C.s y u) := by
  have f (x w : V K) (e : C.D x = C.D w) : L y x ≤ C.b y + C.s y x + (L y w - (C.b y + C.s y w)) := by
    apply (C.le y x _).mpr
    rw [e]
    exact (C.le y w _).mp (by linarith)
  linarith [f v u h,f u v h.symm]

omit [Fintype K] [Fintype T] in
theorem same {u v : V K} {p : V Y} (hb : FiniteRisk L p) (h : C.D v = C.D u) :
    risk L p u ≤ risk L p v := by
  apply minimum hb
  intro c _ y
  have e : C.D (u + c • (v-u)) = C.D u := by simp [h]
  rw [C.shift e y,C.shift h y,map_add,map_smul,map_sub,smul_eq_mul]
  ring

omit [Fintype K] [Fintype T] in
theorem vertex {u : V K} (h : C.D u = -C.a) {p : V Y} (hb : FiniteRisk L p) :
    Best L p u := by
  intro v
  apply minimum hb
  intro c hc y
  have hu : L y u = C.b y + C.s y u := by
    have hl := ((C.le y u (L y u - (C.b y + C.s y u))).mp (by linarith)).1
    have hh := (C.le y u 0).mpr ⟨le_rfl,fun t _ => by simp [h]⟩
    linarith
  rcases eq_or_lt_of_le hc with rfl|hc
  · simp
  let w := u + c • (v-u)
  have hw : C.s y w = C.s y u + c * (C.s y v - C.s y u) := by simp [w]
  have he (t) : C.a t + C.D w t = c * (C.a t + C.D v t) := by
    simp [w,h]; ring
  have f (r : ℝ) : L y w ≤ C.b y + C.s y w + c*r ↔ L y v ≤ C.b y + C.s y v + r := by
    rw [C.le,C.le]
    simp only [he,mul_nonneg_iff_of_pos_left hc,mul_le_mul_iff_right₀ hc]
  have hl := (f (L y v - (C.b y + C.s y v))).mpr (by linarith)
  have hh := (f ((L y w - (C.b y + C.s y w))/c)).mp (by rw [mul_div_cancel₀ _ hc.ne']; linarith)
  have hg := (le_div_iff₀ hc).mp (show L y v - (C.b y + C.s y v) ≤
    (L y w - (C.b y + C.s y w))/c by linarith)
  change L y w = _
  rw [hu]
  linarith

omit [Fintype T] in
include C in
theorem compress (hc : ConvexLoss L) (ha : Calibrated P Γ L ψ) :
    CalibratesVia P Γ (V (Fin (finrank ℝ C.D.range))) := by
  obtain ⟨g,hg⟩ := C.D.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr C.D.surjective_rangeRestrict)
  let e := (finBasis ℝ C.D.range).equivFun
  let F := g.comp e.symm.toLinearMap
  refine ⟨fun y => L y ∘ F,ψ ∘ F,fun y => (hc y).comp_linearMap F,fun i => ?_⟩
  obtain ⟨hb,u,ε,hε,hu⟩ := ha i
  refine ⟨?_,e (C.D.rangeRestrict u),ε,hε,fun v hv => ?_⟩
  · obtain ⟨b,hm⟩ := hb
    refine ⟨b,?_⟩
    rintro _ ⟨v,rfl⟩
    exact hm (mem_range_self (F v))
  have he : C.D (F (e (C.D.rangeRestrict u))) = C.D u := by
    change C.D (g (e.symm (e (C.D.rangeRestrict u)))) = _
    rw [e.symm_apply_apply]
    exact congrArg Subtype.val (LinearMap.congr_fun hg (C.D.rangeRestrict u))
  exact le_trans (add_le_add (C.same hb he.symm) le_rfl) (hu _ hv)

/- At minimal dimension d, at least d+1 extra pieces are necessary. -/
include C in
theorem extra (hc : ConvexLoss L) (ha : Calibrated P Γ L ψ) (hn : ¬∃ a, ∀ i, a ∈ Γ i)
    (hd : ∀ r : ℕ, CalibratesVia P Γ (V (Fin r)) → Fintype.card K ≤ r) :
    Fintype.card K + 1 ≤ Fintype.card T := by
  have he := hd _ (C.compress hc ha)
  have ht := Submodule.finrank_le C.D.range
  rw [show finrank ℝ (V T) = Fintype.card T from finrank_pi _] at ht
  by_contra! h
  have htop : C.D.range = ⊤ := Submodule.eq_top_of_finrank_eq (by
    rw [show finrank ℝ (V T) = Fintype.card T from finrank_pi _]; omega)
  obtain ⟨u,hu⟩ := LinearMap.range_eq_top.mp htop (-C.a)
  apply hn
  refine ⟨ψ u,fun i => ?_⟩
  obtain ⟨hb,v,ε,hε,hv⟩ := ha i
  by_contra hi
  linarith [hv _ hi,C.vertex hu hb v]

end Chart
end ScalarDesign.Pieces
