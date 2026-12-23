import ConvexReports.Mode

/-!
# A finite union of thick patches suffices for maximal dimension

Restrict to the mass hyperplane. The components below are boxes in the sup
norm; even their closures have a uniform positive classification margin. The
single scalar statistic, identification and strict score restrict unchanged.
Compactness is applied to the directions, not to a space of surrogates.
-/

noncomputable section
open Set Module Metric
open scoped Classical
namespace ConvexReports.Bands
variable {Y : Type*} [Fintype Y]

structure Box (Y : Type*) [Fintype Y] where
  base : Vector Y
  w : Y
  r : ℝ
  positive : 0 < r
  fixed : ∑ j, base j = mass Y
  good : closedBall base r ⊆ Patch w

/-- A patch sees all directions hitting its interior at some positive scale. -/
def Box.sees (B : Box Y) : Set (Vector Y) :=
  ⋃ t : {t : ℝ // 0 < t}, {x | 0 < x B.w} ∩
    ((fun x => center Y + t.val • x) ⁻¹' ball B.base B.r)

theorem Box.opened (B : Box Y) : IsOpen B.sees := by
  refine isOpen_iUnion fun t => (isOpen_lt continuous_const (continuous_apply B.w)).inter ?_
  exact isOpen_ball.preimage (show Continuous (fun x : Vector Y => center Y + t.val • x) by fun_prop)

def directions (Y : Type*) [Fintype Y] :=
  sphere (0 : Vector Y) 1 ∩ {x | total Y x = 0}

theorem compact_directions : IsCompact (directions Y) :=
  (isCompact_sphere _ _).inter_right
    (isClosed_eq (total Y).continuous_of_finiteDimensional continuous_const)

theorem covered : directions Y ⊆ ⋃ B : Box Y, B.sees := by
  rintro x ⟨hx,hz⟩
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  have hsum : ∑ j, x j = 0 := (total_apply x).symm.trans hz
  obtain ⟨i,t,ht,hx',hp⟩ := ray hn hsum
  obtain ⟨r,hr,hs⟩ := isOpen_iff.mp (patch_open i) _ hp
  have hm : ∑ j, (center Y + t • x) j = mass Y := by
    simp [Finset.sum_add_distrib,← Finset.mul_sum,hsum,mass]
  let B : Box Y := ⟨_,i,r/2,half_pos hr,hm,(closedBall_subset_ball (half_lt_self hr)).trans hs⟩
  exact mem_iUnion.mpr ⟨B,mem_iUnion.mpr ⟨⟨t,ht⟩,hx',mem_ball_self B.positive⟩⟩

structure Cover (Y : Type*) [Fintype Y] where
  boxes : Finset (Box Y)
  covers : directions Y ⊆ ⋃ B ∈ boxes, B.sees

theorem finite_cover (Y : Type*) [Fintype Y] : Nonempty (Cover Y) := by
  obtain ⟨s,hs⟩ := (compact_directions (Y := Y)).elim_finite_subcover Box.sees Box.opened covered
  exact ⟨⟨s,hs⟩⟩

namespace Cover

variable (D : Cover Y)

def Inside (i : Law Y) := ∃ B ∈ D.boxes, B.w = i.w ∧ i.p ∈ ball B.base B.r

abbrev Point := {i : Law Y // D.Inside i}

def P (i : D.Point) := i.val.p

def w (i : D.Point) := i.val.w

def goal (i : D.Point) : Set Y := {D.w i}

/-- The index permits overlapping boxes of the same label. -/
theorem sees_ray (x : Vector Y) (hx : x ≠ 0) (hz : ∑ j, x j = 0) :
    ∃ (i : D.Point) (s : ℝ), 0 < s ∧ 0 < x (D.w i) ∧ D.P i = center Y + s • x := by
  let v := ‖x‖⁻¹ • x
  have hv : v ∈ directions Y := by
    refine ⟨?_,?_⟩
    · rw [mem_sphere,dist_zero_right]
      simpa using norm_smul_inv_norm (𝕜 := ℝ) hx
    · simp [v,total_apply,hz,← Finset.mul_sum]
  obtain ⟨B,hB,hb⟩ := mem_iUnion₂.mp (D.covers hv)
  obtain ⟨t,ht,hu⟩ := mem_iUnion.mp hb
  let p := center Y + t.val • v
  have hm : ∑ j, p j = mass Y := by
    have he : ∑ j, v j = 0 := (total_apply v).symm.trans hv.2
    simp [p,Finset.sum_add_distrib,← Finset.mul_sum,he,mass]
  let i : D.Point := ⟨⟨p,B.w,B.good (ball_subset_closedBall hu),hm⟩,B,hB,rfl,hu⟩
  refine ⟨i,t.val * ‖x‖⁻¹,mul_pos t.property (inv_pos.mpr (norm_pos_iff.mpr hx)),?_,?_⟩
  · exact pos_of_mul_pos_right ht (inv_nonneg.mpr (norm_nonneg x))
  · change center Y + t.val • v = _
    rw [mul_smul]

theorem obstacle : Radial D.P D.goal (center Y) (total Y).ker.subtype :=
  radial_of_rays (w := D.w) (fun i => i.val.valid) D.sees_ray

/-- The uniform margin holds on the closed boxes in ambient space. -/
theorem margin : ∃ δ : ℝ, 0 < δ ∧ ∀ B ∈ D.boxes, ∀ p ∈ closedBall B.base B.r,
    ∀ j, j ≠ B.w → δ ≤ p B.w - p j := by
  let gap (B : Box Y) (j : Y) (p : Vector Y) := p B.w - p j
  let good (B : Box Y) := ⋃ j : {j : Y // j ≠ B.w}, gap B j '' closedBall B.base B.r
  have hg (B : Box Y) : IsCompact (good B) := isCompact_iUnion fun j =>
    (isCompact_closedBall _ _).image ((continuous_apply _).sub (continuous_apply _))
  have hc := D.boxes.isCompact_biUnion fun B _ => hg B
  obtain ⟨δ,hδ,h⟩ := hc.exists_forall_le' continuous_id.continuousOn (a := (0 : ℝ)) (by
    intro u hu
    obtain ⟨B,_,hB⟩ := mem_iUnion₂.mp hu
    obtain ⟨j,p,hp,rfl⟩ := mem_iUnion.mp hB
    exact sub_pos.mpr ((B.good hp).2.2.1 j j.property))
  exact ⟨δ,hδ,fun B hB p hp j hj => h _ (mem_iUnion₂.mpr
    ⟨B,hB,mem_iUnion.mpr ⟨⟨j,hj⟩,p,hp,rfl⟩⟩)⟩

variable [Nonempty Y]

def one : ScalarWitness D.P D.goal :=
  ⟨fun i => stat i.val,score,ident,readout Y,fun i => correct i.val,
    fun i => best i.val,fun i => ident_risk i.val⟩

theorem gap : Calibrated D.P D.goal score (readout Y) := fun i => calibrated Y i.val

theorem upper (a : Y) : BothVia D.P D.goal (Vector (Others a)) :=
  mode_upper (P := D.P) (Γ := D.goal) mass_pos (fun i => i.val.fixed) a (fun i => (mode i.val).subset)

theorem lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : Via D.P D.goal E) :
    Fintype.card Y - 1 ≤ finrank ℝ E := by
  rw [← dim (Y := Y)]
  exact D.obstacle.rank h

theorem nonconstant (hY : 1 < Fintype.card Y) : ¬∃ a, ∀ i, a = D.w i :=
  Bands.nonconstant hY D.obstacle

/-- Unit-simplex rescaling of the cover: dividing by total mass `mass Y`
preserves every positivity, margin, scalar-witness, calibration and dimension property. -/
def prob (i : D.Point) : Vector Y := (mass Y)⁻¹ • D.P i

theorem prob_pos (i : D.Point) (j : Y) : 0 < D.prob i j :=
  mul_pos (inv_pos.mpr mass_pos) (i.val.valid.1 j)

theorem prob_sum (i : D.Point) : ∑ j, D.prob i j = 1 := by
  simp only [prob,P,Pi.smul_apply,smul_eq_mul,← Finset.mul_sum,i.val.fixed]
  exact inv_mul_cancel₀ (mass_pos (Y := Y)).ne'

theorem prob_margin : ∃ δ : ℝ, 0 < δ ∧ ∀ B ∈ D.boxes,
    ∀ p ∈ closedBall ((mass Y)⁻¹ • B.base) ((mass Y)⁻¹ * B.r),
    ∀ j, j ≠ B.w → δ ≤ p B.w - p j := by
  obtain ⟨δ,hδ,hm⟩ := D.margin
  have hm0 : 0 < mass Y := mass_pos
  refine ⟨(mass Y)⁻¹ * δ,mul_pos (inv_pos.mpr hm0) hδ,fun B hB p hp j hj => ?_⟩
  have hmp : mass Y • p ∈ closedBall B.base B.r := by
    rw [mem_closedBall,dist_eq_norm] at hp ⊢
    have e : mass Y • p - B.base = mass Y • (p - (mass Y)⁻¹ • B.base) := by
      rw [smul_sub,smul_smul,mul_inv_cancel₀ hm0.ne',one_smul]
    rw [e,norm_smul,Real.norm_of_nonneg hm0.le]
    calc
      mass Y * ‖p - (mass Y)⁻¹ • B.base‖ ≤ mass Y * ((mass Y)⁻¹ * B.r) :=
        mul_le_mul_of_nonneg_left hp hm0.le
      _ = B.r := by rw [← mul_assoc,mul_inv_cancel₀ hm0.ne',one_mul]
  have h := hm B hB (mass Y • p) hmp j hj
  simp only [Pi.smul_apply,smul_eq_mul,← mul_sub] at h
  have h' := mul_le_mul_of_nonneg_left h (inv_pos.mpr hm0).le
  rwa [← mul_assoc,inv_mul_cancel₀ hm0.ne',one_mul] at h'

def prob_one : ScalarWitness D.prob D.goal :=
  ⟨fun i => stat i.val,score,ident,readout Y,fun i => correct i.val,
    fun i r => by
      have hm : 0 < (mass Y)⁻¹ := inv_pos.mpr mass_pos
      have hb : Best score (D.prob i) r ↔ Best score (D.P i) r :=
        forall_congr' fun v => by simp only [prob,risk_smul]; exact mul_le_mul_iff_right₀ hm
      exact hb.trans (best i.val r),
    fun i r => by
      have hm : (mass Y)⁻¹ ≠ 0 := (inv_pos.mpr mass_pos).ne'
      have hz : risk ident (D.prob i) r = 0 ↔ risk ident (D.P i) r = 0 := by
        simp only [prob,risk_smul,mul_eq_zero,hm,false_or]
      exact hz.trans (ident_risk i.val r)⟩

theorem prob_gap : Calibrated D.prob D.goal score (readout Y) := by
  have hm : 0 < (mass Y)⁻¹ := inv_pos.mpr mass_pos
  intro i
  obtain ⟨⟨b,hb⟩,v,ε,hε,h⟩ := D.gap i
  refine ⟨⟨(mass Y)⁻¹ * b,?_⟩,v,(mass Y)⁻¹ * ε,mul_pos hm hε,fun u hu => ?_⟩
  · rintro _ ⟨u,rfl⟩
    rw [prob,risk_smul]
    exact mul_le_mul_of_nonneg_left (hb (mem_range_self u)) hm.le
  · rw [prob,risk_smul,risk_smul,← mul_add]
    exact mul_le_mul_of_nonneg_left (h u hu) hm.le

theorem prob_upper (a : Y) : BothVia D.prob D.goal (Vector (Others a)) := by
  refine mode_upper one_pos D.prob_sum a fun i j hj => (mode i.val).subset fun k => ?_
  have h := hj k
  simp only [prob,Pi.smul_apply,smul_eq_mul] at h
  exact (mul_le_mul_iff_right₀ (inv_pos.mpr (mass_pos (Y := Y)))).mp h

theorem prob_lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (h : Via D.prob D.goal E) :
    Fintype.card Y - 1 ≤ finrank ℝ E := by
  have hm : 0 < mass Y := mass_pos
  have hP (i : D.Point) : D.P i = mass Y • D.prob i := by
    rw [prob,smul_smul,mul_inv_cancel₀ hm.ne',one_smul]
  obtain ⟨S,L,ψ,hL,hh⟩ := h
  refine D.lower ⟨S,L,ψ,hL,hh.imp (fun he i => ?_) (fun hc i => ?_)⟩
  · have hb (u : S) : Best (Domain.within S L) (D.P i) u ↔ Best (Domain.within S L) (D.prob i) u :=
      forall_congr' fun v => by simp only [hP i,risk_smul]; exact mul_le_mul_iff_right₀ hm
    obtain ⟨⟨u,hu⟩,hopt⟩ := he i
    exact ⟨⟨u,(hb u).mpr hu⟩,fun v hv => hopt v ((hb v).mp hv)⟩
  · obtain ⟨⟨b,hb⟩,v,ε,hε,hg⟩ := hc i
    refine ⟨⟨mass Y * b,?_⟩,v,mass Y * ε,mul_pos hm hε,fun u hu => ?_⟩
    · rintro _ ⟨u,rfl⟩
      rw [hP i,risk_smul]
      exact mul_le_mul_of_nonneg_left (hb (mem_range_self u)) hm.le
    · rw [hP i,risk_smul,risk_smul,← mul_add]
      exact mul_le_mul_of_nonneg_left (hg u hu) hm.le

end Cover
end ConvexReports.Bands
