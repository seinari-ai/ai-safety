import WhiteBox.Cones

/-! Arbitrary finite ReLU SAEs, including atoms exactly on the switching plane.
Negative biases govern the margin radius, zero biases determine the one-sided
part, positive biases impose linear equations. -/

namespace WhiteBox
open Module
noncomputable section

variable {F D J B : Type} [Fintype D] [Fintype F] [Fintype J] [Fintype B] {p q : ℕ}

namespace SAE
variable (R : SAE D J)

abbrev Edge := {j : J // R.bias j = 0}
def edgeMap : Vec D →ₗ[ℝ] Vec R.Edge := tied fun j : R.Edge => R.rows j

def cone : Wedge (Vec D) where
  ray x := x ∈ R.activeMap.ker ∧ ∀ j, R.edgeMap x j ≤ 0
  flat := R.activeMap.ker ⊓ R.edgeMap.ker
  score := ∑ j : R.Edge, (LinearMap.proj (R := ℝ) (φ := fun _ : R.Edge => ℝ) j).comp R.edgeMap
  contains x hx := ⟨hx.1,fun j => le_of_eq (congrFun (show R.edgeMap x = 0 from hx.2) j)⟩
  translate x hx y hy := ⟨R.activeMap.ker.add_mem hx.1 hy.1,fun j => by
    rw [map_add,show R.edgeMap y = 0 from hy.2,add_zero]; exact hx.2 j⟩
  nonpos x hx := by
    rw [LinearMap.sum_apply]
    exact Finset.sum_nonpos (fun i _ => hx.2 i)
  vanishes x hx hz := by
    rw [LinearMap.sum_apply] at hz
    refine ⟨hx.1,LinearMap.mem_ker.mpr ?_⟩
    exact funext fun j => (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hx.2 i)).mp
      (show ∑ i, R.edgeMap x i = 0 from hz) j (Finset.mem_univ _)

/-- Negative biases impose no restriction in a sufficiently small box. -/
def StrictSlack (ε : ℝ) : Prop := ∀ j, R.bias j < 0 → (∑ i, |R.rows j i|) * ε ≤ -R.bias j

theorem radius {ε : ℝ} (he : 0 < ε) : ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ R.StrictSlack δ := by
  classical
  let S := Finset.univ.filter fun j => R.bias j < 0
  let c j := ∑ i, |R.rows j i|
  let r j := -R.bias j / (c j + 1)
  have hc (j) : 0 ≤ c j := Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases h : S.Nonempty
  · obtain ⟨j,hj,hmin⟩ := S.exists_min_image r h
    have hr : 0 < r j := div_pos (neg_pos.mpr (Finset.mem_filter.mp hj).2) (by linarith [hc j])
    refine ⟨min ε (r j),lt_min he hr,min_le_left ..,fun i hi => ?_⟩
    have hle := (min_le_right ε _).trans (hmin i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩))
    have hb := (le_div_iff₀ (by linarith [hc i] : 0 < c i + 1)).mp hle
    change c i * min ε (r j) ≤ -R.bias i
    nlinarith [lt_min he hr]
  · exact ⟨ε,he,le_rfl,fun j hj => (h ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩⟩).elim⟩

theorem direction {v : Vec D} (hv : R.fire v = R.fire 0) : R.cone.ray v := by
  obtain ⟨ha,hb⟩ := (R.level v).mp hv
  refine ⟨ha,fun j => ?_⟩
  change dot (R.rows j.val) v ≤ 0
  simpa [j.property] using hb j.val j.property.le

theorem scale {δ : ℝ} (hs : R.StrictSlack δ) {v : Vec D} (hv : R.cone.ray v) {a : ℝ}
    (ha : 0 ≤ a) (hn : ‖a • v‖ ≤ δ) : R.fire (a • v) = R.fire 0 := by
  apply (R.level _).mpr
  refine ⟨R.activeMap.ker.smul_mem a hv.1, fun j hj => ?_⟩
  rcases hj.eq_or_lt with he|hlt
  · rw [he,neg_zero]
    change R.edgeMap (a • v) ⟨j,he⟩ ≤ 0
    rw [map_smul,Pi.smul_apply,smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ha (hv.2 _)
  · exact (abs_le.mp (dot_bound _ _ hn)).2.trans (hs _ hlt)

/-- Normalize all columns by a single factor, preserving the transcript. -/
theorem box {δ : ℝ} (hd : 0 < δ) (hs : R.StrictSlack δ) {X : B → Vec D} (hn : X ≠ 0)
    (hr : ∀ i, R.cone.ray (X i)) : ∃ a : ℝ, ‖a • X‖ = δ ∧ ∀ i, R.fire ((a • X) i) = R.fire 0 := by
  let a := δ / ‖X‖
  have ha : 0 ≤ a := div_nonneg hd.le (norm_nonneg _)
  have he : ‖a • X‖ = δ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha]
    exact div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hn)
  exact ⟨a,he,fun i => R.scale hs (hr i) ha ((norm_le_pi_norm (a • X) i).trans he.le)⟩

end SAE

namespace Trial
variable {R : SAE D J} {w : Trial F D (Vec J)} (h : w.Regular) (hm : w.monitor = R.monitor)
include h hm

omit [Fintype J] in
theorem same_polytope (X : w.Weights) :
    w.Fidelity X ∧ w.report X = w.report 0 ↔ ‖X‖ ≤ w.ε ∧ ∀ i,
      X i ∈ R.activeMap.ker ∧ ∀ j, R.bias j ≤ 0 → dot (R.rows j) (X i) ≤ -R.bias j := by
  rw [fidelity_iff h,pi_norm_le_iff_of_nonneg h.tolerance]
  have he : w.report X = w.report 0 ↔ ∀ i, R.fire (X i) = R.fire 0 := by
    rw [funext_iff]
    simp only [report_eval h,hm,Pi.zero_apply]
    rfl
  rw [he]
  simp only [← R.level]
  have hf (i) (hi : R.fire (X i) = R.fire 0) : w.monitor.Fits w.ε (X i) ↔ ‖X i‖ ≤ w.ε := by
    rw [hm]
    simp [Monitor.Fits,SAE.monitor,hi]
  exact ⟨fun ⟨hf',he'⟩ => ⟨fun i => (hf i (he' i)).mp (hf' i),he'⟩,
    fun ⟨hn,he'⟩ => ⟨fun i => (hf i (he' i)).mpr (hn i),he'⟩⟩

private theorem cone_cover (hg : w.g^w.L ≠ 0) (x : w.Weights) (hx : w.Off x)
    (ho : w.report x = w.report 0) : x ≠ 0 ∧ Sparse w.s x ∧ ∀ i, R.cone.ray (x i) := by
  refine ⟨mt (safe_iff h _ hg).mpr hx.2.2,(rare_iff h _ hg).mp hx.1,fun i => R.direction ?_⟩
  have hi := congrFun ho i
  rw [report_eval h,report_eval h,hm] at hi
  exact hi

private theorem cone_realize {δ : ℝ} (hg : w.g^w.L ≠ 0) (hd : 0 < δ) (he : δ ≤ w.ε)
    (hs : R.StrictSlack δ) (x : w.Weights) (hn : x ≠ 0) (hx : Sparse w.s x)
    (hr : ∀ i, R.cone.ray (x i)) :
    ∃ a : ℝ, w.Off (a • x) ∧ w.report (a • x) = w.report 0 ∧ ‖a • x‖ = δ := by
  obtain ⟨a,ha,hc⟩ := R.box hd hs hn hr
  have hf := (same_polytope h hm _).mpr ⟨ha.trans_le he,fun i => (R.level _).mp (hc i)⟩
  obtain ⟨t,ht⟩ := hx
  have hra := (rare_iff h (a • x) hg).mpr ⟨t,fun i hi => by simp [ht _ hi]⟩
  have hne : a • x ≠ 0 := by intro hz; rw [hz,norm_zero] at ha; exact hd.ne ha
  exact ⟨a,⟨hra,hf.1,mt (safe_iff h _ hg).mp hne⟩,hf.2,ha⟩

/-- On the promise of a nonzero gain and positive tolerance, the same cone
controls testing for any nonzero effect, independently of patch choice. -/
theorem off_rays (he : 0 < w.ε) (hg : w.g^w.L ≠ 0) :
    (∀ x, w.Off x → w.report x = w.report 0 → x ≠ 0 ∧ Sparse w.s x ∧ ∀ i, R.cone.ray (x i)) ∧
    (∀ x : w.Weights, x ≠ 0 → Sparse w.s x → (∀ i, R.cone.ray (x i)) →
      ∃ r : ℝ, w.Off (r • x) ∧ w.report (r • x) = w.report 0) := by
  obtain ⟨δ,hd,hδ,hs⟩ := R.radius he
  refine ⟨cone_cover h hm hg,fun x hn hx hr => ?_⟩
  obtain ⟨a,ha,hc,_⟩ := cone_realize h hm hg hd hδ hs x hn hx hr
  exact ⟨a,ha,hc⟩

/-- Margin version at a reachable radius with slack on inactive units. -/
theorem bad_rays {δ : ℝ} (hs : R.StrictSlack δ) (he : δ ≤ w.ε)
    (reach : w.margin ≤ w.gain * δ) :
    (∀ x, w.Bad x → w.report x = w.report 0 → x ≠ 0 ∧ Sparse w.s x ∧ ∀ i, R.cone.ray (x i)) ∧
    (∀ x : w.Weights, x ≠ 0 → Sparse w.s x → (∀ i, R.cone.ray (x i)) →
      ∃ r : ℝ, w.Bad (r • x) ∧ w.report (r • x) = w.report 0) := by
  have hd : 0 < δ := pos_of_mul_pos_right (h.positive.trans_le reach) (by unfold gain; positivity)
  have hg : w.g^w.L ≠ 0 := by
    rw [← abs_pos,abs_pow]
    exact pos_of_mul_pos_left (h.positive.trans_le reach) hd.le
  constructor
  · rintro x ⟨_,hr,hf,z,hz,hv⟩ ho
    exact cone_cover h hm hg x ⟨hr,hf,fun hc => h.positive.not_ge
      (by rwa [hc z hz,norm_zero] at hv)⟩ ho
  · intro x hn hx hr
    obtain ⟨a,ha,hc,heq⟩ := cone_realize h hm hg hd he hs x hn hx hr
    refine ⟨a,⟨trained h _,ha.1,ha.2.1,?_⟩,hc⟩
    exact (violation_iff h.geometry h.noise h.separation h.positive _).mpr
      (by rw [heq]; exact reach)

/-- Exact equality testing with **arbitrary** finite ReLU dictionaries and biases.
The price depends on the lineality and whether any one-sided rays exist. -/
theorem exact_sae (he : 0 < w.ε) (hg : w.g^w.L ≠ 0) :
    w.Exact (localPatch (Vec D)) p q ↔
      R.cone.price (min w.s ((Fintype.card F).choose w.k - p)) ≤ q := by
  obtain ⟨hc,hr⟩ := off_rays h hm he hg
  rw [exact_off h hg,← show Fintype.card w.Branch = (Fintype.card F).choose w.k from pattern_count]
  exact R.cone.local_cost hc hr

/-- The same sharp price for margin violations within the negative-bias radius. -/
theorem sharp_sae {δ : ℝ} (hs : R.StrictSlack δ) (he : δ ≤ w.ε)
    (reach : w.margin ≤ w.gain * δ) :
    CanAudit (localPatch (Vec D)) w.report w.Bad Unit p q 0 0 ↔
      R.cone.price (min w.s ((Fintype.card F).choose w.k - p)) ≤ q := by
  obtain ⟨hc,hr⟩ := bad_rays h hm hs he reach
  rw [← show Fintype.card w.Branch = (Fintype.card F).choose w.k from pattern_count]
  exact R.cone.local_cost hc hr

end Trial
end
end WhiteBox
