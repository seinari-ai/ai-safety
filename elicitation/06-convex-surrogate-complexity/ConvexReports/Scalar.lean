import ConvexReports.Bands
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# A single identified and elicited number

A disjoint unit interval per label holds the normalized excess. The score
is continuous, nonnegative and piecewise polynomial on the entire real
line. The bands are used in the identifying equation.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports

/-- A scalar intermediate statistic that is both elicited and identified.
Identification is required even at reports outside the range of the statistic. -/
structure ScalarWitness {I A Y : Type*} [Fintype Y] (P : I → Vector Y) (Γ : I → Set A) where
  stat : I → ℝ
  score : Loss Y ℝ
  ident : Loss Y ℝ
  link : ℝ → A
  correct : ∀ i, link (stat i) ∈ Γ i
  elicited : ∀ i r, Best score (P i) r ↔ r = stat i
  identified : ∀ i r, risk ident (P i) r = 0 ↔ r = stat i

namespace Bands
variable {Y : Type*} [Fintype Y]

def start (i : Y) := 3 * (code i : ℝ)

def gate (i : Y) (r : ℝ) := max 0 (min 1 <| min (r - start i + 1) (start i + 2 - r))

theorem limits (i : Y) (r : ℝ) : 0 ≤ gate i r ∧ gate i r ≤ 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem chart {i : Y} {r : ℝ} (h : r ∈ band i) : gate i (start i + r) = 1 := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp h
  have hr : r < 1 := hk.2.trans_le ((div_le_iff₀ (by positivity)).mpr (by simp))
  apply (limits _ _).2.antisymm
  exact (le_min le_rfl (le_min (by linarith [pos h]) (by linarith))).trans (le_max_right _ _)

theorem disjoint {i j : Y} {r : ℝ} (hi : 0 < gate i r) (hj : 0 < gate j r) : i = j := by
  simp only [gate,start,lt_max_iff,lt_self_iff_false,false_or,lt_min_iff] at hi hj
  apply code_inj
  rcases lt_trichotomy (code i) (code j) with h|h|h
  · have h' := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt h)
    rw [Nat.cast_succ] at h'; linarith
  · exact h
  · have h' := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt h)
    rw [Nat.cast_succ] at h'; linarith

variable [Nonempty Y]

def readout (Y : Type*) [Fintype Y] [Nonempty Y] (r : ℝ) : Y :=
  if h : ∃ i : Y, 0 < gate i r then h.choose else Classical.arbitrary Y

theorem decode {i : Y} {r : ℝ} (hr : 0 < gate i r) : readout Y r = i := by
  have h : ∃ i : Y, 0 < gate i r := ⟨i,hr⟩
  rw [readout,dif_pos h]
  exact disjoint h.choose_spec hr

theorem measurable_readout [MeasurableSpace Y] : Measurable (readout Y) := by
  have h (i : Y) : IsOpen {r | 0 < gate i r} := isOpen_lt continuous_const (by unfold gate; fun_prop)
  refine measurable_to_countable fun r => ?_
  let i := readout Y r
  let E := ⋃ j : Y, {t | 0 < gate j t}
  have he : readout Y ⁻¹' {i} = {t | 0 < gate i t} ∪
      (Eᶜ ∩ {t | Classical.arbitrary Y = i}) := by
    ext t
    simp only [mem_preimage,mem_singleton_iff,mem_union,mem_ofPred_eq,mem_inter_iff,
      mem_compl_iff,E,mem_iUnion]
    by_cases ht : ∃ j : Y, 0 < gate j t
    · rw [show readout Y t = ht.choose by rw [readout,dif_pos ht]]
      exact ⟨fun e => .inl (e ▸ ht.choose_spec), fun h' =>
        disjoint ht.choose_spec (h'.resolve_right (fun e => e.1 ht))⟩
    simp [readout,ht,show ¬0 < gate i t from fun e => ht ⟨_,e⟩]
  change MeasurableSet (readout Y ⁻¹' {i})
  rw [he]
  exact (h i).measurableSet.union ((isOpen_iUnion h).measurableSet.compl.inter
    (by by_cases h : Classical.arbitrary Y = i <;> simp [h]))

def stat (i : Law Y) := start i.w + excess i.p i.w

omit [Nonempty Y] in
theorem full (i : Law Y) : gate i.w (stat i) = 1 := chart i.valid.2.1

theorem correct (i : Law Y) : readout Y (stat i) = i.w := decode (by rw [full]; exact one_pos)

def forecast (i : Y) (r : ℝ) := cutoff Y + (r - start i)*b i

def guess (Y : Type*) [Fintype Y] [Nonempty Y] (r : ℝ) := forecast (readout Y r) r

theorem value (i : Law Y) : guess Y (stat i) = i.p i.w := by
  rw [guess,correct,forecast,stat,add_sub_cancel_left,excess,
    div_mul_cancel₀ _ (bpos _).ne',add_sub_cancel]

def score (y : Y) (r : ℝ) : ℝ := mass Y + ∑ i : Y, gate i r *
  (forecast i r ^ 2 / mass Y - if y = i then 2 * forecast i r else 0)

omit [Nonempty Y] in
theorem continuous (y : Y) : Continuous (score y) := by
  unfold score
  apply continuous_const.add
  apply continuous_finsetSum
  intro i _
  by_cases h : y = i <;> simp [gate,forecast,h] <;> fun_prop

theorem eval_score (y : Y) (r : ℝ) : score y r = mass Y + gate (readout Y r) r *
    (guess Y r ^ 2 / mass Y - if y = readout Y r then 2 * guess Y r else 0) := by
  unfold score
  rw [Fintype.sum_eq_single (readout Y r)]
  · rfl
  intro i hi
  have hg : gate i r = 0 := le_antisymm (le_of_not_gt fun h => hi (decode h).symm) (limits _ _).1
  rw [hg,zero_mul]

theorem nonnegative (y : Y) (r : ℝ) : 0 ≤ score y r := by
  rw [eval_score]
  obtain ⟨hg,hu⟩ := limits (readout Y r) r
  have hm : 0 < mass Y := mass_pos
  split
  · have ha : 0 ≤ guess Y r ^ 2 / mass Y - 2 * guess Y r + mass Y := by
      field_simp; linarith [sq_nonneg (guess Y r - mass Y)]
    linarith [mul_nonneg hg ha,mul_le_mul_of_nonneg_right hu hm.le]
  rw [sub_zero]; positivity

theorem score_risk (i : Law Y) (r : ℝ) : risk score i.p r =
    mass Y ^ 2 + gate (readout Y r) r *
    ((guess Y r - i.p (readout Y r)) ^ 2 - i.p (readout Y r) ^ 2) := by
  simp only [risk,eval_score,mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,
    ← Finset.sum_mul,i.fixed,mul_ite,mul_zero,Fintype.sum_ite_eq']
  field_simp [(mass_pos (Y := Y)).ne']; ring

theorem regret (i : Law Y) (r : ℝ) :
    risk score i.p r - risk score i.p (stat i) =
      gate (readout Y r) r * (guess Y r - i.p (readout Y r)) ^ 2 +
      (1-gate (readout Y r) r) * i.p (readout Y r) ^ 2 +
      (i.p i.w ^ 2 - i.p (readout Y r) ^ 2) := by
  rw [score_risk,score_risk,correct,full,value]; ring

theorem bound (i : Law Y) (r : ℝ) :
    i.p i.w ^ 2 - i.p (readout Y r) ^ 2 ≤ risk score i.p r - risk score i.p (stat i) := by
  obtain ⟨hg,hu⟩ := limits (readout Y r) r
  rw [regret]
  exact le_add_of_nonneg_left (add_nonneg (mul_nonneg hg (sq_nonneg _))
    (mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)))

theorem strict (i : Law Y) (r : ℝ) (hr : r ≠ stat i) : risk score i.p (stat i) < risk score i.p r := by
  rw [← sub_pos]
  by_cases h : readout Y r = i.w
  · have hn : guess Y r ≠ i.p i.w := by
      intro he
      apply hr
      rw [stat,← sub_eq_iff_eq_add',excess,eq_div_iff (bpos _).ne']
      rw [guess,h,forecast] at he; linarith
    rw [regret,h,sub_self,add_zero]
    obtain ⟨hg,hu⟩ := limits i.w r
    rcases hu.eq_or_lt with e|e
    · simpa [e] using sq_pos_of_ne_zero (sub_ne_zero.mpr hn)
    exact add_pos_of_nonneg_of_pos (mul_nonneg hg (sq_nonneg _))
      (mul_pos (sub_pos.mpr e) (pow_pos (i.valid.1 _) _))
  exact lt_of_lt_of_le (sub_pos.mpr ((sq_lt_sq₀ (i.valid.1 _).le (i.valid.1 _).le).mpr
    (i.valid.2.2.1 _ h))) (bound i r)

theorem best (i : Law Y) (r : ℝ) : Best score i.p r ↔ r = stat i := by
  refine ⟨fun hr => by_contra fun hn => (strict i r hn).not_ge (hr _),?_⟩
  rintro rfl v
  by_cases hv : v = stat i
  · rw [hv]
  exact (strict i v hv).le

/-- This test is Borel; identification requires no continuity at unused reports. -/
def accepts (Y : Type*) [Fintype Y] [Nonempty Y] (r : ℝ) :=
  r - start (readout Y r) ∈ band (readout Y r)

def ident (y : Y) (r : ℝ) : ℝ :=
  if accepts Y r then guess Y r / mass Y - if y = readout Y r then 1 else 0
  else 1

theorem measurable_ident (y : Y) : Measurable (ident y) := by
  let : MeasurableSpace Y := ⊤
  have : MeasurableSingletonClass Y := ⟨fun _ => trivial⟩
  have hm : Measurable (readout Y) := measurable_readout
  have ha : MeasurableSet {r | accepts Y r} := by
    have he : {r | accepts Y r} = ⋃ i : Y, (readout Y ⁻¹' {i}) ∩
        ((fun r : ℝ => r - start i) ⁻¹' band i) := by
      ext r; simp [accepts]
    rw [he]
    exact MeasurableSet.iUnion fun i => (hm (measurableSet_singleton i)).inter
      ((opened i).measurableSet.preimage (measurable_id.sub measurable_const))
  have hg : Measurable (guess Y) := measurable_const.add ((measurable_id.sub
    ((measurable_of_countable start).comp hm)).mul ((measurable_of_countable b).comp hm))
  exact Measurable.ite ha ((hg.div_const _).sub (Measurable.ite
    (show MeasurableSet {r | y = readout Y r} by
      rw [show {r | y = readout Y r} = readout Y ⁻¹' {y} by ext; simp [eq_comm]]
      exact hm (measurableSet_singleton y)) measurable_const measurable_const))
    measurable_const

theorem licensed (i : Law Y) : accepts Y (stat i) := by
  rw [accepts,correct,stat,add_sub_cancel_left]
  exact i.valid.2.1

theorem ident_risk (i : Law Y) (r : ℝ) : risk ident i.p r = 0 ↔ r = stat i := by
  by_cases h : accepts Y r
  · have eq : risk ident i.p r = guess Y r - i.p (readout Y r) := by
      simp only [risk,ident,if_pos h,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,i.fixed,
        mul_div_cancel₀ _ (mass_pos (Y := Y)).ne',mul_ite,mul_zero,mul_one,Fintype.sum_ite_eq']
    rw [eq,sub_eq_zero]
    refine ⟨fun he => ?_,fun he => by rw [he,correct,value]⟩
    have hr : r - start (readout Y r) = excess i.p (readout Y r) := by
      rw [excess,eq_div_iff (bpos _).ne',← he,guess,forecast,add_sub_cancel_left]
    unfold accepts at h
    have hw : readout Y r = i.w := by
      rcases i.valid.2.2.2 (readout Y r) with hl|hk
      · rw [← he,guess,forecast] at hl
        exact ((lt_add_of_pos_right _ (mul_pos (pos h) (bpos _))).not_ge hl.le).elim
      · exact unique h (hr.symm ▸ hk)
    rw [hw] at hr
    exact sub_eq_iff_eq_add'.mp hr
  · have he : risk ident i.p r = mass Y := by simp [risk,ident,h,i.fixed]
    have hn : r ≠ stat i := by rintro rfl; exact h (licensed i)
    simp [he,(mass_pos (Y := Y)).ne',hn]

def scalar (Y : Type*) [Fintype Y] [Nonempty Y] :
    ScalarWitness (Law.p (Y := Y)) (fun i => {i.w}) :=
  ⟨stat,score,ident,readout Y,correct,best,ident_risk⟩

/-- Wrong labels have a positive score gap, despite the nonconvex score. -/
theorem calibrated (Y : Type*) [Fintype Y] [Nonempty Y] :
    Calibrated (Law.p (Y := Y)) (fun i => {i.w}) score (readout Y) := by
  intro i
  let S := (Finset.univ.erase i.w : Finset Y)
  let d (j : Y) := i.p i.w ^ 2 - i.p j ^ 2
  have hd (j : S) : 0 < d j := sub_pos.mpr ((sq_lt_sq₀ (i.valid.1 _).le (i.valid.1 _).le).mpr
    (i.valid.2.2.1 j (Finset.mem_erase.mp j.property).1))
  obtain ⟨ε,hε,h⟩ := (finite_range (fun j : S => d j)).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := (0 : ℝ)) (by rintro _ ⟨j,rfl⟩; exact hd j)
  refine ⟨((best i _).mpr rfl).finiteRisk,stat i,ε,hε,fun r hr => ?_⟩
  let j : S := ⟨readout Y r,Finset.mem_erase.mpr ⟨hr,Finset.mem_univ _⟩⟩
  have hk : ε ≤ i.p i.w ^ 2 - i.p (readout Y r) ^ 2 := h _ (mem_range_self j)
  linarith [bound i r]

end Bands
end ConvexReports
