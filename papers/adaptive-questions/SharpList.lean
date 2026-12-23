import FixedList
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Sharp two-call fixed-list minimax theorem. Work in Recovery's dimensionless
arc parameter r; the quartic uses u = h*k*r. -/
noncomputable section
namespace Recovery
open Real Finset

variable {P : Params} {r t x y : ℝ}

def diagCost (P : Params) (r : ℝ) := both (hi P r) (lo P r) (hi P r) (lo P r)

def Stationary (P : Params) (r : ℝ) := P.k < r ∧ r^2 * hi P r + lo P r = 1

lemma stationary_exists (P : Params) : ∃ r, Stationary P r := by
  let f := fun t => t^2 * hi P t + lo P t
  have a : f P.k < 1 := by
    dsimp [f]; rw [(basic P).1,(basic P).2]; linarith [P.active]
  have h := (opt_spec P).1.le
  have b : 1 ≤ f (opt P) := by
    have v : 1 ≤ opt P ^ 2 := by nlinarith [P.hk.trans h]
    dsimp [f]
    linarith only [arc_total h,(opt_spec P).2,
      mul_nonneg (sub_nonneg.mpr v) (sub_nonneg.mpr (le_hi h))]
  have cont : ContinuousOn f (Set.Icc P.k (opt P)) := by
    intro t ht
    have hn := ((kp P).trans_le ht.1).ne'
    apply ContinuousAt.continuousWithinAt
    unfold f hi lo; fun_prop
  obtain ⟨r,hr,e⟩ := intermediate_value_Icc h cont (show 1 ∈ Set.Icc _ _ from ⟨a.le,b⟩)
  exact ⟨r,lt_of_le_of_ne hr.1 (fun eq => a.ne (eq ▸ e : f P.k = 1)),e⟩

lemma Stationary.info (h : Stationary P r) : hi P r + lo P r < 1 := by
  have a : 1 < r^2 := by nlinarith [P.hk.trans_lt h.1]
  linarith only [h.2, mul_pos (sub_pos.mpr a) ((pp P).trans_le (le_hi h.1.le))]

/-- Difference of diagonal costs at a stationary point splits into two
nonnegative squares with explicit multipliers. -/
lemma Stationary.strict (h : Stationary P r) (ht : P.k ≤ t) (ne : t ≠ r) :
    diagCost P r < diagCost P t := by
  have hr := (kp P).trans h.1
  have tp := (kp P).trans_le ht
  have tr := one_le_mul_of_one_le_of_one_le (P.hk.trans ht) (P.hk.trans h.1.le)
  let C := P.h * P.k
  have cp : 0 < C := mul_pos P.hh (kp P)
  have a : hi P t = hi P r + C*(t-r) := by unfold hi C; ring
  have b : lo P t = lo P r - C*(t-r)/(t*r) := by unfold lo C; field_simp; ring
  have e : diagCost P t - diagCost P r =
      2*C*hi P r*(t-r)^2/t + (C*(t-r)/(t*r))^2*((t*r)^2-1) := by
    unfold diagCost both
    rw [a,b,show lo P r = 1-r^2*hi P r by linarith only [h.2]]
    field_simp; ring
  have z := (pp P).trans_le (le_hi h.1.le)
  have nz := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  apply sub_pos.mp
  rw [e]
  exact add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg (sq_nonneg _) (by nlinarith only [tr]))

lemma Stationary.unique (h : Stationary P r) (g : Stationary P t) : r = t := by
  by_contra n
  exact (h.strict g.1.le (Ne.symm n)).not_ge (g.strict h.1.le n).le

/-- At fixed product, the excess over the geometric mean factors through
x+y−2t. Split the two products so every denominator clears locally. -/
private lemma prod_gap (a c : ℝ) (e : t^2 = x*y) :
    (a+c*x)*(a+c*y) - (a+c*t)^2 = a*c*(x+y-2*t) := by
  linarith only [congrArg (c^2 * ·) e]

lemma geom (hx : P.k ≤ x) (hy : P.k ≤ y) (ht : P.k ≤ t) (e : t^2 = x*y) :
    diagCost P t ≤ both (hi P x) (lo P x) (hi P y) (lo P y) := by
  have xp := (kp P).trans_le hx
  have yp := (kp P).trans_le hy
  have tp := (kp P).trans_le ht
  let C := P.h * P.k
  let a := P.p - P.h * P.k^2
  let b := 1-P.p+P.h
  have cp : 0 < C := mul_pos P.hh (kp P)
  have ap : 0 < a := by unfold a; linarith [P.noise,P.hh]
  have bp : 0 < b := by unfold b; linarith [half P,P.hh]
  have g : 0 ≤ x+y-2*t := by
    apply le_of_mul_le_mul_left _ xp
    linarith only [e,sq_nonneg (x-t)]
  have he : hi P x * hi P y - hi P t ^ 2 = a*C*(x+y-2*t) := by
    have w (v : ℝ) : hi P v = a+C*v := by unfold hi a C; ring
    rw [w,w,w,prod_gap a C e]
  have le : (1-lo P x)*(1-lo P y) - (1-lo P t)^2 = -b*C*(x+y-2*t)/(x*y) := by
    have w (v : ℝ) (hv : 0 < v) : 1-lo P v = (b*v-C)/v := by
      unfold lo b C; field_simp; ring
    rw [w x xp,w y yp,w t tp,div_pow,e,div_mul_div_comm,← sub_div]
    congr 1
    linarith only [congrArg (b^2 * ·) e]
  unfold diagCost both
  linarith only [he,le,mul_nonneg (mul_pos ap cp).le g,
    div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr bp.le) cp.le) g) (mul_pos xp yp).le]

lemma Stationary.arc (h : Stationary P r) : ArcBound P (diagCost P r) := by
  intro x y hx hy
  have t : P.k ≤ √(x*y) := by
    rw [Real.le_sqrt (kp P).le (mul_pos ((kp P).trans_le hx) ((kp P).trans_le hy)).le,sq]
    exact mul_le_mul hx hy (kp P).le ((kp P).trans_le hx).le
  refine le_trans ?_ (geom hx hy t (Real.sq_sqrt (mul_pos ((kp P).trans_le hx) ((kp P).trans_le hy)).le))
  rcases eq_or_ne (√(x*y)) r with e|n
  · rw [e]
  exact (h.strict t n).le

variable {Q : Type} {E : Q → Experiment P}

/-- Draw a fair coin once. Repeat l and report OR, or repeat r and report AND. -/
def repeatPair (l r : Q) : Strategy Q where
  n := 2
  w _ := 1/2
  nonneg _ := by norm_num
  total := by norm_num [Fin.sum_univ_two]
  t i :=
    let m : Leaf := ⟨0,1,by norm_num,by norm_num,by norm_num⟩
    let p : Leaf := ⟨1,0,by norm_num,by norm_num,by norm_num⟩
    if i = 0 then ⟨l,⟨l,m,p⟩,⟨l,p,p⟩⟩ else ⟨r,⟨r,m,m⟩,⟨r,m,p⟩⟩

lemma repeat_upper (F : Laws E) (l r : Q) {A B : ℝ} (hs : A + B < 1)
    (hl : (E l).a = B ∧ (E l).b = A) (hr : (E r).a = A ∧ (E r).b = B) :
    FixedGuarantee F (repeatPair l r) (both A B A B / 2) := by
  have m (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ A) (hb : 0 ≤ b ∧ b ≤ B) :
      (a*a+b+b-b*b)/2 ≤ both A B A B / 2 := by
    have i := mul_le_mul ha.2 ha.2 ha.1 (ha.1.trans ha.2)
    have j := mul_nonneg (sub_nonneg.mpr hb.2) (show 0 ≤ 2-B-b by linarith [hb.2,ha.1,ha.2])
    unfold both; linarith
  have al : (E l).a+(E l).b < 1 := by linarith [hl.1,hl.2]
  have ar : (E r).a+(E r).b < 1 := by linarith [hr.1,hr.2]
  refine ⟨fun i => by simp only [repeatPair]; split <;> rfl,?_,?_⟩
  · intro z hz
    have a := F.am z hz r ar
    have b := F.am z hz l al
    rw [hr.1] at a; rw [hl.1] at b
    dsimp only [repeatPair]
    erw [Fin.sum_univ_two]
    norm_num [minus,neg,mix]
    linarith only [m _ _ a b]
  · intro z hz
    have a := F.ap z hz l al
    have b := F.ap z hz r ar
    rw [hl.2] at a; rw [hr.2] at b
    dsimp only [repeatPair]
    erw [Fin.sum_univ_two]
    norm_num [plus,pos,mix]
    linarith only [m _ _ a b]

theorem Stationary.minimax (h : Stationary P r) (F : Laws E) (rich : Rich E) :
    sInf (fixed F) = diagCost P r / 2 := by
  have attain (ε : ℝ) (hε : 0 < ε) : ∃ z ∈ fixed F, z < diagCost P r / 2 + ε := by
    have hn := ((kp P).trans h.1).ne'
    have cont : ContinuousAt (fun x => diagCost P x / 2) r := by
      unfold diagCost both hi lo; fun_prop
    obtain ⟨δ,hd,close⟩ := Metric.continuousAt_iff.mp cont ε hε
    obtain ⟨v,l,q,_,hs,hl,hq,hc⟩ := rich.2 r h.1 h.info δ hd
    refine ⟨diagCost P v / 2,⟨_,repeat_upper F l q hs hl hq⟩,?_⟩
    have g := close (x := v) (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at g
    linarith [(abs_lt.mp g).2]
  obtain ⟨t,ht,_⟩ := attain 1 zero_lt_one
  refine le_antisymm ?_ (le_csInf ⟨t,ht⟩ (h.arc.bound F))
  by_contra! lt
  obtain ⟨z,hz,e⟩ := attain _ (sub_pos.mpr lt)
  linarith [csInf_le ⟨_,h.arc.bound F⟩ hz]

open MeasureTheory

/-- The endpoint lower bound also holds for any private seed distribution.
The seed may include the random bits used to decode the two replies. -/
theorem Stationary.seed_lower (h : Stationary P r) (E : Q → Experiment P)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (T : Ω → Tree Q) (same : ∀ i, (T i).zero.query = (T i).one.query)
    (hm : Integrable (fun i => minus (fun q => (E q).a) (T i)) μ)
    (hp : Integrable (fun i => plus (fun q => (E q).b) (T i)) μ) :
    diagCost P r ≤ (∫ i, minus (fun q => (E q).a) (T i) ∂μ) +
                   (∫ i, plus (fun q => (E q).b) (T i) ∂μ) := by
  have l := integral_mono (integrable_const (diagCost P r)) (hm.add hp)
    (fun i => h.arc.lower E (T i) (same i))
  rw [integral_const,probReal_univ,one_smul] at l
  exact l.trans_eq (integral_add hm hp)
end Recovery
#print axioms Recovery.Stationary.minimax
#print axioms Recovery.Stationary.seed_lower
