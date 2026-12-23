import TargetReports.Estimation
import ConvexReports.ProbeRisk

/-! # A convex heavy-label probe

The first coordinate is a quantile location. The second is a quadratic
estimate of the error rate at that location. The pointwise score is a
lower estimate of label probability at every optimum, and is exact at an
atom covering the quantile with margin. -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Targets.Gate

abbrev Pair := ℝ × ℝ

variable {Y : Type*} [Fintype Y] {e : Y → ℝ} {D j c : ℝ} {p : Law Y}

def pin (D j y x : ℝ) := D * max (x-y) 0 - j * (x-y)
def cost (D j c y : ℝ) (z : Pair) :=
  c * pin D j y z.1 + max |z.1-y| z.2 + (z.2-1)^2/2

def estimate (y : ℝ) (z : Pair) := 1 - max z.2 0 - |z.1-y|

theorem continuous_estimate (y : ℝ) : Continuous (estimate y) := by unfold estimate; fun_prop

theorem convex (hD : 0 ≤ D) (hc : 0 ≤ c) (j y : ℝ) :
    ConvexOn ℝ Set.univ (cost D j c y) := by
  refine ⟨convex_univ,fun u _ v _ a b ha hb hab => ?_⟩
  obtain ⟨x,h⟩ := u
  obtain ⟨z,r⟩ := v
  have eq : a*x+b*z-y = a*(x-y)+b*(z-y) := by linarith [congrArg (· *y) hab]
  have hs : max (a*x+b*z-y) 0 ≤ a*max (x-y) 0 + b*max (z-y) 0 := by
    rw [eq]; exact max_le (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)) (by positivity)
  have hm : max |a*x+b*z-y| (a*h+b*r) ≤ a*max |x-y| h + b*max |z-y| r := by
    rw [eq]
    exact max_le ((Probe.mix_abs ha hb _ _).trans (add_le_add
      (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hb)))
      (add_le_add (mul_le_mul_of_nonneg_left (le_max_right _ _) ha)
        (mul_le_mul_of_nonneg_left (le_max_right _ _) hb))
  have hq : (a*h+b*r-1)^2 ≤ a*(h-1)^2+b*(r-1)^2 := by
    have hd : a*(h-1)^2+b*(r-1)^2 - (a*h+b*r-1)^2 = a*b*(h-r)^2 := by
      rw [show b=1-a by linarith]; ring
    exact sub_nonneg.mp (hd.symm ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))
  simp only [cost,pin,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left hs (mul_nonneg hc hD),congrArg (· * (c*j)) eq]

theorem base (hj : 0 ≤ j) (hj' : j ≤ D) (hc : 0 ≤ c) (y : ℝ) (z : Pair) :
    0 ≤ cost D j c y z ∧ ‖z‖ ≤ cost D j c y z + (|y|+2) := by
  obtain ⟨x,h⟩ := z
  have hp : 0 ≤ pin D j y x := by
    unfold pin
    rcases le_total 0 (x-y) with h|h
    · rw [max_eq_left h]; exact sub_nonneg.mpr (mul_le_mul_of_nonneg_right hj' h)
    rw [max_eq_right h,mul_zero]; exact sub_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos hj h)
  have ht := mul_nonneg hc hp
  have hk : |x| ≤ |x-y| + |y| := by simpa using abs_sub_le x y 0
  have hm : 0 ≤ max |x-y| h := (abs_nonneg _).trans (le_max_left _ _)
  simp only [cost,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  refine ⟨?_,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith [(abs_le.mp hk).1,(abs_le.mp hk).2,le_max_left |x-y| h,le_max_right |x-y| h,
      abs_nonneg y,sq_nonneg (h-1),sq_nonneg h]

def loss (e : Y → ℝ) (D j c : ℝ) (i : Y) := cost D j c (e i)

def bound (p : Law Y) (e : Y → ℝ) := ∑ i, p.val i * (|e i|+2)

theorem bounded (p : Law Y) (e : Y → ℝ) (hj : 0 ≤ j) (hj' : j ≤ D) (hc : 0 ≤ c) (z : Pair) :
    0 ≤ risk (loss e D j c) p.val z ∧ ‖z‖ ≤ risk (loss e D j c) p.val z + bound p e := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (p.property.1 i) (base hj hj' hc _ z).1,?_⟩
  have hg := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (base hj hj' hc (e i) z).2 (p.property.1 i)
  simpa only [risk,loss,bound,← sum_mul,p.property.2,one_mul,mul_add,sum_add_distrib] using hg

theorem prob (p : Law Y) (i : Y) : p.val i ≤ 1 :=
  (single_le_sum (fun i _ => p.property.1 i) (mem_univ i)).trans_eq p.property.2

/-- The one-sided move `h → 1−p_i` has an explicit quadratic saving. -/
theorem fit (he : Probe.Spaced e) {x h : ℝ} (i : Y) (hi : |x-e i| ≤ 1)
    (hmove : h ≤ 1-p.val i ∨ x = e i)
    (hb : Best (loss e D j c) p.val (x,h)) : h = 1-p.val i := by
  let t := 1-p.val i
  have ht : 0 ≤ t := sub_nonneg.mpr (prob p i)
  have ht' : t ≤ 1 := sub_le_self _ (p.property.1 _)
  have hstep (a : Y) : max |x-e a| t ≤ max |x-e a| h + (if a = i then t-h else 0) := by
    by_cases hai : a = i
    · rw [if_pos hai,hai]
      rcases hmove with hm|hm
      · change h ≤ t at hm
        exact max_le (by linarith [le_max_left |x-e i| h]) (by linarith [le_max_right |x-e i| h])
      rw [hm,sub_self,abs_zero,max_eq_right ht]; linarith [le_max_right (0 : ℝ) h]
    rw [if_neg hai,add_zero]
    have hfar : t ≤ |x-e a| := by
      have ha := abs_sub_le (e a) x (e i)
      rw [abs_sub_comm (e a) x] at ha
      linarith [he a i hai]
    rw [max_eq_left hfar]; exact le_max_left _ _
  let l := loss e D j c
  let r := (t-1)^2/2 - (h-1)^2/2
  have hl (a) : p.val a * l a (x,t) ≤ p.val a * l a (x,h) + p.val a*r +
      (if a=i then p.val a*(t-h) else 0) := by
    have hh := mul_le_mul_of_nonneg_left (hstep a) (p.property.1 a)
    simp only [l,loss,cost,r]
    by_cases ha : a=i <;> simp only [ha,if_true,if_false] at hh ⊢ <;> linarith
  have hg := sum_le_sum (s := univ) fun a _ => hl a
  simp only [sum_add_distrib,← sum_mul,p.property.2,one_mul,Fintype.sum_ite_eq'] at hg
  have hw : 0 ≤ r + p.val i*(t-h) := by
    have hf := (hb (x,t)).trans hg
    change risk l p.val (x,h) ≤ risk l p.val (x,h) + r + _ at hf
    linarith
  unfold r t at hw
  nlinarith [sq_nonneg (h - (1-p.val i))]

theorem under (he : Probe.Spaced e) {z : Pair} (hb : Best (loss e D j c) p.val z) (i : Y) :
    estimate (e i) z ≤ p.val i := by
  obtain ⟨x,h⟩ := z
  change 1 - max h 0 - |x-e i| ≤ _
  by_contra! hn
  have hf := fit he i (by linarith [p.property.1 i,le_max_right h (0 : ℝ)] : |x-e i| ≤ 1)
    (.inl (by linarith [abs_nonneg (x-e i),le_max_left h (0 : ℝ)])) hb
  linarith [abs_nonneg (x-e i),le_max_left h (0 : ℝ)]

end ConvexReports.Targets.Gate
