import Pure.ObjectiveStrip
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! A linear weight in the fundamental theorem kills the far endpoint.
Release one anchored coordinate at a time on the same full-dimensional box,
then use the point cap to sum the patch integrals. -/
namespace ObjectiveTransport.Triple.CPZProof
open MeasureTheory Set
noncomputable section
open HL
open scoped ContDiff Classical
namespace Sampling
private abbrev V (m : ℕ) := Fin m → ℝ
variable {m : ℕ}

private theorem sample_axis {f g : ℝ → ℝ} {w : ℝ} (a : ℝ) (hw : 0 < w)
    (hf : Continuous f) (hg : Continuous g) (hd : ∀ t, HasDerivAt f (g t / w) t) :
    f a ^ 2 * w ≤ 2 * ((∫ t in Icc a (a+w), f t ^ 2) + (∫ t in Icc a (a+w), g t ^ 2)) := by
  let D := fun t => f t ^ 2 + (t - (a+w)) * (2 * f t * (g t / w))
  have hD : Continuous D := by unfold D; fun_prop
  have hder : ∀ t, HasDerivAt (fun s => (s - (a+w)) * f s ^ 2) (D t) t := by
    intro t
    simpa [D, Pi.mul_def, Pi.pow_apply] using
      ((hasDerivAt_id' t).sub_const (a+w)).mul ((hd t).pow 2)
  have ha : a ≤ a+w := by linarith
  calc
    _ = ∫ t in Icc a (a+w), D t := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hder t)
          (hD.intervalIntegrable _ _)]
      ring
    _ ≤ ∫ t in Icc a (a+w), 2 * (f t ^ 2 + g t ^ 2) := by
      refine setIntegral_mono_on hD.integrableOn_Icc
        (continuous_const.mul ((hf.pow 2).add (hg.pow 2))).integrableOn_Icc measurableSet_Icc ?_
      intro t ht
      have hr : |(t - (a+w)) / w| ≤ 1 := by
        rw [abs_div, abs_of_pos hw, div_le_iff₀ hw, one_mul, abs_le]
        constructor <;> linarith [ht.1, ht.2]
      have hs : ((t - (a+w)) / w * g t) ^ 2 ≤ g t ^ 2 := by
        rw [sq_le_sq, abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) hr
      unfold D
      rw [show (t - (a+w)) * (2 * f t * (g t / w)) = 2 * f t * ((t - (a+w)) / w * g t) by ring]
      linarith only [hs, sq_nonneg (f t - (t - (a+w)) / w * g t), sq_nonneg (g t)]
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      exact integral_add (hf.pow 2).integrableOn_Icc (hg.pow 2).integrableOn_Icc

def patch (q : Flag m) (W : V m) (w : ℝ) := Icc q.x (q.x+W) ×ˢ Icc q.y (q.y+w)

private def mass (q : Flag m) (W : V m) (w : ℝ) (f : V m → ℝ → ℝ) :=
  ∫ z in patch q W w, f z.1 z.2 ^ 2

private theorem sample_slice {f g : V m → ℝ → ℝ} {w : ℝ} (q : Flag m) (W : V m) (hw : 0 < w)
    (hf : Continuous (Function.uncurry f)) (hg : Continuous (Function.uncurry g))
    (hd : ∀ x y, HasDerivAt (f x) (g x y / w) y) :
    (∫ x in Icc q.x (q.x+W), f x q.y ^ 2) * w ≤ 2 * (mass q W w f + mass q W w g) := by
  let μ := (volume : Measure (V m)).restrict (Icc q.x (q.x+W))
  let ν := (volume : Measure ℝ).restrict (Icc q.y (q.y+w))
  have aux (H : V m → ℝ → ℝ) (hc : Continuous (Function.uncurry H)) :
      Integrable (fun z : V m × ℝ => H z.1 z.2 ^ 2) (μ.prod ν) := by
    unfold μ ν
    rw [Measure.prod_restrict]
    exact (hc.pow 2).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi := aux f hf
  have hj := aux g hg
  have eq (H : V m → ℝ → ℝ) (hc : Continuous (Function.uncurry H)) :
      mass q W w H = ∫ x, ∫ y, H x y ^ 2 ∂ν ∂μ := by
    rw [← integral_prod _ (aux H hc)]
    unfold μ ν mass patch
    rw [Measure.prod_restrict, Measure.volume_eq_prod (V m) ℝ]
  rw [eq f hf, eq g hg, ← integral_add hi.integral_prod_left hj.integral_prod_left,
    ← integral_const_mul, ← integral_mul_const]
  have h : Continuous (fun x => f x q.y) := hf.comp (Continuous.prodMk_left q.y)
  refine integral_mono ((h.pow 2).integrableOn_Icc.mul_const w)
    ((hi.integral_prod_left.add hj.integral_prod_left).const_mul 2) ?_
  exact fun x => sample_axis q.y hw (hf.comp (Continuous.prodMk_right x))
    (hg.comp (Continuous.prodMk_right x)) (hd x)

private theorem mass_sum {S : Finset (Flag m)} {w P : ℝ} (Q : Flag m → Flag m) (W : V m)
    (hu : ∀ q ∈ S, (Q q).unit) (sw : ∀ i, W i ≤ 1) (hw' : w ≤ 1)
    (hp : ∀ z, ((S.filter fun q => z ∈ patch (Q q) W w).card : ℝ) ≤ P)
    (f : V m → ℝ → ℝ) (hf : Continuous (Function.uncurry f))
    (hs : ∀ x y, (∀ i, |x i| ≤ 2) → 6 ≤ |y| → f x y = 0) :
    ∑ q ∈ S, mass (Q q) W w f ≤ P * ∫ x in Icc (fun _ : Fin m => (-2 : ℝ)) (fun _ => 2), ∫ y : ℝ, f x y ^ 2 := by
  classical
  let B := Icc (fun _ : Fin m => (-2 : ℝ)) (fun _ => 2) ×ˢ Icc (-6 : ℝ) 6
  let H := fun z : V m × ℝ => f z.1 z.2 ^ 2
  have hi : IntegrableOn H B := (hf.pow 2).continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)
  have hm (q : Flag m) : MeasurableSet (patch (Q q) W w) := measurableSet_Icc.prod measurableSet_Icc
  have hiq (q : Flag m) (_ : q ∈ S) : Integrable ((patch (Q q) W w).indicator H) (volume.restrict B) :=
    hi.indicator (hm q)
  have hsub (q : Flag m) (hq : q ∈ S) : patch (Q q) W w ⊆ B := by
    intro z hz
    obtain ⟨hx, hy, _⟩ := hu q hq
    rw [abs_le] at hy
    obtain ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := hz
    refine ⟨⟨fun i => ?_,fun i => ?_⟩,by constructor <;> linarith⟩
    · exact (show -2 ≤ (Q q).x i by linarith [abs_le.mp (hx i)]).trans (h₁ i)
    · exact (h₂ i).trans (show (Q q).x i+W i ≤ 2 by linarith [abs_le.mp (hx i),sw i])
  calc
    _ = ∫ z in B, ∑ q ∈ S, (patch (Q q) W w).indicator H z := by
      rw [integral_finsetSum S hiq]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [setIntegral_indicator (hm q), inter_eq_self_of_subset_right (hsub q hq)]
      rfl
    _ ≤ ∫ z in B, P * H z := by
      refine integral_mono (integrable_finsetSum S hiq) (hi.const_mul P) ?_
      intro z
      simp only [Set.indicator, ← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hp z) (sq_nonneg _)
    _ = _ := by
      rw [integral_const_mul]
      congr 1
      have hi' : IntegrableOn H B ((volume : Measure (V m)).prod volume) := hi
      unfold B at hi' ⊢
      rw [Measure.volume_eq_prod (V m) ℝ, setIntegral_prod H hi']
      refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro y hy
      have hy' : 6 ≤ |y| := le_of_not_gt fun h => hy (abs_le.mp h.le)
      simp [H, hs x y (fun i => abs_le.mpr ⟨hx.1 i,hx.2 i⟩) hy']

/-- Release a single coordinate. Fubini turns the anchored integral into
exactly the width times the endpoint value in that coordinate. -/
private theorem release {W : V m} (hw : ∀ i, 0 < W i) (a : V m) (i : Fin m)
    (g k : V m → ℝ) (hg : Continuous g) (hk : Continuous k)
    (hd : ∀ x t, HasDerivAt (fun u => g (Function.update x i u))
      (k (Function.update x i t)/W i) t) :
    (∫ x in Icc a (a+W), g (Function.update x i (a i)) ^2) ≤
      2*((∫ x in Icc a (a+W), g x ^2) + (∫ x in Icc a (a+W), k x ^2)) := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ n =>
    let e : ℝ × V n ≃ᵐ V (n+1) := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
    have hem : MeasurePreserving e :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) i).symm _
    let s := Icc a (a+W)
    let l := Icc (a i) (a i+W i)
    let r := Icc (a ∘ i.succAbove) ((a+W) ∘ i.succAbove)
    have he : e ⁻¹' s = l ×ˢ r :=
      ((Fin.insertNthOrderIso (fun _ => ℝ) i).preimage_Icc _ _).trans (Icc_prod_eq _ _)
    let μ := (volume.restrict l).prod (volume.restrict r)
    have it (F : V (n+1) → ℝ) (hc : Continuous F) : Integrable (fun z => F (e z)^2) μ := by
      have h : IntegrableOn (fun x => F x ^2) s := (hc.pow 2).integrableOn_Icc
      rw [← hem.integrableOn_comp_preimage e.measurableEmbedding, he, Measure.volume_eq_prod] at h
      unfold μ; rw [Measure.prod_restrict]; exact h
    let G := fun x => g (Function.update x i (a i))
    have hG : Continuous G := hg.comp (by fun_prop)
    have eq (F : V (n+1) → ℝ) (hc : Continuous F) :
        (∫ x in s, F x ^2) = ∫ y in r, ∫ t in l, F (e (t,y)) ^2 := by
      rw [← hem.map_eq, setIntegral_map_equiv, he, Measure.volume_eq_prod,
        ← Measure.prod_restrict, integral_prod_symm _ (it F hc)]
    change (∫ x in s, G x ^2) ≤ 2*((∫ x in s, g x ^2) + (∫ x in s, k x ^2))
    rw [eq G hG, eq g hg, eq k hk, ← integral_add (it g hg).integral_prod_right
      (it k hk).integral_prod_right, ← integral_const_mul]
    refine integral_mono (it G hG).integral_prod_right
      (((it g hg).integral_prod_right.add (it k hk).integral_prod_right).const_mul 2) (fun y => ?_)
    let z := e (0,y)
    have ev (t u : ℝ) : Function.update (e (t,y)) i u = e (u,y) := by
      ext j
      revert j
      rw [i.forall_iff_succAbove]
      simp [e,MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, i.succAbove_ne]
    have eu (t : ℝ) : Function.update z i t = e (t,y) := ev 0 t
    have ee : Continuous (fun t => e (t,y)) := by
      simp_rw [← eu]; fun_prop
    have hd' := hd z
    simp_rw [eu] at hd'
    change (∫ t in l, g (Function.update (e (t,y)) i (a i)) ^2) ≤ _
    simp_rw [ev]
    rw [setIntegral_const, smul_eq_mul, mul_comm, show volume.real l = W i by
      unfold l; rw [Real.volume_real_Icc, add_sub_cancel_left, max_eq_left (hw i).le]]
    exact sample_axis (a i) (hw i) (hg.comp ee) (hk.comp ee) hd'

private def pin (s : Finset (Fin m)) (a x : V m) : V m := fun i => if i ∈ s then a i else x i

private lemma pinCont (s : Finset (Fin m)) (a : V m) : Continuous (pin s a) := by
  apply continuous_pi; intro i; unfold pin
  split <;> fun_prop

def fieldAt (L : Flag m → Flag m) (f : ℝ → ℝ) (w : ℝ) (d : Flag m → ℝ) (S : Finset (Flag m))
    (x : V m) (y : ℝ) := ∑ p ∈ S, d p * f ((y-line (L p) x)/w)

private def coef (L : Flag m → Flag m) (W : V m) (w : ℝ) (d : Flag m → ℝ) (i : Fin m) (p : Flag m) :=
  d p * (-(L p).c i / m * W i / w)

private lemma along (s : Finset (Fin m)) {i : Fin m} (hi : i ∉ s) (a x : V m) (u : ℝ) :
    pin s a (Function.update x i u) = Function.update (pin s a x) i u := by
  ext j; by_cases h : j = i <;> simp [pin,h,hi]

private theorem field_coord {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (L : Flag m → Flag m) (S : Finset (Flag m)) (W : V m) (hw : ∀ i, 0 < W i) (w : ℝ) (d : Flag m → ℝ) (i : Fin m) (x : V m) (y t : ℝ) :
    HasDerivAt (fun u => fieldAt L f w d S (Function.update x i u) y)
      (fieldAt L (deriv f) w (coef L W w d i) S (Function.update x i t) y / W i) t := by
  unfold fieldAt; rw [Finset.sum_div]
  refine HasDerivAt.fun_sum (A := fun p u => d p * f ((y-line (L p) (Function.update x i u))/w)) (fun p _ => ?_)
  have hl : HasDerivAt (fun u => line (L p) (Function.update x i u)) ((L p).c i/m) t := by
    unfold line pairing
    apply HasDerivAt.const_add
    apply HasDerivAt.div_const
    have hs : (∑ j, if j = i then (L p).c i else 0) = (L p).c i := by simp
    refine hs ▸ ?_
    refine HasDerivAt.fun_sum (A := fun j u => (L p).c j * (Function.update x i u - (L p).x) j) (fun j _ => ?_)
    by_cases hj : j = i
    · subst j; simpa using (((hasDerivAt_id' t).sub_const ((L p).x i)).const_mul ((L p).c i))
    · simp only [Pi.sub_apply,Function.update_of_ne hj, if_neg hj]; exact hasDerivAt_const ..
  have hc := (hl.const_sub y).div_const w
  have h := ((hf _).hasDerivAt.comp t hc).const_mul (d p)
  unfold coef; have := (hw i).ne'
  convert h using 1 <;> first | rfl | field_simp

private theorem field_y {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (L : Flag m → Flag m) (S : Finset (Flag m)) (w : ℝ) (d : Flag m → ℝ) (x : V m) (y : ℝ) :
    HasDerivAt (fieldAt L f w d S x) (fieldAt L (deriv f) w d S x y / w) y := by
  unfold fieldAt; rw [Finset.sum_div]
  refine HasDerivAt.fun_sum (A := fun p t => d p * f ((t-line (L p) x)/w)) (fun p _ => ?_)
  have hl := ((hasDerivAt_id' y).sub_const (line (L p) x)).div_const w
  have hd := ((hf _).hasDerivAt.comp y hl).const_mul (d p)
  convert hd using 1 <;> first | rfl | ring

private lemma vanishes {f : ℝ → ℝ} (hz : ∀ t, 1 ≤ |t| → f t = 0) (j : ℕ) (t : ℝ)
    (ht : 1 < |t|) : iteratedDeriv j f t = 0 := by
  induction j generalizing t with
  | zero => simpa using hz t ht.le
  | succ j ih =>
    have h : iteratedDeriv j f =ᶠ[nhds t] (fun _ => 0) := by
      filter_upwards [(isOpen_lt (continuous_const (y := (1:ℝ))) continuous_abs).mem_nhds ht]
        with x hx using ih x hx
    rw [iteratedDeriv_succ,h.deriv_eq]; simp

private def cost (Q : Flag m → Flag m) (W : V m) (S : Finset (Flag m)) (w : ℝ) (s : Finset (Fin m))
    (F : V m → ℝ → ℝ) :=
  (∑ q ∈ S, ∫ x in Icc (Q q).x ((Q q).x+W), F (pin s (Q q).x x) (Q q).y ^2)*w

theorem anisotropic [NeZero m] (S B : Finset (Flag m)) (Q L : Flag m → Flag m) (W : V m) (w P E : ℝ)
    (hu : ∀ p ∈ B, (L p).unit) (hq : ∀ q ∈ S, (Q q).unit) (hw : 0 < w) (sw : w ≤ 1)
    (hW : ∀ i, 0 < W i) (sW : ∀ i, W i ≤ 1)
    (hc : ∀ p ∈ B, ∀ i, |(L p).c i| * W i ≤ m*w)
    (hp : ∀ z, ((S.filter fun q => z ∈ patch (Q q) W w).card : ℝ) ≤ P)
    (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (hz : ∀ x, 1 ≤ |x| → f x = 0)
    (he : ∀ j : ℕ, j ≤ m+1 → ∀ d : Flag m → ℝ, (∀ p ∈ B, |d p| ≤ 1) →
      (∫ x in Icc (fun _ : Fin m => (-2:ℝ)) (fun _ => 2), ∫ y : ℝ,
        (fieldAt L (iteratedDeriv j f) w d B x y)^2) ≤ E) (c : Flag m → ℝ) (hc₀ : ∀ p ∈ B, |c p| ≤ 1) :
    (∑ q ∈ S, (fieldAt L f w c B (Q q).x (Q q).y)^2)*(∏ i, W i)*w ≤ 4^(m+1)*P*E := by
  let F := fun j d => fieldAt L (iteratedDeriv j f) w d B
  have diff (j : ℕ) := hf.differentiable_iteratedDeriv j (by exact_mod_cast ENat.natCast_lt_top j)
  have cont (j : ℕ) (d) : Continuous (Function.uncurry (F j d)) := by
    refine continuous_finsetSum B fun p _ => ?_
    exact atomCont (diff j).continuous w (fun _ => d p) (L p)
  have np : 0 ≤ P := (Nat.cast_nonneg _).trans (hp (0,0))
  have mass_bound (j : ℕ) (hj : j ≤ m+1) (d) (hd : ∀ p ∈ B, |d p| ≤ 1) :
      ∑ q ∈ S, mass (Q q) W w (F j d) ≤ P * E := by
    refine (mass_sum Q W hq sW sw hp _ (cont j d) ?_).trans
      (mul_le_mul_of_nonneg_left (he j hj d hd) np)
    intro x y hx hy
    apply Finset.sum_eq_zero
    intro p h
    obtain ⟨px,py,pc⟩ := hu p h
    have hl : |line (L p) x| ≤ 4 := by
      refine (abs_add_le ..).trans ?_
      have hh : ∀ i, |(x - (L p).x) i| ≤ 3 := fun i =>
        (abs_sub ..).trans (by linarith [hx i,px i])
      linarith [pairing_le pc hh]
    rw [vanishes hz j _ (by rw [abs_div,abs_of_pos hw,lt_div_iff₀ hw];
                             linarith [abs_sub_abs_le_abs_sub y (line (L p) x)]),mul_zero]
  have main (s : Finset (Fin m)) (j : ℕ) (hj : j+s.card ≤ m) (d : Flag m → ℝ)
      (hd : ∀ p ∈ B, |d p| ≤ 1) : cost Q W S w s (F j d) ≤ 4^(s.card+1)*P*E := by
    induction s using Finset.induction_on generalizing j d with
    | empty =>
      simp only [Finset.card_empty,add_zero] at hj
      have hy (q : Flag m) :
          (∫ x in Icc (Q q).x ((Q q).x+W), F j d x (Q q).y ^2) * w ≤
            2*(mass (Q q) W w (F j d) + mass (Q q) W w (F (j+1) d)) := by
        refine sample_slice (Q q) W hw (cont j d) (cont (j+1) d) ?_
        intro x y
        unfold F; rw [iteratedDeriv_succ]; exact field_y (diff j) L B w d x y
      have h := Finset.sum_le_sum (s := S) (fun q _ => hy q)
      rw [← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_add_distrib] at h
      have ep (a x : V m) : pin ∅ a x = x := by ext; simp [pin]
      simp only [cost,ep,Finset.card_empty,pow_one,zero_add]
      linarith only [h,mass_bound j (by omega) d hd, mass_bound (j+1) (by omega) d hd]
    | @insert i s hi ih =>
      rw [Finset.card_insert_of_notMem hi] at hj ⊢
      have hd' : ∀ p ∈ B, |coef L W w d i p| ≤ 1 := by
        intro p h
        have hmi : 0 < (m:ℝ) := Nat.cast_pos.mpr (NeZero.pos m)
        rw [coef,abs_mul,abs_div,abs_mul,abs_div,abs_neg,abs_of_pos hmi,abs_of_pos (hW i),abs_of_pos hw]
        refine mul_le_one₀ (hd p h) (by have := hW i; positivity) ((div_le_one hw).mpr ?_)
        rw [div_mul_eq_mul_div,div_le_iff₀ hmi,mul_comm w]; exact hc p h i
      have step : cost Q W S w (insert i s) (F j d) ≤
          2 * (cost Q W S w s (F j d) + cost Q W S w s (F (j+1) (coef L W w d i))) := by
        unfold cost
        rw [← add_mul,← mul_assoc, ← Finset.sum_add_distrib, Finset.mul_sum]
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum (fun q _ => ?_)) hw.le
        have hc (j : ℕ) (d) : Continuous (fun x => F j d (pin s (Q q).x x) (Q q).y) :=
          (cont j d).comp ((pinCont s (Q q).x).prodMk continuous_const)
        have pinEq (x : V m) : pin (insert i s) (Q q).x x = pin s (Q q).x (Function.update x i ((Q q).x i)) := by
          ext l; by_cases h : l = i <;> simp [pin,h,hi]
        simp_rw [pinEq]
        refine release hW (Q q).x i _ _ (hc j d) (hc (j+1) (coef L W w d i)) ?_
        intro x t
        simp_rw [along s hi]
        unfold F; rw [iteratedDeriv_succ]
        exact field_coord (diff j) L B W hW w d i (pin s (Q q).x x) (Q q).y t
      rw [pow_succ (4:ℝ) (s.card+1)]
      linarith only [step,ih j (by omega) d hd, ih (j+1) (by omega) (coef L W w d i) hd']
  have h := main Finset.univ 0 (by simp) c hc₀
  have vol (a : V m) : volume.real (Icc a (a+W)) = ∏ i, W i := by
    rw [measureReal_def,Real.volume_Icc_pi_toReal (by intro i; simp [(hW i).le])]
    simp
  have up (a x : V m) : pin Finset.univ a x = a := by ext; simp [pin]
  simp only [cost,up,F,iteratedDeriv_zero,setIntegral_const,
    vol,smul_eq_mul,← Finset.mul_sum,Finset.card_univ,Fintype.card_fin] at h
  convert h using 1; ring

end Sampling
open Sampling

theorem sampling {m : ℕ} [NeZero m] : ∃ K : ℝ, 0 < K ∧
    ∀ (S B : Finset (Flag m)) (w P E : ℝ), (∀ q ∈ S, q.unit) → (∀ p ∈ B, p.unit) → 0 < w → w ≤ 1 →
    (∀ p : Flag m, (count S w (4*w) 4 p : ℝ) ≤ P) → ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f →
    (∀ x, 1 ≤ |x| → f x = 0) → (∀ j : ℕ, j ≤ m+1 → ∀ d : Flag m → ℝ, (∀ p ∈ B, |d p| ≤ 1) →
      (∫ x in Icc (fun _ : Fin m => (-2:ℝ)) (fun _ => 2), ∫ y : ℝ,
        (field (iteratedDeriv j f) w d B x y)^2) ≤ E) →
    ∀ c : Flag m → ℝ, (∀ p ∈ B, |c p| ≤ 1) →
    (∑ q ∈ S, (field f w c B q.x q.y)^2)*w^(m+1) ≤ K*P*E := by
  refine ⟨4^(m+1), by positivity, ?_⟩
  intro S B w P E hu hb hw sw hp f hf hz he c hc
  rw [pow_succ,← mul_assoc]
  have h := anisotropic S B id id (fun _ => w) w P E hb hu hw sw (fun _ => hw) (fun _ => sw)
    (by
      intro p h i
      have hm : (1:ℝ) ≤ m := by exact_mod_cast NeZero.pos m
      exact mul_le_mul_of_nonneg_right (((hb p h).2.2 i).trans hm) hw.le)
    (by
      intro z
      apply le_trans _ (hp ⟨z.1,z.2,0⟩); apply Nat.cast_le.mpr; apply Finset.card_le_card
      intro q hq; obtain ⟨hq,⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ := Finset.mem_filter.mp hq
      refine Finset.mem_filter.mpr ⟨hq,?_⟩
      simp only [box,offset,pairing,Pi.zero_apply,zero_mul,Finset.sum_const_zero,zero_div,sub_zero,abs_le]
      simp only [id_eq] at h₁ h₂ h₃ h₄
      refine ⟨fun i => ?_,by constructor <;> linarith,fun i => ?_⟩
      · constructor <;> linarith [h₁ i,show z.1 i ≤ q.x i+w from h₂ i]
      · constructor <;> linarith [abs_le.mp ((hu q hq).2.2 i)]) f hf hz he c hc
  simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,fieldAt,id_eq,field,atom] using h

#print axioms sampling
end
end ObjectiveTransport.Triple.CPZProof
