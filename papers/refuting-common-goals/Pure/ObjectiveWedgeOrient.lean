import Pure.ObjectiveSimplexUpper
import Pure.ObjectiveSlice
import Pure.ObjectiveShells
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Orient the through-plane first, then the residual within it. The
through-plane normal can vanish: in that case the horizontal chart is flat. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Simplex Finset Real Filter Topology
noncomputable section
private abbrev Axes := Fin 3 × Equiv.Perm (Fin 2)
private def hor (a : Axes) (i : Fin 2) := a.1.succAbove (a.2 i)
private def liftPoint (a : Axes) (p : Vec 3) (s : Vec 2) : F :=
  ⟨fun i => p (hor a i),p a.1/2,s⟩

private theorem split_dot (a : Axes) (u p q : Vec 3) (s t : Vec 2) :
    Simplex.dot u (q-p) = 2*u a.1*offset (liftPoint a p s) (liftPoint a q t) +
      (u (hor a 0)+u a.1*s 0)*(q (hor a 0)-p (hor a 0)) +
      (u (hor a 1)+u a.1*s 1)*(q (hor a 1)-p (hor a 1)) := by
  rw [Simplex.dot,Fin.sum_univ_succAbove _ a.1,← Equiv.sum_comp a.2]
  simp only [offset,liftPoint,pairing,Fin.sum_univ_two,Pi.sub_apply,hor,Nat.cast_ofNat]; ring

private theorem ratio {u v : ℝ} (h : |u| ≤ |v|) : |u/v| ≤ 1 ∧ v*(u/v) = u := by
  by_cases n : v = 0
  · have z := abs_nonpos_iff.mp (h.trans (by simp [n])); simp [n,z]
  · rw [abs_div]; exact ⟨(div_le_one (abs_pos.mpr n)).mpr h,mul_div_cancel₀ u n⟩

variable {e : ℝ} {P : Finset (Vec 3)}

private theorem one_chart (he : 0 < e) (se : e ≤ 1) (unit : ∀ p ∈ P, ∀ i, |p i| ≤ 1)
    (wed : Wedges P e (e/1000)) (p) (hp : p ∈ P) :
    ∃ (a : Axes) (s : Vec 2) (g H : ℝ), (liftPoint a p s).unit ∧ |g| ≤ 1 ∧ 1/8 ≤ |H| ∧ |H| ≤ 2/e ∧
      ∀ q ∈ P, p ≠ q → ∀ t, |offset (liftPoint a p s) (liftPoint a q t)| < e/100 →
      |1+H*(q (hor a 0)-p (hor a 0)+g*(q (hor a 1)-p (hor a 1)))| < 1/8 := by
  obtain ⟨u,v,hu,hv,sep⟩ := wed p hp
  obtain ⟨j,_,best⟩ := exists_max_image univ (fun i => |v i|) univ_nonempty
  let r (i : Fin 2) := -v (j.succAbove i)/v j
  let l (i : Fin 2) := (u (j.succAbove i)+u j*r i)/e
  obtain ⟨k,_,main⟩ := exists_max_image univ (fun i => |l i|) univ_nonempty
  let a : Axes := (j,Equiv.swap 0 k)
  let s (i : Fin 2) := r (a.2 i)
  have rat (i) : |s i| ≤ 1 ∧ v j*s i = -v (hor a i) :=
    ratio (by rw [abs_neg]; exact best _ (mem_univ _))
  have maxl : |l (a.2 1)| ≤ |l (a.2 0)| := by
    change _ ≤ |l (Equiv.swap 0 k 0)|; rw [Equiv.swap_apply_left]; exact main _ (mem_univ _)
  let h := l (a.2 0)
  let g := l (a.2 1)/h
  have gr : |g| ≤ 1 ∧ h*g = l (a.2 1) := ratio maxl
  have bound : |h| ≤ 2/e := by
    unfold h l; rw [abs_div,abs_of_pos he]; apply div_le_div_of_nonneg_right _ he.le
    apply (abs_add_le ..).trans; rw [abs_mul]
    exact (add_le_add (hu _) (mul_le_mul (hu j) (rat 0).1 (abs_nonneg _) one_pos.le)).trans (by norm_num)
  refine ⟨a,s,g,if 1/8 ≤ |h| then h else 1,⟨fun _ => unit p hp _,?_,fun i => (rat i).1⟩,gr.1,?_,?_,?_⟩
  · change |p j/2| ≤ 1; rw [abs_div]; norm_num; linarith [unit p hp j]
  · split <;> first | assumption | norm_num
  · split; exact bound; rw [abs_one,one_le_div he]; linarith
  intro q hq ne t close
  let x := q (hor a 0)-p (hor a 0)
  let y := q (hor a 1)-p (hor a 1)
  let w := offset (liftPoint a p s) (liftPoint a q t)
  have small (u : Vec 3) (hu : ∀ i, |u i| ≤ 1) : |2*u j*w| < e/50 := by
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    linarith [mul_le_mul_of_nonneg_right (hu j) (abs_nonneg w),show |w| < e/100 from close]
  have vr : Simplex.dot v (q-p) = 2*v j*w := by
    rw [split_dot a v p q s t]; change 2*v j*w+(v (hor a 0)+v j*s 0)*x+(v (hor a 1)+v j*s 1)*y = _
    rw [(rat 0).2,(rat 1).2]; ring
  have ur : (1+h*(x+g*y))*e = e+Simplex.dot u (q-p)-2*u j*w := by
    rw [mul_add h,← mul_assoc h g y,gr.2,split_dot a u p q s t]
    change (1+(h*x+l (a.2 1)*y))*e = e+(2*u j*w + (u (hor a 0)+u j*s 0)*x+(u (hor a 1)+u j*s 1)*y)-2*u j*w
    unfold h l s hor; change _ = e+(2*u j*w + (u (j.succAbove (a.2 0))+u j*r (a.2 0))*x+(u (j.succAbove (a.2 1))+u j*r (a.2 1))*y)-2*u j*w
    field_simp; ring
  have near : |1+h*(x+g*y)| < 1/8 := by
    apply lt_of_mul_lt_mul_right _ he.le; rw [← abs_of_pos he,← abs_mul,ur,abs_of_pos he]
    have hq' := sep q hq ne; rw [vr] at hq'
    linarith [abs_sub (e+Simplex.dot u (q-p)) (2*u j*w),small v hv,small u hu]
  have gap : 1/8 ≤ |h| := by
    have u (i) : |q i-p i| ≤ 2 := by linarith [abs_sub (q i) (p i),unit p hp i,unit q hq i]
    have xy : |x+g*y| ≤ 4 := by
      apply (abs_add_le ..).trans; rw [abs_mul]
      exact (add_le_add (u _) (mul_le_mul gr.1 (u _) (abs_nonneg _) one_pos.le)).trans (by norm_num)
    have b := neg_le_abs (h*(x+g*y)); rw [abs_mul] at b
    linarith [mul_le_mul_of_nonneg_left xy (abs_nonneg h),le_abs_self (1+h*(x+g*y))]
  rw [if_pos gap]; exact near

private theorem common_chart (he : 0 < e) (se : e ≤ 1) (unit : ∀ p ∈ P, ∀ i, |p i| ≤ 1)
    (wed : Wedges P e (e/1000)) : ∃ (S : Finset F) (h : ℝ), 0 < h ∧ (∀ p ∈ S, p.unit) ∧
    Wedge S (e/100) h ∧ (P.card:ℝ) ≤ S.card * (6*(log e⁻¹/log 2+5)) := by
  classical
  choose! a s g H bu bg lo up near using one_chart he se unit wed
  let n := ⌊log (16/e)/log 2⌋₊+1
  let label (p) := (a p,⌊log (8*|H p|)/log 2⌋₊)
  let colors := (univ : Finset Axes) ×ˢ range n
  have pl : 0 < log 2 := log_pos (by norm_num)
  have maps (p) (hp : p ∈ P) : label p ∈ colors := by
    refine mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_mono ?_))⟩
    apply div_le_div_of_nonneg_right _ pl.le
    apply log_le_log (by linarith [lo p hp] : 0 < 8*|H p|)
    linarith [up p hp,show 16/e = 8*(2/e) by ring]
  have ne : colors.Nonempty := ⟨(⟨0,1⟩,0),mem_product.mpr ⟨mem_univ _,mem_range.mpr (Nat.succ_pos _)⟩⟩
  obtain ⟨⟨b,k⟩,_,maxi⟩ := exists_max_image colors (fun i => (P.filter fun p => label p = i).card) ne
  let Q := P.filter fun p => label p = (b,k)
  let f (p) := liftPoint b p (s p)
  have inj : Function.Injective f := by
    intro p q eq; funext i
    refine Fin.succAboveCases b.1 ?_ (fun j => ?_) i
    · exact (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp (congrArg Flag.y eq)
    · have t := congrFun (congrArg Flag.x eq) (b.2.symm j)
      simpa only [f,liftPoint,hor,Equiv.apply_symm_apply] using t
  have info (p) (hp : p ∈ Q) : p ∈ P ∧ a p = b ∧ ⌊log (8*|H p|)/log 2⌋₊ = k := by
    obtain ⟨m,u⟩ := mem_filter.mp hp; exact ⟨m,Prod.mk.inj u⟩
  refine ⟨Q.image f,2^k/8,by positivity,?_,?_,?_⟩
  · intro v hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨m,u,_⟩ := info p hp; unfold f; rw [← u]; exact bu p m
  · refine ⟨g ∘ Function.invFun f,H ∘ Function.invFun f,?_⟩
    intro v hv; obtain ⟨p,hp,rfl⟩ := mem_image.mp hv
    obtain ⟨m,u,hk⟩ := info p hp
    simp only [Function.comp_apply,Function.leftInverse_invFun inj p]
    obtain ⟨l,r⟩ := dyadic_band (by linarith [lo p m] : 1 ≤ 8*|H p|)
    rw [hk] at l r; rw [pow_succ] at r
    refine ⟨bg p m,by linarith,by linarith,?_⟩
    intro w hw diff close; obtain ⟨q,hq,rfl⟩ := mem_image.mp hw
    have N := near p m q (info q hq).1 (mt (congrArg f) diff) (s q)
    rw [u] at N; exact N close
  · rw [card_image_of_injective _ inj]
    have cap := card_le_mul_card_image_of_maps_to maps Q.card maxi
    have sz : colors.card = 6*n := by simp [colors,Axes,Fintype.card_perm]
    rw [sz] at cap; apply (Nat.cast_le.mpr cap).trans; push_cast
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _); apply mul_le_mul_of_nonneg_left _ (by norm_num)
    have h := Nat.floor_le (div_nonneg (log_nonneg ((one_le_div he).mpr (show e ≤ 16 by linarith))) pl.le)
    have eq : log (16/e)/log 2 = 4 + log e⁻¹/log 2 := by
      rw [div_eq_mul_inv (16:ℝ),log_mul (by norm_num) (by positivity),show (16:ℝ)=2^4 by norm_num,
        log_pow,add_div,mul_div_cancel_right₀ _ pl.ne']; norm_num
    unfold n; push_cast; linarith

/-- A violation of the physical wedge exponent supplies arbitrarily large
oriented families, including when the through-plane form is zero. -/
theorem wedge_orient (bad : ¬ Simplex.WedgeExponent 3) : ∃ d : ℝ, 2 < d ∧ WideWedge d := by
  classical
  unfold WedgeExponent at bad; push Not at bad
  obtain ⟨b,hb,bad⟩ := bad; norm_num at hb
  obtain ⟨d,hd,db⟩ := exists_between hb
  have pd : 0 < d := by linarith
  have pb := pd.trans db
  refine ⟨d,hd,fun A => ?_⟩
  have t : Tendsto (fun e : ℝ => log e⁻¹) (𝓝[>] 0) atTop := tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have pl : 0 < log 2 := log_pos (by norm_num)
  let C := 36/log 2
  have pc : 0 < C := by unfold C; positivity
  have overhead : Tendsto (fun e : ℝ => (log C + d*log 100 + log (log e⁻¹))/log e⁻¹) (𝓝[>] 0) (𝓝 0) := by
    have c := (tendsto_const_nhds (x := log C + d*log 100)).div_atTop t
    simpa [add_div,Function.comp_def] using c.add (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp t)
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ e ≤ 1 ∧ log 2 ≤ log e⁻¹ ∧ A ≤ d*log e⁻¹ ∧
      log C + d*log 100 + log (log e⁻¹) < (b-d)*log e⁻¹ := by
    filter_upwards [Ioc_mem_nhdsGT zero_lt_one,t.eventually (eventually_ge_atTop (log 2)),
      (t.const_mul_atTop pd).eventually (eventually_ge_atTop A),overhead.eventually (gt_mem_nhds (sub_pos.mpr db))]
      with e he le h u using ⟨he.1,he.2,le,h,(div_lt_iff₀ (pl.trans_le le)).mp u⟩
  obtain ⟨e,fail,he,se,le,large,room⟩ := (bad.and_eventually ev).exists
  have nl := pl.trans_le le
  obtain ⟨P,unit,sep,big⟩ := failed_packing (x := b*log e⁻¹) (by positivity) fail
  obtain ⟨S,h,ph,U,⟨g,H,w⟩,cap⟩ := common_chart he se unit sep
  have count : exp (b*log e⁻¹) < S.card*(C*log e⁻¹) := by
    apply big.trans_le; apply cap.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    unfold C; field_simp; simp only [one_div]; linarith
  have ps : 0 < S.card := by
    by_contra! h; rw [Nat.eq_zero_of_le_zero h,Nat.cast_zero,zero_mul] at count; exact (exp_pos _).not_ge count.le
  have l := log_lt_log (exp_pos _) count
  rw [log_exp,log_mul (by positivity) (by positivity),log_mul pc.ne' nl.ne'] at l
  have bigS : d*(log e⁻¹+log 100) ≤ log S.card := by linarith
  refine ⟨S,card_pos.mp ps,U,by linarith [mul_pos pd (log_pos (by norm_num : (1:ℝ)<100))],h,ph,g,H,?_⟩
  have s : rad (log S.card/d) 1 ≤ e/100 := by
    apply (le_log_iff_exp_le (by positivity)).mp; rw [log_div he.ne' (by norm_num),neg_mul,one_mul,neg_le,le_div_iff₀ pd]
    rw [log_inv] at bigS; linarith
  intro p hp; obtain ⟨u,v,z,y⟩ := w p hp
  exact ⟨u,v,z,fun q hq ne small => y q hq ne (small.trans_le s)⟩

#print axioms wedge_orient
end
end ObjectiveTransport.Triple.CPZProof.Slice
