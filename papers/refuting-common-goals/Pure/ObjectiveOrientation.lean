import Pure.ObjectiveIncidence
import Pure.ObjectiveSimplex
import Pure.ObjectivePhase

/-! Choose a dominant normal coordinate by pigeonhole. The transverse
coordinate is divided by m to agree with the normalized flag pairing. -/
namespace ObjectiveTransport.Triple.CPZProof
open Real Finset Filter Topology Simplex
noncomputable section
variable {m : ℕ}

theorem chart (hm : 1 ≤ m) {e : ℝ} (he : 0 < e) (P : Finset (Vec (m+1))) (hp : 2 ≤ P.card)
    (unit : ∀ p ∈ P, ∀ i, |p i| ≤ 1)
    (w : ∀ p ∈ P, ∃ u : Vec (m+1), (∀ i, |u i| ≤ 1) ∧
      ∀ q ∈ P, p ≠ q → e ≤ |∑ i, u i*(q i-p i)|) :
    ∃ S : Finset (Flag m), P.card ≤ (m+1)*S.card ∧ (∀ p ∈ S, p.unit) ∧ Isolated S (e/m) := by
  classical
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  choose! u bu sep using w
  choose j _ best using fun p => exists_max_image (univ : Finset (Fin (m+1)))
    (fun i => |u p i|) univ_nonempty
  obtain ⟨a,_,maxi⟩ := exists_max_image univ (fun i => (P.filter (fun p => j p = i)).card) univ_nonempty
  let Q := P.filter (fun p => j p = a)
  have cap : P.card ≤ (m+1)*Q.card := by
    simpa [mul_comm] using card_le_mul_card_image_of_maps_to (f := j) (s := P)
      (fun _ _ => mem_univ _) Q.card maxi
  have sub : Q ⊆ P := filter_subset _ _
  have dom (p) (pq : p ∈ Q) (i) : |u p i| ≤ |u p a| := by
    rw [← (mem_filter.mp pq).2]; exact best p i (mem_univ _)
  have nz (p) (pq : p ∈ Q) : u p a ≠ 0 := by
    intro z; obtain ⟨q,hq,ne⟩ := exists_mem_ne (s := P) hp p
    have none (i) : u p i = 0 := abs_nonpos_iff.mp ((dom p pq i).trans (by simp [z]))
    have h := sep p (sub pq) q hq ne.symm; simp [none] at h; linarith
  let g (p : Vec (m+1)) : Flag m := ⟨fun i => p (a.succAbove i),p a/m,
    fun i => -(u p (a.succAbove i))/(u p a)⟩
  have inj : Function.Injective g := by
    intro p q eq; funext i
    refine Fin.succAboveCases a ?_ (fun j => ?_) i
    · exact (div_left_inj' pm.ne').mp (congrArg Flag.y eq)
    · exact congrFun (congrArg Flag.x eq) j
  refine ⟨Q.image g,by rw [card_image_of_injective _ inj]; exact cap,?_,?_⟩
  · intro s hs; obtain ⟨p,pq,rfl⟩ := mem_image.mp hs
    refine ⟨fun i => unit p (sub pq) _,?_,fun i => ?_⟩
    · change |p a/m| ≤ 1; rw [abs_div,abs_of_pos pm,div_le_one pm]
      exact (unit p (sub pq) a).trans (by exact_mod_cast hm)
    · change |-(u p (a.succAbove i))/(u p a)| ≤ 1
      rw [abs_div,abs_neg,div_le_one (abs_pos.mpr (nz p pq))]; exact dom p pq _
  · intro s hs t ht ne
    obtain ⟨p,pq,rfl⟩ := mem_image.mp hs; obtain ⟨q,qq,rfl⟩ := mem_image.mp ht
    have eq : (∑ i, u p i*(q i-p i)) = u p a * ((m:ℝ)*offset (g p) (g q)) := by
      have np := nz p pq
      rw [Fin.sum_univ_succAbove _ a]
      simp only [offset,pairing,g,Pi.sub_apply]
      rw [← sub_div,← sub_div,mul_div_cancel₀ _ pm.ne',mul_sub _ (q a - p a),mul_sum]
      have t : ∑ i, u p a * (-(u p (a.succAbove i))/u p a * (q (a.succAbove i)-p (a.succAbove i))) =
          -∑ i, u p (a.succAbove i) * (q (a.succAbove i)-p (a.succAbove i)) := by
        rw [← sum_neg_distrib]; apply sum_congr rfl; intro i _; field_simp
      rw [t,sub_neg_eq_add]
    have h := sep p (sub pq) q (sub qq) (mt (congrArg g) ne)
    rw [eq,abs_mul] at h
    have r := h.trans (mul_le_of_le_one_left (abs_nonneg _) (bu p (sub pq) a))
    rw [abs_mul,abs_of_pos pm,mul_comm] at r; exact (div_le_iff₀ pm).mpr r

theorem orient (hm : 1 ≤ m) (h : ¬ HyperplaneExponent (m+1)) :
    ∃ d : ℝ, ((m:ℝ)+2)/2 < d ∧ Wide m d := by
  classical
  unfold HyperplaneExponent at h; push Not at h
  obtain ⟨b,hb,bad⟩ := h
  push_cast at hb; rw [add_assoc,show (1:ℝ)+1 = 2 by norm_num] at hb
  obtain ⟨d,hd,db⟩ := exists_between hb
  have pd : 0 < d := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have pb := pd.trans db
  have pm : 0 < (m:ℝ) := by exact_mod_cast hm
  refine ⟨d,hd,fun A => ?_⟩
  have t : Tendsto (fun e : ℝ => log e⁻¹) (𝓝[>] 0) atTop := tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  have ev : ∀ᶠ e : ℝ in 𝓝[>] 0, 0 < e ∧ 0 ≤ b*log e⁻¹ ∧ A+log (m+1:ℝ) ≤ b*log e⁻¹ ∧
      d*log m + log (m+1:ℝ) ≤ (b-d)*log e⁻¹ := by
    filter_upwards [self_mem_nhdsWithin,(t.const_mul_atTop pb).eventually (eventually_ge_atTop 0),
      (t.const_mul_atTop pb).eventually (eventually_ge_atTop (A+log (m+1:ℝ))),
      (t.const_mul_atTop (sub_pos.mpr db)).eventually (eventually_ge_atTop (d*log m+log (m+1:ℝ)))]
      with e he g j k using ⟨he,g,j,k⟩
  obtain ⟨e,fail,he,nn,large,room⟩ := (bad.and_eventually ev).exists
  obtain ⟨P,unit,sep,big⟩ := failed_packing nn fail
  have many : 1 < P.card := by exact_mod_cast (one_le_exp nn).trans_lt big
  obtain ⟨S,cap,U,I⟩ := chart hm he P many unit sep
  have ps : 0 < S.card := Nat.pos_of_mul_pos_left (zero_lt_one.trans_le (many.le.trans cap))
  have l : b*log e⁻¹ < log (m+1:ℝ) + log S.card := by
    rw [← log_mul (by positivity) (by positivity),← exp_lt_exp,exp_log (by positivity)]
    exact big.trans_le (by exact_mod_cast cap)
  refine ⟨S,card_pos.mp ps,U,by linarith,fun p hp q hq ne => le_trans ?_ (I p hp q hq ne)⟩
  apply (le_log_iff_exp_le (by positivity)).mp; rw [log_div he.ne' pm.ne']; rw [log_inv] at l room
  rw [neg_mul,one_mul,neg_le,le_div_iff₀ pd]; linarith

private theorem normal {v : Point} (h : v ≠ 0) :
    0 < √(v.1^2+v.2^2) ∧ |v.1| ≤ √(v.1^2+v.2^2) ∧ |v.2| ≤ √(v.1^2+v.2^2) := by
  have l : |v.1| ≤ √(v.1^2+v.2^2) := le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg v.2])
  have r : |v.2| ≤ √(v.1^2+v.2^2) := le_sqrt_of_sq_le (by rw [sq_abs]; linarith [sq_nonneg v.1])
  exact ⟨lt_of_not_ge (fun le => h (Prod.ext (abs_nonpos_iff.mp (l.trans le))
    (abs_nonpos_iff.mp (r.trans le)))),l,r⟩

theorem planar (h : HyperplaneExponent 2) : CPZ := by
  classical
  intro η hη
  let a := 2/3-min η (1/3)
  have pa : 0 < a := by unfold a; linarith [min_le_right η (1/3)]
  have ha : a < 2/3 := by unfold a; linarith [lt_min hη (by norm_num : (0:ℝ)<1/3)]
  obtain ⟨b,hb,ab⟩ := exists_between (show (3:ℝ)/2 < 1/a by rw [lt_div_iff₀ pa]; linarith)
  rw [lt_div_iff₀ pa] at ab
  obtain ⟨t,pt,small⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (h b (by push_cast; linarith))
  change 0 < t at pt
  let C := 1+2/t
  have lc : 1 ≤ C := le_add_of_nonneg_right (by positivity)
  refine ⟨C,by linarith,fun P hp sq u ne => ?_⟩
  by_contra! bad
  have pn : (1:ℝ) < P.card := by exact_mod_cast hp
  have ln := log_pos pn
  let e := exp (-(log P.card)*a)
  have pe : 0 < e := exp_pos _
  have grow : e ≤ (P.card:ℝ)^(-2/3+η) := by
    rw [rpow_def_of_pos (by linarith)]
    apply exp_le_exp.mpr; unfold a
    linarith [mul_le_mul_of_nonneg_left (min_le_left η (1/3)) ln.le]
  let N (p : Point) := √((u p).1^2+(u p).2^2)
  have far (p) (hp : p ∈ P) (q) (hq : q ∈ P) (diff : p ≠ q) :
      N p * C * e < |dot (u p) (q-p)| :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left grow (mul_nonneg (normal (ne p hp)).1.le (by linarith)))
      (bad p hp q hq diff)
  have et : e < t := by
    obtain ⟨p,mem⟩ := card_pos.mp (show 0 < P.card by omega)
    obtain ⟨q,mq,diff⟩ := exists_mem_ne (s := P) hp p
    obtain ⟨np,l,r⟩ := normal (ne p mem)
    have dx : |q.1-p.1| ≤ 1 := abs_le.mpr ⟨by linarith [(sq p mem).1.2,(sq q mq).1.1],
      by linarith [(sq p mem).1.1,(sq q mq).1.2]⟩
    have dy : |q.2-p.2| ≤ 1 := abs_le.mpr ⟨by linarith [(sq p mem).2.2,(sq q mq).2.1],
      by linarith [(sq p mem).2.1,(sq q mq).2.2]⟩
    have bound : |dot (u p) (q-p)| ≤ N p*2 := by
      apply (abs_add_le _ _).trans; rw [abs_mul,abs_mul]; dsimp [N]
      linarith [mul_le_of_le_one_right (abs_nonneg (u p).1) dx,mul_le_of_le_one_right (abs_nonneg (u p).2) dy]
    have strict : C*e < 2 := lt_of_mul_lt_mul_left (by rw [← mul_assoc]; exact (far p mem q mq diff.symm).trans_le bound) np.le
    have aux : 2/t*e < 2 := by unfold C at strict; linarith
    field_simp at aux; linarith
  obtain ⟨M,pm,lim,sz⟩ := small (show e ∈ Set.Ioo 0 t from ⟨pe,et⟩)
  let g (p : Point) : Vec 2 := ![p.1,p.2]
  have gi : Function.Injective g := fun p q e => Prod.ext (congrFun e 0) (congrFun e 1)
  have cap : (P.image g).card ≤ M := by
    apply lim
    · intro s hs j; obtain ⟨p,mp,rfl⟩ := mem_image.mp hs
      obtain ⟨⟨l,r⟩,a,b⟩ := sq p mp
      fin_cases j <;> simp [g,abs_le] <;> constructor <;> linarith
    · intro s hs; obtain ⟨p,mp,rfl⟩ := mem_image.mp hs
      obtain ⟨np,l,r⟩ := normal (ne p mp)
      refine ⟨![ (u p).1/N p,(u p).2/N p],fun i => ?_,fun s hs diff => ?_⟩
      · fin_cases i <;> simp [abs_div,abs_of_pos (show 0 < N p from np),div_le_one (show 0 < N p from np)]
        · exact l
        · exact r
      · obtain ⟨q,mq,rfl⟩ := mem_image.mp hs
        have f := far p mp q mq (mt (congrArg g) diff)
        rw [Fin.sum_univ_two]; simp only [g,Matrix.cons_val_zero,Matrix.cons_val_one]
        rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← add_div,abs_div,abs_of_pos (show 0 < N p from np),
          le_div_iff₀ (show 0 < N p from np)]
        change e*N p ≤ |dot (u p) (q-p)|
        apply le_trans _ f.le; rw [mul_comm e]; exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right np.le lc) pe.le
  rw [card_image_of_injective _ gi] at cap
  have big := log_le_log (by linarith : (0:ℝ)<P.card) (show (P.card:ℝ) ≤ M by exact_mod_cast cap)
  rw [log_inv,show log e = -(log P.card)*a from log_exp _] at sz
  linarith [mul_lt_mul_of_pos_right ab ln]

#print axioms orient
#print axioms planar
end
end ObjectiveTransport.Triple.CPZProof
