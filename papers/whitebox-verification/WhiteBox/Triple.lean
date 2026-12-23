import WhiteBox.Precision
import Mathlib.Combinatorics.Pigeonhole

/-! Three-column tests. Order the coefficients by putting a signed peak first;
zero coefficients pad singletons and pairs. -/
namespace WhiteBox.Robust
noncomputable section
variable {B D C : Type} {p n : ℕ} {r η ρ : ℝ}

def Tests (a : Fin p → Mask B) (r : ℝ) : Prop :=
  ∀ i j k, i ≠ j → i ≠ k → j ≠ k → ∀ y z : ℝ, |y| ≤ 1 → |z| ≤ 1 →
    ∃ l, r < |(a l).val i + y*(a l).val j + z*(a l).val k|

/-- A distinguished member followed by the other two, without prescribing their order. -/
theorem rest_two [DecidableEq B] {T : Finset B} (ht : T.card = 3) {i : B} (hi : i ∈ T) :
    ∃ j k, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ T = {i,j,k} := by
  obtain ⟨j,k,hjk,he⟩ := Finset.card_eq_two.mp (show (T.erase i).card = 2 by
    rw [Finset.card_erase_of_mem hi,ht])
  have hn := Finset.notMem_erase i T
  rw [he] at hn
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hn
  exact ⟨j,k,hn.1,hn.2,hjk,by rw [← he,Finset.insert_erase hi]⟩

variable [Fintype B] [Fintype D] {obs : (B → Vec D) → C} {bad : (B → Vec D) → Prop}

/-- Reading a peak output coordinate reduces vector testing to scalar testing. -/
theorem Tests.detect {a : Fin p → Mask B} (ht : Tests a r) (hn : 3 ≤ Fintype.card B)
    (hp : 0 < ρ) (he : 2*η ≤ r*ρ) (hr : 0 ≤ r) (X : B → Vec D)
    (hs : Sparse 3 X) (hx : ρ ≤ ‖X‖) : ∃ l, 2*η < ‖mixPatch D (a l).val X‖ := by
  classical
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => (lt_irrefl _) ((pi_norm_lt_iff (hp.trans_le hx)).mpr h))
  have hX := le_of_not_gt hi
  obtain ⟨d,hd⟩ := not_forall.mp (fun h => (lt_irrefl _) ((pi_norm_lt_iff (hp.trans_le (hx.trans hX))).mpr h))
  let x := X i d
  have peak : ‖X i‖ ≤ |x| := by simpa [Real.norm_eq_abs,x] using le_of_not_gt hd
  -- Choose the global peak, not merely an entry above the threshold.
  obtain ⟨⟨S,hS⟩,hzero⟩ := hs
  obtain ⟨T,hsub,hT⟩ := Finset.exists_superset_card_eq hS hn
  have outside (b) (hb : b ∉ T) : X b = 0 := hzero b (fun h => hb (hsub h))
  have hit : i ∈ T := by by_contra h; rw [outside i h,norm_zero] at hX; exact hp.not_ge (hx.trans hX)
  obtain ⟨j,k,hij,hik,hjk,rfl⟩ := rest_two hT hit
  have pos := hp.trans_le (hx.trans (hX.trans peak))
  have small (b) : |X b d / x| ≤ 1 := by
    rw [abs_div,div_le_iff₀ pos,one_mul,← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ _).trans ((norm_le_pi_norm X b).trans (hX.trans peak))
  obtain ⟨l,hl⟩ := ht i j k hij hik hjk _ _ (small j) (small k)
  refine ⟨l,he.trans_lt ((mul_le_mul_of_nonneg_left (hx.trans (hX.trans peak)) hr).trans_lt
    ((mul_lt_mul_of_pos_right hl pos).trans_le ?_))⟩
  refine le_trans ?_ (norm_le_pi_norm (mixPatch D (a l).val X) d)
  have eq : mixPatch D (a l).val X = ∑ b ∈ ({i,j,k} : Finset B), (a l).val b • X b :=
    (Finset.sum_subset (Finset.subset_univ _) (fun b _ hb => by simp [outside b hb])).symm
  rw [eq,Finset.sum_insert (by simp [hij,hik]),Finset.sum_pair hjk,Real.norm_eq_abs,← abs_mul]
  apply le_of_eq; congr 1
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  change (_ + _ / x * _ + _ / x * _) * x = _ * x + _
  field_simp [abs_pos.mp pos]; ring

theorem Tests.can {a : Fin p → Mask B} (ht : Tests a r) (hn : 3 ≤ Fintype.card B)
    (h : Shell obs bad 3 ρ) (he : 2*η ≤ r*ρ) (hr : 0 ≤ r) : Can obs bad 1 0 p η := by
  apply compile (fun _ => a)
  intro X hx ho J hj
  obtain ⟨i,hi⟩ := Finset.card_pos.mp (show 0 < J.card by omega)
  exact ⟨i,hi,ht.detect hn h.positive he hr X (h.large X hx ho).1 (h.large X hx ho).2⟩

/-- The entire unit shell, not just its two-cell slice, constrains the zero path. -/
theorem frozen_tests {F : Type} [Fintype F] {w : Trial F D C} {H : Submodule ℝ (Vec D)}
    (hw : w.Regular) (hf : w.monitor.Fiber w.ε H) (hr : 0 < Module.finrank ℝ H)
    (hm : w.margin ≤ w.gain*w.ε) (hs : 3 ≤ w.s) (he : 0 ≤ η)
    (hc : Can w.report w.Bad 1 0 p η) :
    ∃ a : Fin p → Mask w.Branch, Tests a (η / (w.margin / w.gain)) := by
  classical
  obtain ⟨d,hc,hb⟩ := hc
  refine ⟨(d 0).frozen,fun i j k hij hik hjk y z hy hz => ?_⟩
  let c : Vec w.Branch := fun b => if b = i then 1 else if b = j then y else if b = k then z else 0
  let T : Finset w.Branch := {i,j,k}
  have outside (b) (h : b ∉ T) : c b = 0 := by
    simp only [T,Finset.mem_insert,Finset.mem_singleton,not_or] at h
    simp [c,h]
  have small (b) : |c b| ≤ 1 := by unfold c; split; norm_num; split; exact hy; split; exact hz; norm_num
  obtain ⟨X,hx,ho,ha⟩ := network_ray hw hf hr hm c
    ⟨⟨T,by simpa [T,hij,hik,hjk] using hs⟩,outside⟩ small i (by simp [c])
  have hp := div_pos hw.positive (pos_of_mul_pos_left (hw.positive.trans_le hm) hw.tolerance)
  by_contra! h
  refine hb X hx ho {0} (by simp) (fun b hmem => ?_)
  rw [Finset.mem_singleton.mp hmem]
  apply Plan.zeroPath _ he (hc 0) X
  intro l
  rw [ha,← Finset.sum_subset (Finset.subset_univ T) (by intro b _ h; simp [outside b h])]
  apply (le_div_iff₀ hp).mp
  unfold T
  rw [Finset.sum_insert (by simp [hij,hik]),Finset.sum_pair hjk]
  simpa [c,hij.symm,hik.symm,hjk.symm,mul_comm,add_assoc] using h l

/-- Three columns have a peak-normalized dependence in any two rows. -/
theorem cancel_two (T : Finset B) (ht : T.card = 3) (a b : Vec B) :
    ∃ i ∈ T, ∃ j ∈ T, ∃ k ∈ T, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧
      ∃ y z : ℝ, |y| ≤ 1 ∧ |z| ≤ 1 ∧ a i + y*a j + z*a k = 0 ∧ b i + y*b j + z*b k = 0 := by
  classical
  let L : (T → ℝ) →ₗ[ℝ] ℝ × ℝ := {
    toFun := fun x => (∑ i : T, x i * a i, ∑ i : T, x i * b i)
    map_add' := by intros; simp [add_mul,Finset.sum_add_distrib]
    map_smul' := by intros; simp [Finset.mul_sum,mul_assoc] }
  have hk : L.ker ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    rw [Module.finrank_prod,Module.finrank_pi,Fintype.card_coe,ht]; simp)
  obtain ⟨x,hx,hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hk
  have hp := norm_pos_iff.mpr hne
  obtain ⟨i,hi⟩ := not_forall.mp (fun h => (lt_irrefl _) ((pi_norm_lt_iff hp).mpr h))
  have peak : ‖x‖ ≤ |x i| := by simpa [Real.norm_eq_abs] using le_of_not_gt hi
  have pos := hp.trans_le peak
  obtain ⟨j,k,hij,hik,hjk,he⟩ := rest_two (T := (Finset.univ : Finset T))
    (by rw [Finset.card_univ,Fintype.card_coe,ht]) (Finset.mem_univ i)
  have small (u) : |x u / x i| ≤ 1 := by
    rw [abs_div,div_le_iff₀ pos,one_mul,← Real.norm_eq_abs]
    exact (norm_le_pi_norm x u).trans peak
  refine ⟨i,i.property,j,j.property,k,k.property,mt Subtype.ext hij,mt Subtype.ext hik,
    mt Subtype.ext hjk,_,_,small j,small k,?_⟩
  change (∑ u : T, x u * a u, ∑ u : T, x u * b u) = (0,0) at hx
  simp only [he,Finset.sum_insert (show i ∉ ({j,k} : Finset T) by simp [hij,hik]),
    Finset.sum_pair hjk,Prod.mk.injEq] at hx
  constructor <;> field_simp [abs_pos.mp pos] <;> linarith

/-- A zero-sum triple with coefficients bounded by one moves at most one unit of mass. -/
theorem spread {u v w a b c d : ℝ} (hs : u+v+w = 0) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hw : |w| ≤ 1) (hab : |a-b| ≤ d) (hac : |a-c| ≤ d) (hbc : |b-c| ≤ d) :
    |u*a+v*b+w*c| ≤ d := by
  have hd := (abs_nonneg _).trans hab
  have pair (x y z p q t : ℝ) (h : x+y+z = 0) (hp : |p-t| ≤ d) (hq : |q-t| ≤ d)
      (hxy : |x|+|y| ≤ 1) : |x*p+y*q+z*t| ≤ d := by
    rw [show z = -(x+y) by linarith,show x*p+y*q+-(x+y)*t = x*(p-t)+y*(q-t) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul]
    exact (add_le_add (mul_le_mul_of_nonneg_left hp (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hq (abs_nonneg _))).trans (by rw [← add_mul]; exact mul_le_of_le_one_left hd hxy)
  have cases' : |u|+|v| ≤ 1 ∨ |v|+|w| ≤ 1 ∨ |w|+|u| ≤ 1 := by
    by_contra! h
    rcases le_total 0 u with h1|h1 <;> rcases le_total 0 v with h2|h2 <;>
      rcases le_total 0 w with h3|h3 <;>
      simp only [abs_of_nonneg,abs_of_nonpos,h1,h2,h3] at * <;> linarith
  rcases cases' with huv|hvw|hwu
  · exact pair _ _ _ _ _ _ hs hac hbc huv
  · rw [show u*a+v*b+w*c = v*b+w*c+u*a by ring]
    exact pair _ _ _ _ _ _ (by linarith) (by rwa [abs_sub_comm]) (by rwa [abs_sub_comm]) hvw
  · rw [show u*a+v*b+w*c = w*c+u*a+v*b by ring]
    exact pair _ _ _ _ _ _ (by linarith) (by rwa [abs_sub_comm]) hab hwu

/-- Partition by orientation and ratio of two rows, then cancel the larger
entry and the remaining row. Works even when a pair of entries vanishes. -/
theorem ratio_obstruction {a : Fin 3 → Mask B} (ht : Tests a r) (hr : 0 < r) :
    Fintype.card B ≤ 4 * ⌈2/r⌉₊ := by
  classical
  let pick (i : B) : Bool := decide (|(a 0).val i| ≤ |(a 1).val i|)
  let major (b : Bool) : Fin 3 := if b then 1 else 0
  let minor (b : Bool) : Fin 3 := if b then 0 else 1
  let A i := (a (major (pick i))).val i
  let U i := (a (minor (pick i))).val i
  have dom (i) : |U i| ≤ |A i| := by
    unfold U A major minor pick
    split <;> simp_all only [decide_eq_true_eq]; linarith
  let t i := U i / A i
  have ratio (i) : |t i| ≤ 1 ∧ U i = A i*t i := by
    by_cases h : A i = 0
    · have hu : U i = 0 := abs_nonpos_iff.mp (by simpa [h] using dom i)
      simp [t,h,hu]
    · exact ⟨by rw [show t i = _ from rfl,abs_div,div_le_iff₀ (abs_pos.mpr h),one_mul]; exact dom i,
        (mul_div_cancel₀ _ h).symm⟩
  obtain ⟨bin,box⟩ := bins hr
  let code := fun i => (pick i,bin (t i))
  by_contra! big
  obtain ⟨e,he⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card code (n := 2) (by
    rw [Fintype.card_prod,Fintype.card_bool,Fintype.card_fin]; omega)
  obtain ⟨T,hsub,hT⟩ := Finset.exists_subset_card_eq (show 3 ≤ _ from he)
  have same (i) (hi : i ∈ T) : code i = e := (Finset.mem_filter.mp (hsub hi)).2
  have close (i) (hi : i ∈ T) (j) (hj : j ∈ T) : |t i-t j| ≤ r :=
    box _ _ (ratio i).1 (ratio j).1 (congrArg Prod.snd ((same i hi).trans (same j hj).symm))
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk,y,z,hy,hz,hA,hB⟩ := cancel_two T hT A (a 2).val
  obtain ⟨l,hl⟩ := ht i j k hij hik hjk y z hy hz
  have bound (i) : |A i| ≤ 1 := (a _).property i
  have hU : |U i+y*U j+z*U k| ≤ r := by
    rw [(ratio i).2,(ratio j).2,(ratio k).2,← mul_assoc y,← mul_assoc z]
    exact spread hA (bound _) (by rw [abs_mul]; exact mul_le_one₀ hy (abs_nonneg _) (bound _))
      (by rw [abs_mul]; exact mul_le_one₀ hz (abs_nonneg _) (bound _)) (close i hi j hj)
      (close i hi k hk) (close j hj k hk)
  have cases' : l = major e.1 ∨ l = minor e.1 ∨ l = 2 := by
    unfold major minor; split <;> omega
  have eq (i) (h : i ∈ T) : pick i = e.1 := congrArg Prod.fst (same i h)
  unfold U at hU; unfold A at hA
  rw [eq i hi,eq j hj,eq k hk] at hU hA
  apply hl.not_ge
  rcases cases' with h|h|h
  · rw [h,hA,abs_zero]; exact hr.le
  · rwa [h]
  · rw [h,hB,abs_zero]; exact hr.le

omit [Fintype B] in
/-- The degree-two Lagrange numerator at the peak has coefficient mass at most four. -/
theorem three_powers (x : Vec B) (hx : ∀ i, |x i| ≤ 1) {d : ℝ} (hd : 0 < d)
    (sep : ∀ i j, i ≠ j → d ≤ |x i-x j|) (hr : 4*r < d^2) :
    ∃ a : Fin 3 → Mask B, Tests a r := by
  let a : Fin 3 → Mask B := ![⟨fun _ => 1,by simp⟩,⟨x,hx⟩,
    ⟨fun i => (x i)^2,by intro i; dsimp; rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hx i)⟩]
  refine ⟨a,fun i j k hij hik _ y z _ _ => ?_⟩
  by_contra! h
  let m (l : Fin 3) := (a l).val i + y*(a l).val j + z*(a l).val k
  have eq : (x i-x j)*(x i-x k) = m 2 - x j*m 1 - x k*m 1 + x j*(x k*m 0) := by
    simp [m,a]; ring
  have atom (u) (b : ℝ) (hb : |b| ≤ r) : |x u*b| ≤ r := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) (hx u)).trans hb
  have h1 := atom j _ (h 1)
  have h2 := atom k _ (h 1)
  have h3 := atom j _ (atom k _ (h 0))
  apply hr.not_ge
  rw [sq]
  refine (mul_le_mul (sep _ _ hij) (sep _ _ hik) hd.le (abs_nonneg _)).trans ?_
  rw [← abs_mul,eq]
  refine (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans
    (add_le_add ((abs_sub ..).trans (add_le_add (h 2) h1)) h2)) h3).trans ?_)
  linarith

end
end WhiteBox.Robust

namespace WhiteBox.Example
open Robust

theorem demo_shell : Shell demo.report demo.Bad 3 (1/16) := by
  have h := network_shell valid (SAE.fiber slack) (by rw [nullity]; decide)
    (by show 2 ≤ 3; decide) boundary
  rw [show demo.margin / demo.gain = 1/16 by norm_num [demo,family,Trial.gain]] at h
  exact h

theorem three_mask_failure {η : ℝ} {p : ℕ} (he : 1/117304 ≤ η) (hp : p ≤ 3) :
    ¬ Can demo.report demo.Bad 1 0 p η := by
  intro hc
  obtain ⟨a,ha⟩ := frozen_tests valid (SAE.fiber slack) (by rw [nullity]; decide) boundary
    (by show 3 ≤ 3; decide) (by linarith) hc
  let m : Fin 3 → Mask demo.Branch := fun i => if hi : i.val < p then a ⟨i.val,hi⟩ else ⟨0,by simp⟩
  have h : Tests m (2/14663) := by
    intro i j k hij hik hjk y z hy hz
    obtain ⟨l,hl⟩ := ha i j k hij hik hjk y z hy hz
    refine ⟨Fin.castLE hp l,?_⟩
    rw [show m (Fin.castLE hp l) = a l from dif_pos l.isLt]
    rw [show demo.margin / demo.gain = 1/16 by norm_num [demo,family,Trial.gain]] at hl
    linarith
  have h' := ratio_obstruction h (by norm_num)
  rw [show Fintype.card demo.Branch = 58653 from shape.2.2.2] at h'
  norm_num at h'

/-- Uniform nodes on the full interval [-1,1] give positive noise tolerance. -/
theorem three_mask_success {η : ℝ} (he : 0 ≤ η) (hs : η < 1/110081827328) :
    Can demo.report demo.Bad 1 0 3 η := by
  have hn : Fintype.card demo.Branch = 58653 := shape.2.2.2
  let e := Fintype.equivFinOfCardEq hn
  let x i := 2*((e i).val:ℝ)/58652-1
  have hx (i) : |x i| ≤ 1 := by
    have h : ((e i).val:ℝ) ≤ 58652 := by exact_mod_cast (show (e i).val ≤ 58652 by omega)
    unfold x; rw [abs_le]; constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (e i).val]
  have sep (i j) (h : i ≠ j) : 2/58652 ≤ |x i-x j| := by
    have ne : (e i).val ≠ (e j).val := fun he => h (e.injective (Fin.ext he))
    rcases lt_or_gt_of_ne ne with h'|h'
    · have le : ((e i).val:ℝ)+1 ≤ (e j).val := by exact_mod_cast h'
      apply le_trans _ (neg_le_abs _); unfold x; linarith
    · have le : ((e j).val:ℝ)+1 ≤ (e i).val := by exact_mod_cast h'
      apply le_trans _ (le_abs_self _); unfold x; linarith
  obtain ⟨a,ha⟩ := three_powers x hx (by norm_num) sep (r := 32*η) (by linarith)
  exact ha.can (by rw [hn]; decide) demo_shell (by linarith) (by positivity)

end WhiteBox.Example
