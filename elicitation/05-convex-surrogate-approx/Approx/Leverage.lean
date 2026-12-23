import ConvexReports.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A rescaled projector with bounded row corrections

Repeatedly halve an overweight coordinate. The witness which caused a
halving certifies leverage at least one quarter of the threshold thereafter,
until it is replaced by the next witness. Trace bounds the amount removed.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx

variable {I : Type*} [Fintype I]

def sq (x : Vector I) : ℝ := ∑ i, (x i)^2

theorem sq_nonneg' (x : Vector I) : 0 ≤ sq x := sum_nonneg fun _ _ => sq_nonneg _

theorem entry_le (x : Vector I) (i : I) : (x i)^2 ≤ sq x :=
  single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)

structure Projector (W : Submodule ℝ (Vector I)) where
  P : I → Vector I
  mem : ∀ i, P i ∈ W
  flip : ∀ i j, P i j = P j i
  fixes : ∀ w ∈ W, ∀ i, ∑ j, P i j * w j = w i
  trace : ∑ i, P i i ≤ finrank ℝ W

/-- A projection in ordinary coordinate notation. -/
def projector (W : Submodule ℝ (Vector I)) : Projector W := by
  let e := (EuclideanSpace.equiv I ℝ).toLinearEquiv
  let V := W.map e.symm.toLinearMap
  let b := stdOrthonormalBasis ℝ V
  let L := e.toLinearMap.comp V.subtype
  let z (j : Fin (finrank ℝ V)) := L (b j)
  have hz (j) : z j ∈ W := by
    obtain ⟨w,hw,h⟩ := (b j).property
    change e (b j).val ∈ W
    rw [← h]; exact (e.apply_symm_apply w).symm ▸ hw
  have coeff (v : V) (j) : (b.repr v).ofLp j = ∑ i, z j i * L v i := by
    rw [b.repr_apply_apply,Submodule.coe_inner,PiLp.inner_apply]
    exact sum_congr rfl fun _ _ => Real.inner_apply _ _
  let P (i : I) := ∑ j, z j i • z j
  have eval (i u : I) : P i u = ∑ j, z j i * z j u := by simp [P,Finset.sum_apply]
  refine ⟨P,fun i => W.sum_mem fun j _ => W.smul_mem _ (hz j),
    fun i j => by rw [eval,eval]; exact sum_congr rfl fun _ _ => mul_comm _ _,fun w hw i => ?_,?_⟩
  · let v : V := ⟨e.symm w,Submodule.mem_map_of_mem hw⟩
    have hv : L v = w := e.apply_symm_apply w
    have hs := congrFun (congrArg L (b.sum_repr v)) i
    simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,coeff,hv] at hs
    simp only [eval,sum_mul]
    rw [sum_comm]
    refine Eq.trans ?_ hs
    refine sum_congr rfl fun j _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun k _ => by change z j i * z j k * w k = z j k * w k * z j i; ring
  · have unit (j) : ∑ i, z j i * z j i = 1 := by
      change ∑ i, z j i * L (b j) i = 1
      rw [← coeff,b.repr_apply_apply,real_inner_self_eq_norm_sq,b.orthonormal.norm_eq_one,one_pow]
    simp only [eval]
    rw [sum_comm]
    rw [show (∑ j, ∑ i, z j i * z j i) = (finrank ℝ V : ℝ) by simp [unit]]
    exact (show (finrank ℝ V : ℝ) ≤ finrank ℝ W by
      exact_mod_cast Submodule.finrank_map_le e.symm.toLinearMap W)

variable {W : Submodule ℝ (Vector I)}

theorem Projector.diag (p : Projector W) (i : I) : sq (p.P i) = p.P i i := by
  simpa only [sq,pow_two] using p.fixes _ (p.mem i) i

theorem Projector.bound (p : Projector W) (i : I) (x : Vector I) (hx : x ∈ W) :
    (x i)^2 ≤ p.P i i * sq x := by
  rw [← p.diag]
  simpa only [p.fixes x hx,sq] using sum_mul_sq_le_sq_mul_sq univ (p.P i) x

/-- Every changed coordinate retains an explicit witness in W. -/
def witness (W : Submodule ℝ (Vector I)) (t : ℝ) (D : Vector I) :=
  (∀ i, 0 < D i ∧ D i ≤ 1) ∧ ∀ i, D i ≠ 1 →
  ∃ w ∈ W, D i*w i ≠ 0 ∧ t * sq (D*w) ≤ 4 * (D i * w i)^2

theorem rescale (W : Submodule ℝ (Vector I)) {t : ℝ} (ht : 0 < t) :
    ∃ D, witness W t D ∧ ∀ i w, w ∈ W → D i ^ 2 * (D i*w i)^2 ≤ t * sq (D*w) := by
  suffices ∀ n : ℕ, ∀ D, witness W t D → (∑ i, D i) < n * (t/2) →
      ∃ C, witness W t C ∧ ∀ i w, w ∈ W → C i ^ 2 * (C i*w i)^2 ≤ t * sq (C*w) by
    obtain ⟨n,hn⟩ := exists_nat_gt ((∑ _ : I, (1:ℝ)) / (t/2))
    exact this n (fun _ => 1) ⟨by simp,by simp⟩ ((div_lt_iff₀ (by positivity)).mp hn)
  intro n
  induction n with
  | zero =>
    intro D hD h
    simp only [Nat.cast_zero,zero_mul] at h
    exact (h.not_ge (sum_nonneg fun i _ => (hD.1 i).1.le)).elim
  | succ n ih =>
    intro D hD h
    by_cases good : ∀ i w, w ∈ W → D i ^ 2 * (D i*w i)^2 ≤ t * sq (D*w)
    · exact ⟨D,hD,good⟩
    push Not at good
    obtain ⟨i,w,hw,hi⟩ := good
    have hc : D i*w i ≠ 0 := fun he => by
      rw [he,zero_pow (by decide : 2 ≠ 0),mul_zero] at hi
      exact hi.not_ge (mul_nonneg ht.le (sq_nonneg' _))
    have hs : t < D i := by
      have hle := (mul_le_mul_of_nonneg_left (entry_le (D*w) i) ht.le).trans_lt hi
      have hv : t < D i ^ 2 := lt_of_mul_lt_mul_right hle (sq_nonneg _)
      nlinarith [(hD.1 i).1,(hD.1 i).2]
    let C (j : I) := if j = i then D j/2 else D j
    have ce : C i = D i/2 := if_pos rfl
    have cb (j) : 0 < C j ∧ C j ≤ D j := by
      have hh := (hD.1 j).1
      unfold C; split <;> constructor <;> linarith
    have ce' (v : Vector I) : sq (C*v) ≤ sq (D*v) := by
      refine sum_le_sum fun j _ => ?_
      simp only [Pi.mul_apply,mul_pow]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (cb j).1.le (cb j).2 _) (sq_nonneg _)
    apply ih C
    · refine ⟨fun j => ⟨(cb j).1,(cb j).2.trans (hD.1 j).2⟩,fun j hj => ?_⟩
      by_cases hji : j = i
      · subst j
        refine ⟨w,hw,by rw [ce,div_mul_eq_mul_div]; exact div_ne_zero hc (by norm_num),?_⟩
        apply (mul_le_mul_of_nonneg_left (ce' w) ht.le).trans
        rw [ce]
        have hl : D i ^ 2 ≤ 1 := by nlinarith [(hD.1 i).1,(hD.1 i).2]
        linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (D i*w i))]
      have he : C j = D j := if_neg hji
      rw [he] at hj
      obtain ⟨v,hv,h₁,h₂⟩ := hD.2 j hj
      exact ⟨v,hv,by rwa [he],(mul_le_mul_of_nonneg_left (ce' v) ht.le).trans (by rwa [he])⟩
    · have he : (∑ j, C j) + D i/2 = ∑ j, D j := by
        rw [← add_sum_erase _ C (mem_univ i),← add_sum_erase _ D (mem_univ i),ce]
        have eq : ∑ j ∈ univ.erase i, C j = ∑ j ∈ univ.erase i, D j :=
          sum_congr rfl fun j hj => if_neg (mem_erase.mp hj).1
        rw [eq]; ring
      push_cast at h
      linarith

end ConvexReports.Approx
