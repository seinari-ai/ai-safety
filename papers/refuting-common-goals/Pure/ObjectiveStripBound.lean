import Pure.ObjectiveGoodSlice
import Pure.ObjectivePlanar
import Pure.ObjectiveSliceBound
import Pure.ObjectiveSliceCount
import Pure.ObjectiveTelescope

/-! A subcritical strip has small total incidence. The mask is fixed
throughout the telescope, even though the best slice angle changes. -/
namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real
noncomputable section

private theorem weight {x y : ℝ} (h : 0 < x) (l : x ≤ y) (u : y ≤ 1) : |log y| ≤ |log x| := by
  rw [abs_of_nonpos (log_nonpos (h.le.trans l) u),abs_of_nonpos (log_nonpos h.le (l.trans u))]
  exact neg_le_neg (log_le_log h l)

private theorem algebra {X C A B N P L R Y δ : ℝ} {k : ℕ} (hx : 1 ≤ X)
    (ha : 0 < A) (hp : 0 ≤ P) (hl : P ≤ L)
    (hy : 0 ≤ Y) (r : R^2 ≤ C*X^k*N^2*P*L)
    (upper : Y ≤ (A*N*P+B*X*R)*(32*δ)) :
    Y^2 ≤ (2*32^2*(A^2+B^2*C))*X^(k+2)*δ^2*N^2*P*L := by
  have px : 0 < X := by linarith
  have fst : (A*N*P)^2 ≤ A^2*N^2*(P*L)*X^(k+2) := by
    rw [mul_pow,mul_pow]
    apply le_trans _ (le_mul_of_one_le_right (by have := hp.trans hl; positivity) (one_le_pow₀ hx (n:=k+2)))
    rw [sq P]; gcongr
  have snd := mul_le_mul_of_nonneg_left r (sq_nonneg (B*X))
  apply (pow_le_pow_left₀ hy upper 2).trans
  rw [mul_pow]
  apply (mul_le_mul_of_nonneg_right (show (A*N*P+B*X*R)^2 ≤ 2*((A*N*P)^2+(B*X)^2*R^2) by
    linarith [sq_nonneg (A*N*P-B*X*R)]) (sq_nonneg _)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (add_le_add fst snd) (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)).trans_eq
  rw [pow_add]; ring

theorem terminal_of_masked (h : Masked) : TerminalBound := by
  obtain ⟨φ,C,k,pc,n,m,z₀,out,H⟩ := h
  obtain ⟨A,pa,I⟩ := initial_count
  have r2 : 0 < log 2 := log_pos (by norm_num)
  let B := 1+1/log 2
  have pb : 0 < B := by unfold B; positivity
  refine ⟨2*32^2*(A^2+B^2*C),k+2,by positivity,?_⟩
  rintro S δ l P L unit hd dl ll pp pl nl point line ⟨g,hg⟩
  have hl : 0 < l := by linarith
  have hg' (p) (hp : p ∈ S) := (hg p hp).1
  let J := marked S l g φ
  have start : J l / l ≤ A*S.card*P := by
    rw [div_le_iff₀ hl,show A*(S.card:ℝ)*P*l = ∑ _p ∈ S, A*P*l by rw [sum_const,nsmul_eq_mul]; ring]
    apply sum_le_sum; intro p hp
    apply le_trans _ (I S l P unit hl ll (point l (by linarith) le_rfl) p hp (g p) (hg' p hp))
    rw [← sum_boole]; apply sum_le_sum; intro q _
    split_ifs with u v v
    · exact m _
    · have t := (mask hl (hg' p hp) q).2 u
      apply le_of_eq; apply out; rw [abs_div,abs_of_pos hl,one_le_div hl]; by_contra! w
      exact v ⟨w.le,by linarith⟩
    · norm_num
    · exact le_rfl
  obtain ⟨b,db,bl,e,de,ed,D⟩ := drop (show (0:ℝ) < 32*δ by positivity) dl ll (fun w => -J w)
  have pe : 0 < e := by linarith
  have bd : δ ≤ b := by linarith
  have b0 := hd.trans_le bd
  have stop : contacts S δ ≤ J e := by
    apply sum_le_sum; intro p hp; rw [← sum_boole]; apply sum_le_sum; intro q hq
    split_ifs with u v v
    · exact le_of_eq (z₀ _ (by rw [abs_div,abs_of_pos pe,div_le_iff₀ pe]; linarith)).symm
    · exact (v ((mask hl (hg' p hp) q).1 ((hg p hp).2 q hq u))).elim
    · exact n _
    · exact le_rfl
  let R := |(J b - 2*J (b/2))/b|
  have nr : 0 ≤ R := abs_nonneg _
  let X := 1+|log δ|
  have ub : budget (32*δ) ≤ B*X := by
    unfold budget B X
    have t := div_le_div_of_nonneg_right (weight hd (by linarith : δ ≤ 32*δ) (dl.le.trans ll)) r2.le
    rw [div_eq_mul_one_div,div_eq_mul_one_div (|log δ|)] at t; rw [div_eq_mul_one_div (|log (32*δ)|)]; linarith [abs_nonneg (log δ),one_div_pos.mpr r2]
  have up : contacts S δ ≤ (A*S.card*P+B*X*R)*(32*δ) := by
    rw [neg_div,neg_div,show -J b-2*-J (b/2) = -(J b-2*J (b/2)) by ring,neg_div,abs_neg] at D
    have l : J e/e ≤ A*S.card*P+B*X*R := by
      change -(J l / l) ≤ -(J e / e) + budget (32*δ)*R at D
      linarith [mul_le_mul_of_nonneg_right ub nr]
    have nn : 0 ≤ X := by unfold X; positivity
    exact stop.trans (((div_le_iff₀ pe).mp l).trans (mul_le_mul_of_nonneg_left ed (by positivity)))
  apply algebra (show 1 ≤ X by unfold X; exact le_add_of_nonneg_right (abs_nonneg _)) (k:=k) (X:=X) (B:=B) (R:=R) (C:=C) pa
    pp pl (contacts_nonneg (B:=S) (d:=δ)) _ up
  have h := H S g l b P L unit hg' b0 bl ll pp nl (point b bd bl) (fun r br => line r (bd.trans br))
  rw [show R = |(J b - 2*J (b/2))/b| from rfl,sq_abs,div_pow,div_le_iff₀ (by positivity)]
  have np := pp.trans pl
  apply h.trans
  calc
    _ ≤ C*X^k*b^2*S.card^2*P*L := by gcongr; exact add_le_add le_rfl (weight hd bd (bl.trans ll))
    _ = _ := by ring

/-- The mask depends on the original horizontal coordinates. We may choose
an azimuth independently at every scale and still telescope exactly. -/
theorem masked : Masked := by
  obtain ⟨φ,C,k,pc,n,m,z₀,o,H⟩ := along_slices planar
  obtain ⟨D,pd,T⟩ := good_slice
  refine ⟨φ,C*D,k+1,by positivity,n,m,z₀,o,?_⟩
  intro S g l b P L u hg hb bl ll pp nl point line
  obtain ⟨a,t,ha,ht,maps,cap⟩ := T S b L u hb (bl.trans ll) nl line
  apply le_of_mul_le_mul_right _ hb
  apply (H S g l b P a t u hg hb bl ll pp point ha ht maps).trans
  apply (mul_le_mul_of_nonneg_left cap (by positivity)).trans_eq
  rw [pow_succ]; ring

theorem terminal_bound : TerminalBound := terminal_of_masked masked

#print axioms masked
#print axioms terminal_bound
end
end ObjectiveTransport.Triple.CPZProof.Slice
