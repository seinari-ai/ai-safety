import Approx.ScaleBound

/-! # Weighted error and factor cost for the first L prefixes -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Local
open Chain Entropy AP

variable {X : Type*} [Fintype X] [DecidableEq X] {j L q m r p b w : ℕ} {ε : ℝ}

theorem exact_zero {t : ℕ} (hh : t ≤ j) : pulse j j r t = 0 ∨ t = 0 := by
  cases t with
  | zero => exact Or.inr rfl
  | succ t =>
    have he := root_abs j t
    rw [Nat.choose_eq_zero_of_lt hh,Nat.cast_zero,abs_eq_zero] at he
    exact Or.inl (by rw [pulse,he,zero_mul])

omit [Fintype X] in
theorem mask_exact (s : Small X j) (y : Finset X) :
    missed y s.val = mask j j r s y := by
  by_cases h : Disjoint s.val y
  · simp [missed,h,mask,count,disjoint_iff_inter_eq_empty.mp h,pulse,root_zero,window_zero]
  have ht : 0 < count s y := card_pos.mpr
    (Finset.nonempty_iff_ne_empty.mpr (mt disjoint_iff_inter_eq_empty.mpr h))
  have he := (exact_zero (r := r) (j := j) (t := count s y)
    ((card_le_card inter_subset_left).trans s.property)).resolve_right ht.ne'
  simp [missed,h,mask,he]

theorem drop_le (hj : 0 < j) : drop reciprocal j ≤ 1/(j:ℝ)^2 := by
  have hp : 0 < (j:ℝ) := by positivity
  rw [drop,reciprocal,reciprocal,if_neg hj.ne',if_neg (Nat.succ_ne_zero _)]
  push_cast; field_simp; linarith

theorem charge_error (hj : 0 < j) (hL : 0 < L) (hl : L < 8^(p+1)*j)
    (he : 512*(1/4:ℝ)^m ≤ ε*L) :
    drop reciprocal j * (1/4:ℝ)^(m+3*p) ≤ ε/(8*L) := by
  have hx : (L:ℝ)^2 ≤ 64*(4:ℝ)^(3*p)*(j:ℝ)^2 := by
    have ha := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ L)
      (show (L:ℝ) ≤ 8^(p+1)*j by exact_mod_cast hl.le) 2
    rw [mul_pow,pow_succ (8:ℝ),mul_pow,← pow_right_comm (8:ℝ) 2] at ha
    rw [pow_mul]; norm_num at ha ⊢; nlinarith
  apply (mul_le_mul_of_nonneg_right (drop_le hj) (by positivity : 0 ≤ (1/4:ℝ)^(m+3*p))).trans
  rw [pow_add,one_div_pow (4:ℝ) (3*p)]
  have hh := mul_le_mul_of_nonneg_left hx (show 0 ≤ 8*(1/4:ℝ)^m by positivity)
  have ha := mul_le_mul_of_nonneg_right he (show 0 ≤ (4:ℝ)^(3*p)*(j:ℝ)^2 by positivity)
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ) by positivity)
  linarith

def tick (a : Order X) (y : Finset X) (i : ℕ) := drop reciprocal (i+1) * missed y (front a (i+1))

theorem step (hj : j < L) (hL : L ≤ Fintype.card X) (hn : Fintype.card X ≤ 2^b*L)
    (hm : 0 < m) (hw : L*m ≤ w^2) (he : 512*(1/4:ℝ)^m ≤ ε*L) :
    ∃ M : Order X → Finset X → ℝ, Factor (drop reciprocal (j+1)*budget b w) M ∧
      ∀ a y, |tick a y j - M a y| ≤ ε/(8*L) := by
  obtain ⟨C,q,r,p,hc,hn',hq,hr,hs,hb,hl,hz⟩ := priced (Nat.succ_pos j) hj hn hm hw
  let S (a : Order X) : Small X (j+1) := ⟨front a (j+1),(size a (hj.trans_le hL)).le⟩
  have hd := drop_pos (j+1)
  have hh := ((mask_cost (Nat.succ_pos j) hc hn' hq hr hs).mono hb).scale _ hd.le
  refine ⟨fun a y => drop reciprocal (j+1)*mask (j+1) q r (S a) y,?_,fun a y => ?_⟩
  · obtain ⟨I,t,f,g,hf,hg,hh⟩ := hh
    exact ⟨I,t,fun a => f (S a),g,fun a => hf _,hg,fun a y => hh _ _⟩
  change |drop reciprocal (j+1)*missed y (S a).val - _| ≤ _
  rw [← mul_sub,abs_mul,abs_of_pos hd]
  have h₁ := pulse_error (Nat.succ_pos j) hq hr (S a).val y
    ((card_le_card inter_subset_left).trans (S a).property)
  have h₂ := charge_error (Nat.succ_pos j) (by omega : 0 < L) hl he
  apply le_trans _ h₂
  apply mul_le_mul_of_nonneg_left _ hd.le
  rcases hz with h|h
  · rw [h,mask_exact (r := r),sub_self,abs_zero]; positivity
  exact (abs_of_nonneg h₁.1).trans_le (h₁.2.trans_eq (by rw [h]))

theorem initial {k : ℕ} (hk : k ≤ L) (hL : L ≤ Fintype.card X) (hn : Fintype.card X ≤ 2^b*L)
    (hm : 0 < m) (hw : L*m ≤ w^2) (he : 512*(1/4:ℝ)^m ≤ ε*L) :
    ∃ M : Order X → Finset X → ℝ, Factor ((1-reciprocal (k+1))*budget b w) M ∧
      ∀ a y, |(∑ i ∈ range k, tick a y i) - M a y| ≤ k*(ε/(8*L)) := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => 0,?_,by simp⟩
    simp only [Nat.zero_add,reciprocal,if_neg one_ne_zero,Nat.cast_one,div_one,sub_self,zero_mul]
    exact Factor.const _ le_rfl
  | succ k ih =>
    obtain ⟨M,hM,heM⟩ := ih (by omega)
    obtain ⟨N,hN,heN⟩ := step hk hL hn hm hw he
    refine ⟨fun a y => M a y + N a y,(hM.add hN).mono ?_,fun a y => ?_⟩
    · unfold drop; apply le_of_eq; ring
    rw [sum_range_succ,add_sub_add_comm,Nat.cast_succ,add_mul,one_mul]
    exact (abs_add_le ..).trans (add_le_add (heM a y) (heN a y))

end ConvexReports.Approx.Local
