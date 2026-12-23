module

public import BSG.RecoverPoly
public import BSG.RecoverProof

/-! A system of n rows leaves at least one of n+1 open slack intervals empty.
At that scale the equation correction fixes every tight row and moves every
loose row by at most its slack. The exponent 7 is uniform in the input point. -/

@[expose] public section
namespace BSG
namespace Correction
open Groundwork Matrix

variable {rs : List Row} {x : List ℚ} {r : Row} {i : ℕ}

private def size (rs : List Row) : ℚ := 2 ^ (len rs + 2)

private theorem size_len (rs : List Row) : (len rs : ℚ) + 2 ≤ size rs := by
  unfold size; exact_mod_cast (@Nat.lt_two_pow_self (len rs + 2)).le

private theorem size_two (rs : List Row) : 2 ≤ size rs := by
  have := size_len rs; linarith [Nat.cast_nonneg (α := ℚ) (len rs)]

private theorem size_mono {l : ℕ} (h : l ≤ len rs) : (2 : ℚ)^l ≤ size rs :=
  pow_le_pow_right₀ (by norm_num) (by omega)

private theorem radius_pos (rs : List Row) (i : ℕ) : 0 < radius 6 rs i := by
  unfold radius; positivity

private theorem radius_anti (rs : List Row) : Antitone (radius 6 rs) := by
  intro i j h
  exact one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_left _ h))

private theorem radius_gap (rs : List Row) (i : ℕ) :
    size rs ^ (8*(rs.length+1)+8) * radius 6 rs (i+1) ≤ radius 6 rs i := by
  let L := len rs + 2
  have hL : 2 ≤ L := by unfold L; omega
  have h4 : 16 ≤ L^4 := Nat.pow_le_pow_left hL 4
  have h : 8*(rs.length+1)+8 ≤ L^5 := by
    have hl : rs.length + 2 ≤ L := Nat.add_le_add_right (length_le_len rs) _
    rw [pow_succ]
    exact (show 8*(rs.length+1)+8 ≤ 16*L by omega).trans (Nat.mul_le_mul_right _ h4)
  have h6 : L*(8*(rs.length+1)+8) ≤ L^6 := by
    rw [pow_succ']; exact Nat.mul_le_mul_left L h
  unfold size radius
  rw [← pow_mul, Nat.mul_succ ((len rs + 2)^6) i, pow_add _ (_ * i), ← mul_div_assoc, mul_one,
    div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm (_ ^ (_ * i) : ℚ)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) h6) (by positivity)

private theorem radius_small (rs : List Row) (i : ℕ) :
    size rs ^ (8*(rs.length+1)+2) * radius 6 rs (i+1) < 1 := by
  have hd : 1 < size rs := by linarith [size_two rs]
  have h := mul_lt_mul_of_pos_right (pow_lt_pow_right₀ hd
    (show 8*(rs.length+1)+2 < 8*(rs.length+1)+8 by omega)) (radius_pos rs (i+1))
  exact ((h.trans_le (radius_gap rs i)).trans_le (radius_anti rs (Nat.zero_le i))).trans_eq
    (by simp [radius])

private theorem precision (hi : i ≤ rs.length) :
    1 / (2 : ℚ)^((len rs + 2)^7) ≤ radius 6 rs (i+1) := by
  apply one_div_le_one_div_of_le (by positivity)
  apply pow_le_pow_right₀ (by norm_num)
  rw [pow_succ (len rs + 2) 6]
  exact Nat.mul_le_mul_left _ (by have := length_le_len rs; omega)

private theorem row_exists (h : r ∈ rs) : ∃ l : Fin rs.length, row rs l = r := by
  obtain ⟨l,rfl⟩ := List.mem_iff_get.mp h
  exact ⟨l, by simp [row]⟩

private theorem gap (rs : List Row) (x : List ℚ) :
    ∃ i ≤ rs.length, ∀ r ∈ rs, r.2 - rowEval r x ≤ radius 6 rs (i+1) ∨
      radius 6 rs i ≤ r.2 - rowEval r x := by
  by_contra! h
  let s := fun l : Fin rs.length => (row rs l).2 - rowEval (row rs l) x
  have ex (i : Fin (rs.length+1)) : ∃ l, radius 6 rs (i+1) < s l ∧ s l < radius 6 rs i := by
    obtain ⟨r, hr, ha, hb⟩ := h i (by omega)
    obtain ⟨l,rfl⟩ := row_exists hr
    exact ⟨l,ha,hb⟩
  choose f hf using ex
  obtain ⟨a,b,hab,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have ord (i j : Fin (rs.length+1)) (hlt : i < j) (eq : f i = f j) : False := by
    have hu := (hf j).2.trans_le (radius_anti rs (show i.val+1 ≤ j.val from hlt))
    rw [← eq] at hu
    exact (hf i).1.not_ge hu.le
  exact (lt_or_gt_of_ne hab).elim (fun t => ord a b t heq) (fun t => ord b a t heq.symm)

private theorem coeff_bound (hr : r ∈ rs) (h : r.1.length = x.length) (l : Fin x.length) :
    |val r.1 l| ≤ size rs := by
  refine (abs_le_two_pow_len _).trans (size_mono ((len_le_of_mem (val_mem h l)).trans ?_))
  refine le_trans ?_ (len_le_of_mem hr)
  obtain ⟨a,b⟩ := r; rw [len_pair]; simp; omega

private theorem factor_bound (hr : r ∈ rs) (x : List ℚ) (δ : ℚ) :
    (factor x δ r : ℚ) ≤ size rs := by
  unfold factor; split
  · exact (show (scale r : ℚ) ≤ 2^len r by exact_mod_cast scale_bound r).trans
      (size_mono (len_le_of_mem hr))
  · simp [size]

private theorem feasible (hr : ∀ r ∈ rs, r.1.length = x.length) (hne : rs ≠ [])
    (hx : Fits rs x (1 / 2 ^ ((len rs + 2) ^ 7))) :
    ∃ y ∈ choices 6 rs x, Fits rs y 0 := by
  obtain ⟨i,hi,hgap⟩ := gap rs x
  let δ := radius 6 rs (i+1)
  let D := size rs
  have hd : 2 ≤ D := size_two rs
  have h0 : 0 ≤ D := by linarith
  have hδ : 0 < δ := radius_pos rs _
  have hn : (rs.length : ℚ) + 1 ≤ D := by
    have hl : (rs.length : ℚ) ≤ len rs := by exact_mod_cast length_le_len rs
    linarith [size_len rs, show D = size rs from rfl]
  have hm : (x.length : ℚ) ≤ D := by
    obtain ⟨r,hh⟩ := List.exists_mem_of_ne_nil rs hne
    have hl := len_le_of_mem hh
    have hc := hr r hh
    have ht := length_le_len r.1
    rw [show len r = len r.1 + len r.2 + 2 from len_pair ..] at hl
    refine le_trans ?_ (size_len rs)
    exact_mod_cast (show x.length ≤ len rs + 2 by omega)
  have ha (a : Fin rs.length) (l : Fin x.length) : |system rs x δ a l| ≤ D^2 := by
    have ht := row_mem rs a
    rw [system_apply hr, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), pow_two]
    exact mul_le_mul (factor_bound ht x δ) (coeff_bound ht (hr _ ht) l) (abs_nonneg _) h0
  have he (a : Fin rs.length) : |residual rs x δ a| ≤ D*δ := by
    unfold residual err; dsimp only
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    by_cases ht : |(row rs a).2 - rowEval (row rs a) x| ≤ δ
    · exact mul_le_mul (factor_bound (row_mem rs a) x δ) ht (abs_nonneg _) h0
    · rw [abs_le] at ht
      rw [factor, ite_eq_right ht, Nat.cast_zero, zero_mul]; positivity
  obtain ⟨j,hj,hsol,hmove⟩ := solve_near (system_whole rs x δ) (rhs_whole rs x δ)
    (residual_eq hr δ) hd hn hm ha hδ he (radius_small rs i)
  let y := candidate rs x δ j
  have hy : y.length = x.length := candidate_length ..
  have hv : vec x.length y = vec x.length x + move (system rs x δ) (residual rs x δ) j :=
    candidate_vec ..
  refine ⟨y, List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
    List.mem_map.mpr ⟨j,List.mem_range.mpr (by omega),rfl⟩⟩), ?_⟩
  intro r h
  rw [add_zero]
  rcases hgap r h with ht | hl
  · have low : -δ ≤ r.2 - rowEval r x := by
      have hp : 1 / (2 : ℚ)^((len rs + 2)^7) ≤ δ := precision hi
      linarith [hx r h]
    have hf : factor x δ r = scale r := ite_eq_left ⟨low, ht⟩
    have hs : system rs x δ *ᵥ vec x.length y = rhs rs x δ := by
      rw [hv, Matrix.mulVec_add, hsol, residual_eq hr, add_sub_cancel]
    obtain ⟨a,rfl⟩ := row_exists h
    have hh := congrFun hs a
    rw [system_eval hr δ hy, rhs, hf] at hh
    exact le_of_eq (mul_left_cancel₀ (by exact_mod_cast (scale_pos (row rs a)).ne') hh)
  · have hu (l : Fin x.length) : |vec x.length y l - vec x.length x l| ≤
        D^(8*(rs.length+1)+6)*δ := by
      rw [hv, Pi.add_apply, add_sub_cancel_left]; exact hmove l
    have hz := dot_bound hm h0 (by positivity) (coeff_bound h (hr _ h)) hu
    have hb : rowEval r y - rowEval r x ≤ radius 6 rs i := by
      rw [eval_sum (hr _ h) hy, eval_sum (hr _ h) rfl, ← Finset.sum_sub_distrib]
      simp only [← mul_sub]
      refine (le_abs_self _).trans (hz.trans (le_trans ?_ (radius_gap rs i)))
      change _ ≤ D^(8*(rs.length+1)+8)*δ
      exact le_of_eq (by ring)
    linarith

private theorem run_spec (hr : ∀ r ∈ rs, r.1.length = x.length)
    (hx : Fits rs x (1 / 2 ^ ((len rs + 2) ^ 7))) :
    (run 6 (rs,x)).length = x.length ∧ Fits rs (run 6 (rs,x)) 0 := by
  let good := (choices 6 rs x).filter fun y => rs.all fun r => decide (rowEval r y ≤ r.2)
  have ex : ∃ y ∈ choices 6 rs x, Fits rs y 0 := by
    by_cases h : rs = []
    · subst rs; exact ⟨x,List.mem_cons_self .., by simp [Fits]⟩
    exact feasible hr h hx
  obtain ⟨y,hy,hf⟩ := ex
  have hmem : y ∈ good := List.mem_filter.mpr ⟨hy, List.all_eq_true.mpr fun r h =>
    decide_eq_true (by simpa using hf r h)⟩
  have hhead : run 6 (rs,x) ∈ good := by
    change good.headD x ∈ good
    generalize good = l at hmem ⊢
    cases l <;> simp_all [List.headD]
  obtain ⟨hc,hg⟩ := List.mem_filter.mp hhead
  constructor
  · rcases List.mem_cons.mp hc with he | he
    · rw [he]
    obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp he
    obtain ⟨j, _, hj⟩ := List.mem_map.mp hi
    rw [← hj, candidate_length]
  · intro r h
    rw [add_zero]; exact of_decide_eq_true (List.all_eq_true.mp hg r h)

end Correction

theorem exists_recovery : ∃ k recover, Recovery k recover :=
  ⟨7, Correction.run 6, Correction.poly_run 6, fun _ _ hr hx => Correction.run_spec hr hx⟩

end BSG
