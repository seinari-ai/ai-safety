import WhiteBox.Frames
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

/-! Sharpness of the coherence threshold for binary sparse superposition.
Construct a signed regular simplex in actual d coordinates. -/

namespace WhiteBox
noncomputable section

variable {d k : ℕ} {μ : ℝ}

private def radius (d : ℕ) := Real.sqrt ((d:ℝ)+1)
private def offset (d : ℕ) := (radius d + 1) / d

private def raw (d : ℕ) : Option (Fin d) → Vec (Fin d)
  | none => fun _ => 1
  | some i => fun j => (if j = i then radius d else 0) - offset d

def simplex (d : ℕ) (i : Option (Fin d)) : Vec (Fin d) :=
  fun j => raw d i j / Real.sqrt d

private theorem offset_id (hd : 0 < d) : (radius d - 1) * offset d = 1 := by
  have hr : radius d ^ 2 = d + (1:ℝ) := Real.sq_sqrt (by positivity)
  have hp : 0 < (d:ℝ) := by positivity
  rw [offset,← mul_div_assoc,div_eq_iff hp.ne']
  nlinarith

private theorem sum_raw (hd : 0 < d) (i : Fin d) : ∑ j, raw d (some i) j = -1 := by
  have hp : 0 < (d:ℝ) := by positivity
  simp [raw, Finset.sum_sub_distrib,offset,mul_div_cancel₀ _ hp.ne']

private theorem gram (hd : 0 < d) (i j : Option (Fin d)) :
    dot (raw d i) (raw d j) = if i = j then (d:ℝ) else -1 := by
  cases j with
  | none =>
    cases i with
    | none => simp [dot,raw]
    | some i => simpa [dot,raw] using sum_raw hd i
  | some j =>
    have he : dot (raw d i) (raw d (some j)) =
        raw d i j * radius d - (∑ u, raw d i u) * offset d := by
      simp [dot,raw,mul_sub,Finset.sum_sub_distrib,Finset.sum_mul,mul_ite]
    rw [he]
    cases i with
    | none =>
      have hp : 0 < (d:ℝ) := by positivity
      simp [raw,offset,mul_div_cancel₀ _ hp.ne']
    | some i =>
      rw [sum_raw hd]
      have hr : radius d ^ 2 = d + (1:ℝ) := Real.sq_sqrt (by positivity)
      by_cases hij : i = j
      · subst i; simp only [raw,if_true]; nlinarith [offset_id hd]
      · simp only [raw,Option.some.injEq,if_neg hij,if_neg (Ne.symm hij)]
        nlinarith [offset_id hd]

theorem simplex_gram (hd : 0 < d) (i j : Option (Fin d)) :
    dot (simplex d i) (simplex d j) = if i = j then 1 else -(1/(d:ℝ)) := by
  have hp : 0 < (d:ℝ) := by positivity
  have he : dot (simplex d i) (simplex d j) = dot (raw d i) (raw d j) / d := by
    simp only [simplex,dot,div_mul_div_comm,← pow_two,Real.sq_sqrt hp.le]
    simp only [div_eq_mul_inv,← Finset.sum_mul]
  rw [he,gram hd]
  split <;> simp [hp.ne',neg_div]

theorem simplex_frame (hd : 0 < d) : Coherent (simplex d) (1/(d:ℝ)) where
  nonneg := by positivity
  unit i := by simp [simplex_gram hd]
  cross i j hij := by rw [simplex_gram hd,if_neg hij,abs_neg,abs_of_nonneg (by positivity)]

theorem simplex_sum (hd : 0 < d) : ∑ i, simplex d i = 0 := by
  have hp : 0 < (d:ℝ) := by positivity
  funext j
  rw [Finset.sum_apply]
  simp only [simplex,div_eq_mul_inv,← Finset.sum_mul,Fintype.sum_option]
  simp [raw,Finset.sum_sub_distrib,offset,mul_div_cancel₀ _ hp.ne']

def signedFrame {F D : Type} [DecidableEq F] (A : F → Vec D) (t : Finset F) (i : F) :=
  if i ∈ t then A i else -A i

theorem signed_coherent {F D : Type} [DecidableEq F] [Fintype D] {A : F → Vec D}
    (ha : Coherent A μ) (t : Finset F) : Coherent (signedFrame A t) μ := by
  refine ⟨ha.nonneg,fun i => ?_,fun i j hij => ?_⟩
  · by_cases hi : i ∈ t <;> simpa [signedFrame,hi,dot] using ha.unit i
  · by_cases hi : i ∈ t <;> by_cases hj : j ∈ t <;>
      simpa [signedFrame,hi,hj,dot,Finset.sum_neg_distrib] using ha.cross i j hij

/-- Two disjoint k-sets collide exactly at width 2k−1. The failure holds for
*all* decoders, even those inspecting the entire physical vector nonlinearly. -/
theorem boundary_collision (hk : 0 < k) :
    ∃ A : Option (Fin (2*k-1)) → Vec (Fin (2*k-1)), Coherent A (1/(2*(k:ℝ)-1)) ∧
      ∃ t u : Pattern (Option (Fin (2*k-1))) k,
        t ≠ u ∧ Disjoint t.val u.val ∧ encode A t.val = encode A u.val := by
  let n := 2*k-1
  have hn : 0 < n := by omega
  have hc : Fintype.card (Option (Fin n)) = 2*k := by simp; omega
  obtain ⟨t,_,ht⟩ := Finset.exists_subset_card_eq
    (s := (Finset.univ : Finset (Option (Fin n)))) (n := k) (by rw [Finset.card_univ,hc]; omega)
  have hu : tᶜ.card = k := by rw [Finset.card_compl,hc,ht]; omega
  refine ⟨signedFrame (simplex n) t, ?_,⟨t,ht⟩,⟨tᶜ,hu⟩,?_,disjoint_compl_right,?_⟩
  · have he : (n:ℝ) = 2*(k:ℝ)-1 := by
      unfold n
      rw [Nat.cast_sub (by omega)]
      simp
    rw [← he]
    exact signed_coherent (simplex_frame hn) _
  · intro he
    obtain ⟨i,hi⟩ := Finset.card_pos.mp (hk.trans_eq ht.symm)
    have he' : t = tᶜ := congrArg Subtype.val he
    exact (Finset.mem_compl.mp (he' ▸ hi)) hi
  · change encode _ t = encode _ tᶜ
    have hs := t.sum_add_sum_compl (simplex n)
    rw [simplex_sum hn] at hs
    unfold encode signedFrame
    rw [Finset.sum_ite_of_true (fun i hi => hi),
      Finset.sum_ite_of_false (fun i hi => Finset.mem_compl.mp hi), Finset.sum_neg_distrib]
    exact eq_neg_of_add_eq_zero_left hs

/-- Sharp *uniform* information threshold for arbitrary finite frames, using
binary amplitudes and supports of size at most k. The positive decoder is the
tied threshold bank, the converse quantifies over arbitrary reconstructions. -/
theorem uniform_decoding (hk : 0 < k) :
    (∀ (F D : Type) [Fintype F] [Fintype D] (A : F → Vec D), Coherent A μ →
      ∃ decode : Vec D → Finset F, ∀ t : Finset F, t.card ≤ k → decode (encode A t) = t) ↔
      (2*(k:ℝ)-1)*μ < 1 := by
  classical
  constructor
  · intro all
    by_contra! hm
    have hp : 0 < 2*(k:ℝ)-1 := by
      have h1 : (1:ℝ) ≤ k := by exact_mod_cast hk
      linarith
    obtain ⟨A,ha,t,u,hne,_,he⟩ := boundary_collision hk
    have hμ : 1/(2*(k:ℝ)-1) ≤ μ := (div_le_iff₀' hp).mpr hm
    obtain ⟨dec,hd⟩ := all _ _ A ⟨ha.nonneg.trans hμ, ha.unit, fun i j h =>
      (ha.cross i j h).trans hμ⟩
    apply hne
    exact Subtype.ext ((hd _ t.property.le).symm.trans ((congrArg dec he).trans (hd _ u.property.le)))
  · intro hm F D _ _ A ha
    refine ⟨fun z => Finset.univ.filter (fun i => detect A (k*μ+0) z i = 1),fun t ht => ?_⟩
    ext i
    have hi := recover ha (ν := 0) (by simpa using hm) ht (center_mem le_rfl _) i
    rw [add_zero] at hi
    by_cases he : i ∈ t <;> simp [hi,he]

end
end WhiteBox
