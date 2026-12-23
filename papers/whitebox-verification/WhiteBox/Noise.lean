import WhiteBox.Simplex

/-! Interpolate a colliding frame with independent coordinates. This makes
both the interference and the measurement-noise constants sharp jointly. -/

namespace WhiteBox
noncomputable section
variable {F D : Type} [Fintype F] [Fintype D] [DecidableEq F]
  {A : F → Vec D} {μ ν a : ℝ} {k : ℕ}

/-- Preserve a fraction `a` of the Gram matrix and add `1−a` of the identity. -/
def liftFrame (A : F → Vec D) (a : ℝ) (i : F) : Vec (D ⊕ F)
  | .inl j => Real.sqrt a * A i j
  | .inr j => if i = j then Real.sqrt (1-a) else 0

theorem lift_dot (ha : 0 ≤ a) (hb : a ≤ 1) (i j : F) :
    dot (liftFrame A a i) (liftFrame A a j) = a * dot (A i) (A j) + if i = j then 1-a else 0 := by
  rw [dot,Fintype.sum_sum_type,dot,Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro t _
    simp only [liftFrame]
    rw [mul_mul_mul_comm,← pow_two,Real.sq_sqrt ha]
  · rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · by_cases he : i = j
      · simp [liftFrame,he,← pow_two,Real.sq_sqrt (sub_nonneg.mpr hb)]
      · simp [liftFrame,he,Ne.symm he]
    · intro t _ ht
      simp [liftFrame,Ne.symm ht]

theorem lift_coherent (h : Coherent A μ) (ha : 0 ≤ a) (hb : a ≤ 1) :
    Coherent (liftFrame A a) (a*μ) := by
  refine ⟨mul_nonneg ha h.nonneg,fun i => ?_,fun i j hij => ?_⟩
  · rw [lift_dot ha hb,h.unit,if_pos rfl]; ring
  · rw [lift_dot ha hb,if_neg hij,add_zero,abs_mul,abs_of_nonneg ha]
    exact mul_le_mul_of_nonneg_left (h.cross _ _ hij) ha

private theorem lift_score (ha : 0 ≤ a) (hb : a ≤ 1) (t : Finset F) (i : F) :
    dot (liftFrame A a i) (encode (liftFrame A a) t) = a * dot (A i) (encode A t) +
      if i ∈ t then 1-a else 0 := by
  simp only [dot_encode,lift_dot ha hb,Finset.sum_add_distrib,Finset.mul_sum,Finset.sum_ite_eq]

private theorem lift_half (ha : 0 ≤ a) (hb : a ≤ 1) (hd : 1-a ≤ 2*ν) {t u : Finset F}
    (he : encode A t = encode A u) :
    Cell (liftFrame A a) ν t ((1/2:ℝ) • (encode (liftFrame A a) t + encode (liftFrame A a) u)) := by
  intro i
  have lin (v z y : Vec (D ⊕ F)) : dot v ((1/2:ℝ) • (z + y)) = (dot v z + dot v y)/2 := by
    simp only [dot,Pi.smul_apply,smul_eq_mul,Pi.add_apply,mul_left_comm _ (1/2:ℝ),
      mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
    ring
  rw [lin,lift_score ha hb,lift_score ha hb,he]
  apply abs_le.mpr
  by_cases ht : i ∈ t <;> by_cases hu : i ∈ u <;> simp only [ht,hu,if_true,if_false] <;>
    constructor <;> linarith

/-- A common physical input, not a pair of incompatible score observations. -/
theorem noisy_collision (hk : 0 < k) (hμ : 0 ≤ μ) (hν : 0 ≤ ν)
    (gap : 1 ≤ (2*(k:ℝ)-1)*μ + 2*ν) :
    ∃ (F D : Type) (_ : Fintype F) (_ : Fintype D) (A : F → Vec D), Coherent A μ ∧
      ∃ (t u : Pattern F k) (z : Vec D), t ≠ u ∧ Cell A ν t.val z ∧ Cell A ν u.val z := by
  obtain ⟨A,h,t,u,hne,_,he⟩ := boundary_collision hk
  have hp : 0 < 2*(k:ℝ)-1 := by
    have h' : (1:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  let a := min 1 ((2*(k:ℝ)-1)*μ)
  have ha : 0 ≤ a := le_min zero_le_one (mul_nonneg hp.le hμ)
  have hb : a ≤ 1 := min_le_left ..
  have hd : 1-a ≤ 2*ν := sub_le_comm.mp (show 1-2*ν ≤ a from le_min (by linarith) (by linarith))
  have hm : a * (1/(2*(k:ℝ)-1)) ≤ μ := by
    rw [← mul_div_assoc,mul_one,div_le_iff₀ hp,mul_comm μ]
    exact min_le_right ..
  have hl := lift_coherent h ha hb
  refine ⟨_,_,inferInstance,inferInstance,liftFrame A a,
    ⟨hμ,hl.unit,fun i j hij => (hl.cross _ _ hij).trans hm⟩, t,u,_,hne,lift_half ha hb hd he,?_⟩
  rw [add_comm]
  exact lift_half ha hb hd he.symm

/-- Uniform recovery of every noisy binary support, by an arbitrary decoder.
The tied threshold decoder reaches the optimum, including the strict endpoint. -/
theorem robust_decoding (hk : 0 < k) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    (∀ (F D : Type) [Fintype F] [Fintype D] (A : F → Vec D), Coherent A μ →
      ∃ decode : Vec D → Finset F, ∀ t : Finset F, t.card ≤ k → ∀ z, Cell A ν t z → decode z = t) ↔
      (2*(k:ℝ)-1)*μ + 2*ν < 1 := by
  classical
  constructor
  · intro all
    by_contra! hm
    obtain ⟨F',D',if',id',A',ha,t,u,z,hne,ht,hu⟩ := noisy_collision hk hμ hν hm
    obtain ⟨dec,hd⟩ := all _ _ A' ha
    exact hne (Subtype.ext ((hd _ t.property.le z ht).symm.trans (hd _ u.property.le z hu)))
  · intro hm F D _ _ A ha
    refine ⟨fun z => Finset.univ.filter (fun i => detect A (k*μ+ν) z i = 1),fun t ht z hz => ?_⟩
    ext i
    have hi := recover ha hm ht hz i
    by_cases he : i ∈ t <;> simp [hi,he]

end
end WhiteBox
