import Approx.Roof
import Approx.SweepConflict

/-! # A distinguished label at the reciprocal threshold

Split its incidence evenly among all ordinary labels. They now give
n−1 coordinates with constant sum. Recover its own incidence as the
highest possible at this projection. This works for every list size.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Tilt
open Targets Signs Roof

variable {Y A : Type*} [Fintype Y] [Fintype A] {k : ℕ} {ε K : ℝ}
  {R : A → Vector Y →ₗ[ℝ] ℝ}

abbrev Rest (z : Y) := {i : Y // i ≠ z}

theorem size [DecidableEq Y] (z : Y) : Fintype.card (Rest z) = Fintype.card Y - 1 := by
  have h : Fintype.card (Rest z) + 1 = Fintype.card Y := Fintype.card_option.symm.trans
    (Fintype.card_congr (Equiv.optionSubtypeNe z))
  omega

def unit (R : A → Vector Y →ₗ[ℝ] ℝ) (y : Y) (a : A) := R a (Pi.single y 1)

def bias (z y : Y) := if y = z then 0 else Tent.avg (Rest z)

def boost (R : A → Vector Y →ₗ[ℝ] ℝ) (z y : Y) (a : A) := unit R y a + bias z y * unit R z a

omit [Fintype A] in
theorem conserve (z : Y) [Nonempty (Rest z)] (a : A) (h : ∑ i, unit R i a = K) :
    ∑ i : Rest z, boost R z i a = K := by
  rw [← (Equiv.optionSubtypeNe z).sum_comp (fun i => unit R i a), Fintype.sum_option] at h
  simp only [Equiv.optionSubtypeNe_none,Equiv.optionSubtypeNe_some] at h
  have he (i : Rest z) : bias z i = Tent.avg (Rest z) := if_neg i.property
  simp only [boost,he,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_assoc,
    show (Fintype.card (Rest z):ℝ) * Tent.avg (Rest z) = 1 from Tent.mass,one_mul]
  exact (add_comm ..).trans h

theorem tilt (z : Y) [Nonempty (Rest z)] (hK : K ≠ 0) (ht : ∀ a, ∑ i, unit R i a = K) :
    ∃ T : Vector A →ₗ[ℝ] Coord (Fintype.card Y - 2),
      aligned T (expect (unit R z)) (boost R z) := by
  obtain ⟨F,g,_,hF⟩ := reconstruction (Y := Rest z)
  let B := boost R z
  let U : Vector A →ₗ[ℝ] Vector (Rest z) := LinearMap.pi fun i => expect (B i)
  let V := K⁻¹ • U
  have hV (w) (hw : w ∈ stdSimplex ℝ A) : ∑ i, V w i = 1 := by
    change ∑ i : Rest z, K⁻¹ * expect (B i) w = 1
    simp only [eval,← mul_sum]
    rw [sum_comm]
    simp only [← sum_mul,show ∀ a, ∑ i : Rest z, B i a = K from fun a => conserve z a (ht a),
      ← mul_sum,hw.2,mul_one,inv_mul_cancel₀ hK]
  rw [show Fintype.card Y - 2 = Fintype.card (Rest z)-1 by rw [size]; omega]
  refine ⟨F.comp V,fun w hw v hv he hh y => ?_⟩
  by_cases hy : y = z
  · subst y
    have hz : boost R z z = unit R z := by ext a; simp [boost,bias]
    rw [hz]; exact hh
  have hu : V w = V v := (hF _ (hV _ hw)).symm.trans ((congrArg g he).trans (hF _ (hV _ hv)))
  have hh' : K⁻¹ * expect (B y) w = K⁻¹ * expect (B y) v := congrFun hu ⟨y,hy⟩
  exact (mul_left_cancel₀ (inv_ne_zero hK) hh').le

omit [Fintype A] in
theorem close (z : Y) [Nonempty (Rest z)] (h : Tent.avg (Rest z) ≤ ε)
    (hu : ∀ a, 0 ≤ unit R z a ∧ unit R z a ≤ 1) (p : Law Y) (a : A) :
    R a p.val ≤ reward (boost R z) p a ∧ reward (boost R z) p a ≤ R a p.val + ε := by
  have lo (y : Y) : 0 ≤ bias z y := by
    unfold bias; split; exact le_rfl; exact (one_div_pos.mpr Tent.size_pos).le
  have hi (y : Y) : bias z y ≤ ε := by
    unfold bias; split; exact le_trans (one_div_pos.mpr Tent.size_pos).le h; exact h
  have he : reward (boost R z) p a = R a p.val + ∑ y, p.val y * (bias z y * unit R z a) := by
    simp only [reward,boost,mul_add,sum_add_distrib,unit,sum_basis]
  rw [he]
  refine ⟨le_add_of_nonneg_right (sum_nonneg (fun y _ => mul_nonneg (p.property.1 y)
    (mul_nonneg (lo y) (hu a).1))),add_le_add_right ?_ _⟩
  apply (sum_le_sum (s := univ) (fun y _ => mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_right (lo y) (hu a).2).trans (hi y)) (p.property.1 y))).trans_eq
  rw [← sum_mul,p.property.2,one_mul]

theorem reduce [Nonempty A] (z : Y) (hn : 2 ≤ Fintype.card Y) (hK : K ≠ 0)
    (ht : ∀ a, ∑ i, unit R i a = K) (hu : ∀ a, 0 ≤ unit R z a ∧ unit R z a ≤ 1)
    (hε : 0 ≤ ε) (hr : 1 ≤ ((Fintype.card Y-1:ℕ):ℝ)*ε) : dim R hε ≤ Fintype.card Y - 2 := by
  let _ : Nonempty (Rest z) := Fintype.card_pos_iff.mp (by rw [size]; omega)
  have hs : Tent.avg (Rest z) ≤ ε := (div_le_iff₀' Tent.size_pos).mpr
    (by rw [Tent.size,size]; exact hr)
  obtain ⟨T,hT⟩ := tilt z hK ht
  refine minimal hε (certify hT (fun p a ha b => ?_))
  linarith [(close z hs hu p b).1,ha b,(close z hs hu p a).2]

variable [Nonempty Y] [Nonempty (ListK Y k)]

omit [Fintype Y] [Nonempty Y] [Nonempty (ListK Y k)] in
theorem atom (i : Y) (a : ListK Y k) : unit (Slate.gain Y k) i a = if i ∈ a.val then 1 else 0 := by
  simp [unit,Slate.value,Pi.single_apply]

theorem trivial_size (hε : 0 ≤ ε) (hk : k = 0 ∨ k = Fintype.card Y) :
    dim (Slate.gain Y k) hε = 0 := by
  let a : ListK Y k := Classical.arbitrary _
  refine (zero_iff hε).mpr ⟨a,fun b i => ?_⟩
  have he : b = a := by
    apply Subtype.ext
    rcases hk with h | h
    · exact (card_eq_zero.mp (b.property.trans h)).trans (card_eq_zero.mp (a.property.trans h)).symm
    exact (eq_univ_of_card _ (b.property.trans h)).trans (eq_univ_of_card _ (a.property.trans h)).symm
  rwa [he,sub_self]

theorem drop (hk : 0 < k) (hn : k < Fintype.card Y) (hε : 0 ≤ ε)
    (hr : 1 ≤ ((Fintype.card Y-1:ℕ):ℝ)*ε) : dim (Slate.gain Y k) hε ≤ Fintype.card Y - 2 := by
  refine reduce (K := (k:ℝ)) (Classical.arbitrary Y) (by omega) (by positivity) ?_ ?_ hε hr
  · intro a; simp [atom,a.property]
  intro a; rw [atom]; split <;> norm_num

/-- The threshold includes equality in the lower-dimensional regime. -/
theorem first (hk : 0 < k) (hn : k < Fintype.card Y) (hε : 0 ≤ ε) :
    dim (Slate.gain Y k) hε = Fintype.card Y-1 ↔ ((Fintype.card Y-1:ℕ):ℝ)*ε < 1 := by
  refine ⟨fun h => lt_of_not_ge fun hr => ?_,Sweep.full hk hn hε⟩
  have := drop hk hn hε hr; omega

end ConvexReports.Approx.Tilt
