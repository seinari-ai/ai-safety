import Approx.Charges

/-! # A one-sided cube bound for hollow MAP prices

At a sign vector, use its two level sets and the vanishing prices of
the constant and identity matrices. With the diagonal removed the form
is affine in each coordinate, so the same bound holds on the whole cube.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Tariff
open Ball Arrange

variable {X : Type*} [DecidableEq X] [Fintype X] {F : Dual ℝ (Mat X)} {U : Mat X}

def hollow (X : Type*) [DecidableEq X] : Mat X →ₗ[ℝ] Mat X where
  toFun U i j := if i = j then 0 else U i j
  map_add' U V := by ext i j; simp; split <;> simp
  map_smul' c U := by ext i j; simp

omit [Fintype X] in
theorem diag : hollow X (eye X) = 0 := by
  ext i j; change (if i = j then 0 else eye X i j) = 0
  simp [eye,eq_comm (a := i)]

omit [Fintype X] in
theorem line (x : Vector X) (i : X) : hollow X (outer x) =
    ((2+x i)/4) • hollow X (outer (Function.update x i 2)) +
    ((2-x i)/4) • hollow X (outer (Function.update x i (-2))) := by
  ext j k
  simp only [hollow,LinearMap.coe_mk,AddHom.coe_mk,outer,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  by_cases he : j = k
  · simp [he]
  rw [if_neg he,if_neg he,if_neg he]
  by_cases hj : j = i
  · subst j; simp only [Function.update_self,Function.update_of_ne (Ne.symm he)]; ring
  by_cases hk : k = i
  · subst k; simp only [Function.update_self,Function.update_of_ne hj]; ring
  simp only [Function.update_of_ne hj,Function.update_of_ne hk]; ring

theorem corners (x : Vector X) (hx : ∀ i, x i = 2 ∨ x i = -2) :
    ∃ s : Finset X, hollow X (outer x) =
      (8:ℝ) • outer (AP.flag s) + (8:ℝ) • outer (AP.flag sᶜ) - (4:ℝ) • whole X - (4:ℝ) • eye X := by
  let s := univ.filter fun i => x i = 2
  have hs (i) : x i = if i ∈ s then 2 else -2 := by
    rcases hx i with hi|hi <;> norm_num [s,hi]
  refine ⟨s,?_⟩
  ext i j
  simp only [hollow,LinearMap.coe_mk,AddHom.coe_mk,outer,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,AP.flag,mem_compl,whole,eye,eq_comm (a := i),hs i,hs j]
  by_cases he : j = i
  · subst j; split_ifs <;> norm_num
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s <;> norm_num [hi,hj,he]

theorem Valid.corners (hf : Valid F) (x : Vector X) (hx : ∀ i, x i = 2 ∨ x i = -2) :
    F (hollow X (outer x)) ≤ 8 * Fintype.card X := by
  obtain ⟨s,he⟩ := Tariff.corners x hx
  rw [he,map_sub,map_sub,map_add]
  simp only [map_smul,smul_eq_mul,hf.trace,hf.all]
  have h : (#s:ℝ) + #sᶜ = Fintype.card X := by exact_mod_cast card_add_card_compl s
  linarith only [hf.lock s,hf.lock sᶜ,h]

theorem Valid.cube (hf : Valid F) (x : Vector X) (hx : ∀ i, |x i| ≤ 2) :
    F (hollow X (outer x)) ≤ 8 * Fintype.card X := by
  suffices hh : ∀ s : Finset X, ∀ x : Vector X, (∀ i, |x i| ≤ 2) →
      (∀ i ∉ s, x i = 2 ∨ x i = -2) → F (hollow X (outer x)) ≤ 8 * Fintype.card X from
    hh univ x hx (by simp)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun z _ hz => hf.corners z (by simpa using hz)
  | @insert i s _ ih =>
    intro z hz h
    have hm (c : ℝ) (hc : c = 2 ∨ c = -2) :
        F (hollow X (outer (Function.update z i c))) ≤ 8 * Fintype.card X := by
      apply ih
      · intro j; by_cases he : j = i
        · subst j; rcases hc with rfl|rfl <;> norm_num
        rw [Function.update_of_ne he]; exact hz j
      intro j hj
      by_cases he : j = i
      · subst j; rwa [Function.update_self]
      rw [Function.update_of_ne he]; exact h j (by simp [hj,he])
    rw [line z i,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
    have hi := abs_le.mp (hz i)
    linarith only [mul_le_mul_of_nonneg_left (hm _ (.inl rfl)) (show 0 ≤ 2 + z i by linarith),
      mul_le_mul_of_nonneg_left (hm _ (.inr rfl)) (show 0 ≤ 2 - z i by linarith)]

theorem Valid.cost (hf : Valid F) (ht : twin U) {c r : ℝ} (hr : 0 < r) (hb : bound (off U c) r) :
    |F (off U c)| ≤ 512 * Fintype.card X * r := by
  have h := dual (F.comp (hollow X)) (by rw [LinearMap.comp_apply,diag,map_zero]) hf.cube
    (off_twin ht c) hb hr
  have he : hollow X (off U c) = off U c := by
    ext i j; simp only [hollow,LinearMap.coe_mk,AddHom.coe_mk,off]; split <;> simp_all
  rw [LinearMap.comp_apply,he] at h
  exact h.trans_eq (by ring)

end ConvexReports.Approx.Tariff
