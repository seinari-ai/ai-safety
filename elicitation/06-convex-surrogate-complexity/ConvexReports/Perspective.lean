import ConvexReports.Basic

/-!
# One extra coordinate for a Bayes value

A finite convex extension of the perspective suffices. The optimizer is at a
positive scale, but all real scales must pass the regret bound.
-/

noncomputable section
open Set
namespace ConvexReports.Scale

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Agreement with the perspective is required at positive scale. -/
structure Extension (F : E × ℝ → ℝ) : Prop where
  convex : ConvexOn ℝ univ F
  scales : ∀ x : E, ∀ t : ℝ, 0 < t → F (t • x,t) = t * F (x,1)

variable {F : E × ℝ → ℝ} {q : E} {B : ℝ}

/-- A minimum of the slice gives a linear lower bound globally, including
negative and zero scales. Midpoint interpolation avoids a domain restriction. -/
theorem floor (h : Extension F) (hq : ∀ x, F (q,1) ≤ F (x,1)) (z : E × ℝ) :
    z.2 * F (q,1) ≤ F z := by
  have hp (x : E × ℝ) (ht : 0 < x.2) : x.2 * F (q,1) ≤ F x := by
    have hh := h.scales (x.2⁻¹ • x.1) x.2 ht
    rw [smul_inv_smul₀ ht.ne',Prod.mk.eta] at hh
    exact (mul_le_mul_of_nonneg_left (hq _) ht.le).trans_eq hh.symm
  by_cases ht : 0 < z.2
  · exact hp z ht
  let w := ((1-z.2) • q,1-z.2)
  have hw : F w = (1-z.2) * F (q,1) := h.scales _ _ (by linarith)
  let m := (1/2 : ℝ) • z + (1/2 : ℝ) • w
  have hm : m.2 = 1/2 := by simp [m,w]; ring
  have hc : F m ≤ (1/2) * F z + (1/2) * F w :=
    h.convex.2 (mem_univ z) (mem_univ w) (by norm_num) (by norm_num) (by norm_num)
  have hk := hp m (by rw [hm]; norm_num)
  rw [hm] at hk
  rw [hw] at hc
  linarith

def lift (B : ℝ) (F : E × ℝ → ℝ) (z : E × ℝ) : ℝ := F z + (z.2-B)^2/2

def report (B g : ℝ) (q : E) : E × ℝ := ((B-g) • q,B-g)

def decode (B : ℝ) (z : E × ℝ) : ℝ := B-z.2

theorem convex (B : ℝ) (h : ConvexOn ℝ univ F) : ConvexOn ℝ univ (lift B F) := by
  refine h.add (g := fun z => (z.2-B)^2/2) ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb hab
  simp only [Prod.snd_add,Prod.smul_snd,smul_eq_mul]
  rw [show b = 1-a by linarith]
  have hh := mul_nonneg (mul_nonneg ha (show 0 ≤ 1-a by linarith)) (sq_nonneg (x.2-y.2))
  linarith

/-- The excess risk controls the squared estimation error with constant 2. -/
theorem regret (h : Extension F) (hq : ∀ x, F (q,1) ≤ F (x,1)) (hB : F (q,1) < B)
    (z : E × ℝ) : (decode B z - F (q,1))^2 / 2 ≤
      lift B F z - lift B F (report B (F (q,1)) q) := by
  simp only [decode, lift, report, h.scales q _ (sub_pos.mpr hB)]
  linarith [floor h hq z]

/-- Complete optimizer description, allowing multiple optimal base reports. -/
theorem optimal (h : Extension F) (hq : ∀ x, F (q,1) ≤ F (x,1)) (hB : F (q,1) < B)
    (z : E × ℝ) : (∀ w, lift B F z ≤ lift B F w) ↔
      ∃ x, F (x,1) = F (q,1) ∧ z = report B (F (q,1)) x := by
  let r := report B (F (q,1)) q
  constructor
  · intro hz
    have he : decode B z - F (q,1) = 0 := by
      by_contra hn
      linarith [sq_pos_of_ne_zero hn,regret h hq hB z,hz (report B (F (q,1)) q)]
    have ht : z.2 = B-F (q,1) := by unfold decode at he; linarith
    have hp := sub_pos.mpr hB
    let x := (B-F (q,1))⁻¹ • z.1
    have hx : z = report B (F (q,1)) x := Prod.ext (smul_inv_smul₀ hp.ne' z.1).symm ht
    refine ⟨x,le_antisymm ?_ (hq x),hx⟩
    have hl := hz r
    rw [hx] at hl
    simp only [lift,r,report,h.scales _ _ hp,add_le_add_iff_right] at hl
    exact le_of_mul_le_mul_left hl hp
  · rintro ⟨x,hx,rfl⟩ w
    have he : lift B F (report B (F (q,1)) x) = lift B F r := by
      simp only [lift,r,report,h.scales _ _ (sub_pos.mpr hB),hx]
    rw [he]
    exact sub_nonneg.mp ((by positivity : 0 ≤ (decode B w - F (q,1))^2 / 2).trans
      (regret h hq hB w))

end ConvexReports.Scale
