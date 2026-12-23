import ConvexReports.Panel

/-!
Scalar supporting prices. No minimum of a pure or a mixed risk is assumed.
The gap predicate uses an anchor instead of an infimum. Nonnegative masses
can be rescaled freely. This file also gives the interval argument for a
whole convex set of laws with one action mask.
-/

open Set ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign

variable {Y A : Type*}

def Gap {U : Type*} (R : U → ℝ) (f : U → A) (M : Set A) :=
  BddBelow (range R) ∧ ∃ u ε, 0 < ε ∧ ∀ v, f v ∉ M → R u + ε ≤ R v

theorem Gap.best {U : Type*} {R : U → ℝ} {f : U → A} {M : Set A}
    (h : Gap R f M) {u} (hu : ∀ v, R u ≤ R v) : f u ∈ M := by
  obtain ⟨_,v,e,he,hv⟩ := h
  by_contra hn
  exact (not_lt.mpr (hu v)) ((lt_add_of_pos_right _ he).trans_le (hv u hn))

theorem Gap.of_excess {U : Type*} {R : U → ℝ} {f : U → A} {M : Set A} (u : U)
    (h : ∀ v, R u ≤ R v) {ε : ℝ} (he : 0 < ε)
    (hh : ∀ v, f v ∉ M → R u + ε ≤ R v) : Gap R f M := by
  refine ⟨⟨R u,?_⟩,u,ε,he,hh⟩
  rintro _ ⟨v,rfl⟩
  exact h v

def Supports (F : ℝ → ℝ) (t s : ℝ) := ∀ x, F t + s * (x-t) ≤ F x

theorem exists_support {F : ℝ → ℝ} (h : ConvexOn ℝ univ F) (t : ℝ) :
    ∃ s, Supports F t s := by
  obtain ⟨g,c,hg,he⟩ := outcome_support h t
  have eg (x : ℝ) : g x = x * g 1 := by simpa using g.map_smul x (1 : ℝ)
  refine ⟨g 1, fun x => ?_⟩
  rw [← he,eg]
  exact le_trans (by rw [eg x]; linarith : c + t * g 1 + g 1 * (x-t) ≤ c + g x) (hg x)

theorem Supports.ordered {F : ℝ → ℝ} {x z p q : ℝ} (hx : Supports F x p)
    (hz : Supports F z q) (hlt : x < z) : p ≤ q := by
  apply le_of_not_gt
  intro h
  nlinarith [hx z,hz x,mul_pos (sub_pos.mpr h) (sub_pos.mpr hlt)]

theorem Supports.left {F : ℝ → ℝ} {x t s : ℝ} (h : Supports F t s)
    (hlt : x < t) (hf : F x < F t) : 0 < s := by
  by_contra! hs
  linarith [h x,mul_nonneg_of_nonpos_of_nonpos hs (sub_nonpos.mpr hlt.le)]

theorem Supports.right {F : ℝ → ℝ} {x t s : ℝ} (h : Supports F t s)
    (hlt : t < x) (hf : F x < F t) : s < 0 := by
  by_contra! hs
  linarith [h x,mul_nonneg hs (sub_nonneg.mpr hlt.le)]

/-- Crossing an excluded report produces a balancing mixture on its edge. -/
theorem crossing {F G : ℝ → ℝ} (hf : ConvexOn ℝ univ F) (hg : ConvexOn ℝ univ G)
    {x t z : ℝ} (hx : x < t) (hz : t < z) (fx : F x < F t) (gz : G z < G t) :
    ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ u, a * F t + b * G t ≤ a * F u + b * G u := by
  obtain ⟨p,hp⟩ := exists_support hf t
  obtain ⟨q,hq⟩ := exists_support hg t
  have h := hp.left hx fx
  have k := neg_pos.mpr (hq.right hz gz)
  refine ⟨-q,p,k,h,fun u => ?_⟩
  linarith [mul_le_mul_of_nonneg_left (hp u) k.le, mul_le_mul_of_nonneg_left (hq u) h.le]

section Records
variable [Fintype Y] {L : Y → ℝ → ℝ}

theorem risk_support {t : ℝ} {s : Y → ℝ} (hs : ∀ y, Supports (L y) t (s y))
    {p : Y → ℝ} (hp : ∀ y, 0 ≤ p y) : Supports (risk L p) t (∑ y, p y * s y) := by
  intro x
  simp only [risk, Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun y _ => le_trans (by ring_nf; exact le_rfl :
    p y * L y t + p y * s y * (x-t) ≤ p y * (L y t + s y * (x-t)))
    (mul_le_mul_of_nonneg_left (hs y x) (hp y))

/-- Open good sublevels need not have continuously chosen heights. -/
def Good (L : Y → ℝ → ℝ) (P : Set (Y → ℝ)) (b : (Y → ℝ) → ℝ) (t : ℝ) :=
  ∃ p ∈ P, risk L p t < b p

theorem interval (hL : ConvexLoss L) {P : Set (Y → ℝ)} (hc : Convex ℝ P)
    (hp : ∀ p ∈ P, ∀ y, 0 ≤ p y) {b : (Y → ℝ) → ℝ} (hb : ∀ p ∈ P, ∃ u, risk L p u < b p)
    {x t z : ℝ} (hx : Good L P b x) (hz : Good L P b z) (hxt : x < t) (htz : t < z) :
    Good L P b t := by
  obtain ⟨p,hpP,hx'⟩ := hx
  obtain ⟨q,hqP,hz'⟩ := hz
  by_contra h
  have hout (r) (hr : r ∈ P) : b r ≤ risk L r t :=
    le_of_not_gt fun hn => h ⟨r,hr,hn⟩
  choose s hs using fun y => exists_support (hL y) t
  let g (r : Y → ℝ) := ∑ y, r y * s y
  have ha : 0 < g p := (risk_support hs (hp p hpP)).left hxt (hx'.trans_le (hout p hpP))
  have hd : g q < 0 := (risk_support hs (hp q hqP)).right htz (hz'.trans_le (hout q hqP))
  let a := -g q / (g p - g q)
  let d := g p / (g p - g q)
  have hpos : 0 < g p - g q := sub_pos.mpr (hd.trans ha)
  have had : a+d = 1 := by unfold a d; field_simp; ring
  let r := a • p + d • q
  have hr : r ∈ P := hc hpP hqP (div_nonneg (neg_nonneg.mpr hd.le) hpos.le)
    (div_nonneg ha.le hpos.le) had
  have hzero : g r = 0 := by
    have he : g r = a * g p + d * g q := by
      simp only [g,r,Pi.add_apply,Pi.smul_apply,smul_eq_mul,add_mul,Finset.sum_add_distrib,
        mul_assoc,Finset.mul_sum]
    rw [he]; unfold a d; field_simp; ring
  obtain ⟨u,hu⟩ := hb r hr
  have hh : risk L r t + g r * (u-t) ≤ risk L r u := risk_support hs (hp r hr) u
  rw [hzero,zero_mul,add_zero] at hh
  exact hu.not_ge ((hout r hr).trans hh)

end Records
end ScalarDesign
