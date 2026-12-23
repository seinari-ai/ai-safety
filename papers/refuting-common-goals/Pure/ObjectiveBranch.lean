import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! CPZ, *Lower bounds for incidences*, §§3.8, 4.2 and 6. The limiting
branching axioms here refer to the full domain, including z < max x y. -/
namespace ObjectiveTransport.Triple.CPZProof

abbrev Profile := ℝ → ℝ → ℝ → ℝ

def D (x y z : ℝ) : Prop :=
  0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ 0 ≤ z ∧ z ≤ 1 ∧ z ≤ x+y

structure Branch (f : Profile) : Prop where
  zero : f 0 0 0 = 0
  step : ∀ {x y z X Y Z : ℝ}, D x y z → D X Y Z → x ≤ X → y ≤ Y → z ≤ Z →
    0 ≤ f X Y Z - f x y z ∧ f X Y Z - f x y z ≤ (X-x)+(Y-y)+(Z-z)
  submod : ∀ {x y z X Y Z : ℝ}, D x y z → D X Y Z → D (min x X) (min y Y) (min z Z) →
    f (max x X) (max y Y) (max z Z) + f (min x X) (min y Y) (min z Z) ≤ f x y z + f X Y Z

noncomputable section

def face (f : Profile) (x y : ℝ) := f x y (x+y)

/-- At a pair of face points the common lower corner stays on the triangle. -/
theorem Branch.face_continuousOn {f : Profile} (h : Branch f) :
    ContinuousOn (fun p : ℝ × ℝ => face f p.1 p.2) {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 ≤ 1} := by
  apply LipschitzOnWith.continuousOn (K := 4)
  apply LipschitzOnWith.of_dist_le_mul
  rintro ⟨x,y⟩ ⟨hx,hy,hs⟩ ⟨u,v⟩ ⟨hu,hv,ht⟩
  simp only [Prod.dist_eq, Real.dist_eq, face] at *
  have mem (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a+b ≤ 1) : D a b (a+b) :=
    ⟨ha,by linarith,hb,by linarith,add_nonneg ha hb,hc,le_rfl⟩
  have l := add_le_add (min_le_left x u) (min_le_left y v)
  have m := mem _ _ (le_min hx hu) (le_min hy hv) (l.trans hs)
  have a := h.step m (mem _ _ hx hy hs) (min_le_left ..) (min_le_left ..) l
  have b := h.step m (mem _ _ hu hv ht) (min_le_right ..) (min_le_right ..)
    (add_le_add (min_le_right ..) (min_le_right ..))
  have bd (i j : ℝ) : i-min i j ≤ |i-j| ∧ j-min i j ≤ |i-j| := by
    rcases le_total i j with h|h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]; constructor <;> linarith
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]; constructor <;> linarith
  norm_num
  rw [abs_le]; constructor <;> linarith [bd x u,bd y v,le_max_left |x-u| |y-v|,le_max_right |x-u| |y-v|]


def initial (f : Profile) (t x y : ℝ) :=
  f (x+t) (y+t) (x+y+t) + face f x y - face f (x+t) y - face f x (y+t) + t

def error (f : Profile) (s x y : ℝ) :=
  (face f (x+s) y + face f x (y+s) - 2*face f x y - 3*s)/2

def Effective (f : Profile) (c ρ : ℝ) : Prop :=
  ∃ x y t : ℝ, 0 ≤ x ∧ 0 ≤ y ∧ 0 < t ∧ x < c ∧ y < c ∧ t < c ∧ x+y+t < 1 ∧
    ∀ s j : ℝ, 0 ≤ s → 0 ≤ j → t ≤ s+j → s ≤ 1-x-y → 0 < initial f t x y + error f s x y + ρ*j

end
end ObjectiveTransport.Triple.CPZProof
