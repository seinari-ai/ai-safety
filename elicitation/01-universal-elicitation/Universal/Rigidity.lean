import Universal.Slopes

/-! # Quadratic rigidity with no regularity hypotheses
One change of shape makes the risk additive in one coordinate. A second
change, with diagonal eigenvectors, forces its mixed difference to be biadditive.
-/
noncomputable section
open Set
namespace Universal.Nine
open Sites

/-- An affine row has zero midpoint gap along a base ray. -/
theorem midpoint_row (f : Row Space) (s x t : ℝ) :
    f (base s x 0 0 0 0) + f (base s x t 0 0 0) = 2 * f (base s x (t/2) 0 0 0) := by
  have h : base s x t 0 0 0 - base s x (t/2) 0 0 0 =
      base s x (t/2) 0 0 0 - base s x 0 0 0 0 := by
    funext r
    fin_cases r <;> simp [base,raw] <;> ring
  have he := congrArg f.linear h
  simp only [← vsub_eq_sub, AffineMap.linearMap_vsub] at he
  simp only [vsub_eq_sub] at he
  linarith

namespace Truth
variable (T : Truth)

def g (m : ℕ) (p : ℝ) := T.f m 0 p 0 - T.f m 0 0 0

theorem g_zero (m : ℕ) : T.g m 0 = 0 := by simp [g]

/-- Translating the second parameter or the horizontal position does not change
any increment in the first parameter. -/
theorem additive (m : ℕ) {x p q : ℝ} (hx : x ∈ UnitSeg) (hp : p ∈ UnitSeg) (hq : q ∈ UnitSeg) :
    T.f m x p q = T.f m x 0 q + T.g m p := by
  have move (u : ℝ) (hu : u ∈ UnitSeg) :
      T.risk m 1 0 x u q - T.risk m 1 0 0 u 0 = T.f m x u q - T.f m 0 u 0 := by
    simpa using T.shift m zero_seg hu zero_seg one_seg zero_seg x 0 q 1
      (by simpa) (by simpa) (by simpa) zero_le_one (by ring) (by ring) (by ring)
  have stretch (u v : ℝ) (hu : u ∈ UnitSeg) (hv : v ∈ UnitSeg) :
      T.risk m 1 0 u p v - T.risk m 1 0 u 0 v = 2 * (T.f m u p v - T.f m u 0 v) := by
    simpa using T.shift m hu zero_seg hv one_seg zero_seg 0 p 0 2
      (by simpa) (by simpa) (by simpa) (by norm_num) (by ring) (by ring) (by ring)
  unfold g
  linarith only [move _ hp,move _ zero_seg,stretch x q hx hq,stretch 0 0 zero_seg zero_seg]

private theorem anti (m : ℕ) {p q r s : ℝ} (hp : p ∈ UnitSeg) (hq : q ∈ UnitSeg)
    (hr : r ∈ UnitSeg) (hs : s ∈ UnitSeg) (h : p + q = r + s) :
    T.risk m 0 1 0 r s - T.risk m 0 1 0 p q = T.f m 0 r s - T.f m 0 p q := by
  simpa using T.shift m zero_seg hp hq zero_seg one_seg 0 (r-p) (s-q) 1
    (by simp) (by simpa) (by simpa) zero_le_one (by ring) (by linarith) (by linarith)

private theorem diag (m : ℕ) {p q t : ℝ} (hp : p ∈ UnitSeg) (hq : q ∈ UnitSeg)
    (hp' : p+t ∈ UnitSeg) (hq' : q+t ∈ UnitSeg) :
    T.risk m 0 1 0 (p+t) (q+t) - T.risk m 0 1 0 p q =
      3 * (T.f m 0 (p+t) (q+t) - T.f m 0 p q) := by
  simpa using T.shift m zero_seg hp hq zero_seg one_seg 0 t t 3
    (by simp) hp' hq' (by norm_num) (by ring) (by ring) (by ring)

private theorem move_diag (m : ℕ) {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hu : p+q+t ≤ 1) :
    T.g m (p+t) - T.g m p + (T.f m 0 0 (q+t) - T.f m 0 0 q) =
    T.g m (p+q+t) - T.g m (p+q) + (T.f m 0 0 t - T.f m 0 0 0) := by
  have h₁ : p ∈ UnitSeg := ⟨hp,by linarith⟩
  have h₂ : q ∈ UnitSeg := ⟨hq,by linarith⟩
  have h₃ : t ∈ UnitSeg := ⟨ht,by linarith⟩
  have hpq : p+q ∈ UnitSeg := ⟨by linarith,by linarith⟩
  have hpt : p+t ∈ UnitSeg := ⟨by linarith,by linarith⟩
  have hqt : q+t ∈ UnitSeg := ⟨by linarith,by linarith⟩
  have hpqt : p+q+t ∈ UnitSeg := ⟨by linarith,hu⟩
  have h₄ := T.diag m hpq zero_seg hpqt (by rw [zero_add]; exact h₃)
  rw [zero_add] at h₄
  linarith only [h₄,T.diag m h₁ h₂ hpt hqt,
    T.anti m h₁ h₂ hpq zero_seg (by ring),T.anti m hpt hqt hpqt h₃ (by ring),
    T.additive m zero_seg h₁ h₂,T.additive m zero_seg hpt hqt,
    T.additive m zero_seg hpq zero_seg,T.additive m zero_seg hpqt h₃]

def mixed (m : ℕ) (p t : ℝ) := T.g m (p+t) - T.g m p - T.g m t

theorem mixed_add (m : ℕ) {p q t : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ht : 0 ≤ t) (hu : p+q+t ≤ 1) :
    T.mixed m (p+q) t = T.mixed m p t + T.mixed m q t := by
  have h := T.move_diag m (le_refl 0) hq ht (by linarith)
  simp only [zero_add,g_zero] at h
  unfold mixed
  linarith only [T.move_diag m hp hq ht hu,h]

private theorem swap (m : ℕ) (p t : ℝ) : T.mixed m p t = T.mixed m t p := by
  unfold mixed
  rw [add_comm p t]
  ring

theorem double (m : ℕ) {u : ℝ} (hu : 0 ≤ u) (hs : 4*u ≤ 1) :
    T.mixed m (u+u) (u+u) = 4 * T.mixed m u u := by
  rw [T.mixed_add m hu hu (add_nonneg hu hu) (by linarith),T.swap m u (u+u),
    T.mixed_add m hu hu hu (by linarith)]
  ring

def curvature (m : ℕ) := T.mixed m (1/2) (1/2)

/-- The constant is uniform in the entire horizontal coordinate. -/
theorem dyadic (m n : ℕ) :
    T.mixed m (dy n / 2) (dy n / 2) = T.curvature m * (dy n)^2 := by
  induction n with
  | zero => simp [dy,curvature]
  | succ n ih =>
    have h := T.double m (u := dy n / 2 / 2) (by linarith [dy_pos n]) (by linarith [dy_le n])
    rw [show dy n / 2 / 2 + dy n / 2 / 2 = dy n / 2 by ring,ih] at h
    rw [dy_step]
    linarith only [h]

theorem gap (m n : ℕ) {x : ℝ} (hx : x ∈ UnitSeg) :
    T.f m x 0 0 - 2*T.f m x (dy n / 2) 0 + T.f m x (dy n) 0 = T.curvature m * (dy n)^2 := by
  have h : dy n ∈ UnitSeg := ⟨(dy_pos n).le,dy_le n⟩
  have hh : dy n / 2 ∈ UnitSeg := ⟨by linarith [h.1],by linarith [h.2]⟩
  rw [← T.dyadic m n,mixed,add_halves]
  linarith only [T.additive m hx h zero_seg,T.additive m hx hh zero_seg]

theorem curvature_pos (m : ℕ) : 0 < T.curvature m := by
  have mid : (1/2 : ℝ) ∈ UnitSeg := ⟨by norm_num,by norm_num⟩
  have mem {p} (hp : p ∈ UnitSeg) := tests_box (base_mem (ray m) zero_seg hp zero_seg zero_seg zero_seg)
  have l := T.strict _ (mem zero_seg) _ (mem mid) (base_diff m zero_seg zero_seg mid (by norm_num))
  have r := T.strict _ (mem one_seg) _ (mem mid) (base_diff m zero_seg one_seg mid (by norm_num))
  have a := midpoint_row (T.price (label (base (dy m) 0 (1/2) 0 0 0))) (dy m) 0 1
  have h := T.gap m 0 zero_seg
  simp only [f,risk,value,show dy 0 = 1 by simp [dy],one_pow,mul_one] at h
  linarith only [l,r,a,h]

end Truth
end Universal.Nine
