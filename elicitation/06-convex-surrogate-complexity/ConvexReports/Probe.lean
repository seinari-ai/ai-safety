import ConvexReports.Mode

/-!
# A signed test of two candidate labels

m is a midpoint, h is a half-width and r is a signed probe. A strict majority
forces a candidate to coincide with one interval endpoint. When the two
candidates merge, expanding the interval tests the central label directly.
All three coordinates range over the entire real line.
-/

noncomputable section
open Set Module
namespace ConvexReports.Probe

abbrev Report := ℝ × ℝ × ℝ

theorem dimension : finrank ℝ Report = 3 := by simp [Report,finrank_prod]

def H (d h : ℝ) := max |d| h

def W (d h r : ℝ) := max (2*H d h+|r|-8) (h+|d-r|)

def C (d h r : ℝ) := 8*H d h + 2*W d h r - 5*h

def cost (y : ℝ) (z : Report) := C (z.1-y) z.2.1 z.2.2

variable {d h r x k s t : ℝ}

theorem width : |d| ≤ H d h ∧ h ≤ H d h := ⟨le_max_left _ _,le_max_right _ _⟩

theorem probe : 2*H d h+|r|-8 ≤ W d h r ∧ h+|d-r| ≤ W d h r :=
  ⟨le_max_left _ _,le_max_right _ _⟩

theorem H_nonneg : 0 ≤ H d h := (abs_nonneg _).trans width.1

theorem reflection (d h r : ℝ) : C (-d) h (-r) = C d h r := by
  simp only [C,W,H,show -d - -r = -(d-r) by ring,abs_neg]

theorem radius (y : ℝ) (z : Report) : ‖z‖ ≤ cost y z + |y| + 16 := by
  obtain ⟨m,h,r⟩ := z
  simp only [cost,C,Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  have hw := (probe (d := m-y) (h := h) (r := r)).1
  obtain ⟨hd,hh⟩ := width (d := m-y) (h := h)
  have hi := abs_le.mp hd
  have hp : 0 ≤ H (m-y) h := H_nonneg
  have hy := abs_le.mp (le_refl |y|)
  have hr := abs_le.mp (le_refl |r|)
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith

theorem mix_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (x y : ℝ) :
    |a*x+b*y| ≤ a*|x| + b*|y| := by
  simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using abs_add_le (a*x) (b*y)

theorem convex_C {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (d h r x k s : ℝ)
    (hab : a+b = 1) :
    C (a*d+b*x) (a*h+b*k) (a*r+b*s) ≤ a*C d h r + b*C x k s := by
  have hh : H (a*d+b*x) (a*h+b*k) ≤ a*H d h + b*H x k := by
    refine max_le ((mix_abs ha hb _ _).trans ?_) ?_
    · exact add_le_add (mul_le_mul_of_nonneg_left width.1 ha)
        (mul_le_mul_of_nonneg_left width.1 hb)
    · exact add_le_add (mul_le_mul_of_nonneg_left width.2 ha)
        (mul_le_mul_of_nonneg_left width.2 hb)
  have hw : W (a*d+b*x) (a*h+b*k) (a*r+b*s) ≤ a*W d h r + b*W x k s := by
    apply max_le
    · linarith [mix_abs ha hb r s,mul_le_mul_of_nonneg_left
        (probe (d := d) (h := h) (r := r)).1 ha,mul_le_mul_of_nonneg_left
        (probe (d := x) (h := k) (r := s)).1 hb]
    · rw [show a*d+b*x-(a*r+b*s)=a*(d-r)+b*(x-s) by ring]
      linarith [mix_abs ha hb (d-r) (x-s),mul_le_mul_of_nonneg_left
        (probe (d := d) (h := h) (r := r)).2 ha,mul_le_mul_of_nonneg_left
        (probe (d := x) (h := k) (r := s)).2 hb]
  unfold C
  linarith

theorem convex (y : ℝ) : ConvexOn ℝ univ (cost y) := by
  refine ⟨convex_univ,fun z _ w _ a b ha hb hab => ?_⟩
  simp only [cost,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  rw [show a*z.1+b*w.1-y=a*(z.1-y)+b*(w.1-y) by linarith [congrArg (· * y) hab]]
  exact convex_C ha hb _ _ _ _ _ _ hab

theorem nonneg (y : ℝ) (z : Report) : 0 ≤ cost y z := by
  obtain ⟨m,h,r⟩ := z
  change 0 ≤ 8*H (m-y) h + 2*W (m-y) h r - 5*h
  linarith [(width (d := m-y) (h := h)).2, H_nonneg (d := m-y) (h := h),
    (probe (d := m-y) (h := h) (r := r)).2,abs_nonneg (m-y-r)]

theorem clip (d h r : ℝ) : C d (max h 0) r ≤ C d h r := by
  rcases le_total 0 h with hh|hh
  · rw [max_eq_left hh]
  rw [max_eq_right hh]
  have he : H d 0 = H d h := (max_eq_left (abs_nonneg d)).trans
    (max_eq_left (hh.trans (abs_nonneg d))).symm
  have hp := probe (d := d) (h := h) (r := r)
  have hw : W d 0 r ≤ W d h r - h := max_le (by linarith) (by linarith)
  unfold C
  linarith

/-- Moving the signed probe has Lipschitz cost two. -/
theorem change_r (d h r s : ℝ) : C d h s ≤ C d h r + 2*|s-r| := by
  have hh : |s| ≤ |s-r| + |r| := by simpa using abs_sub_le s r 0
  have hd : |d-s| ≤ |d-r| + |s-r| := by rw [abs_sub_comm s r]; exact abs_sub_le d r s
  have hp := probe (d := d) (h := h) (r := r)
  have hw : W d h s ≤ W d h r + |s-r| := max_le (by linarith) (by linarith)
  unfold C
  linarith

/-- A law paying for a positive probe must have a heavy label near m−h.
All labels outside this band improve by two times r when probing stops. -/
theorem stop (hr : 0 ≤ r) (hd : 8 ≤ |d-h|) : C d h 0 ≤ C d h r - 2*r := by
  have hp := probe (d := d) (h := h) (r := r)
  rw [abs_of_nonneg hr] at hp
  have hw : W d h 0 ≤ W d h r - r := by
    refine max_le (by rw [abs_zero]; linarith) ?_
    rw [sub_zero]
    rcases le_total d 0 with hd'|hd'
    · rw [abs_of_nonpos hd']
      linarith [neg_le_abs (d-r)]
    rw [abs_of_nonneg hd']
    obtain ⟨hu,hv⟩ := width (d := d) (h := h)
    rw [abs_of_nonneg hd'] at hu
    rcases le_total d h with he|he
    · rw [abs_of_nonpos (sub_nonpos.mpr he)] at hd; linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr he)] at hd; linarith
  unfold C
  linarith

/-- At the left endpoint of an interval of radius ≥ 1, this outcome rewards
increasing every central probe to one. -/
theorem vote (hh : 1 ≤ h) (hr : |r| ≤ 1/2) : C h h 1 ≤ C h h r - 2*|1-r| := by
  have hp := (probe (d := h) (h := h) (r := r)).2
  have hl : H h h = h := by simp [H,abs_of_nonneg (show 0 ≤ h by linarith)]
  have hw : W h h 1 ≤ 2*h-1 := by
    unfold W
    rw [hl,abs_of_nonneg (show 0 ≤ h-1 by linarith),abs_one]
    exact max_le (by linarith) (by linarith)
  unfold C
  rw [abs_of_nonneg (show 0 ≤ 1-r by linarith [(abs_le.mp hr).2])]
  linarith [le_abs_self (h-r)]

/-- Shrink the width with the midpoint fixed. The marked outcome gains 5t
and all other outcomes lose at most 5t. -/
theorem shrink (d r : ℝ) (hk : k ≤ h) : C d k r ≤ C d h r + 5*(h-k) := by
  have hh : H d k ≤ H d h := max_le width.1 (hk.trans width.2)
  have hp := probe (d := d) (h := h) (r := r)
  have hw : W d k r ≤ W d h r := max_le (by linarith) (by linarith)
  unfold C
  linarith

theorem shrink_mark (r : ℝ) (hk : |d| ≤ h) : C d |d| r ≤ C d h r - 5*(h-|d|) := by
  have he : H d h = h := max_eq_right hk
  have hf : H d |d| = |d| := max_self _
  have hp := probe (d := d) (h := h) (r := r)
  have hw : W d |d| r ≤ W d h r - (h-|d|) := max_le (by linarith) (by linarith)
  unfold C
  linarith

/-- Expand while moving the midpoint by at most the expansion radius. -/
theorem move (h r : ℝ) (ht : |x-d| ≤ t) : C x (h+t) r ≤ C d h r + 7*t := by
  have hl := abs_sub_le x d 0
  simp only [sub_zero] at hl
  have hh : H x (h+t) ≤ H d h + t := max_le
    (by linarith [(width (d := d) (h := h)).1]) (add_le_add_left width.2 _)
  have hp := probe (d := d) (h := h) (r := r)
  have hw : W x (h+t) r ≤ W d h r + 2*t :=
    max_le (by linarith) (by linarith [abs_sub_le x d r])
  unfold C
  linarith

theorem move_mark (r : ℝ) (ht : |x-d| ≤ t) (hx : |x| ≤ |d|-t) (hh : h+t ≤ |d|-t) :
    C x (h+t) r ≤ C d h r - 9*t := by
  have hp := probe (d := d) (h := h) (r := r)
  have ht' := (abs_nonneg _).trans ht
  have hk : H x (h+t) ≤ H d h - t := (max_le hx hh).trans (sub_le_sub width.1 le_rfl)
  have hw : W x (h+t) r ≤ W d h r + 2*t :=
    max_le (by linarith) (by linarith [abs_sub_le x d r])
  unfold C
  linarith

/-- The central test handles coincident candidates. -/
theorem expand_mark (r : ℝ) (hd : |d| ≤ 2) (hh : h ≤ 2) (hh' : 0 ≤ h) :
    C d (h+1) r ≤ C d h r + 5 := by
  have hh₁ : H d (h+1) ≤ 3 := max_le (by linarith) (by linarith)
  have hh₂ : H d (h+1) ≤ H d h + 1 := max_le
    (by linarith [(width (d := d) (h := h)).1]) (by linarith [(width (d := d) (h := h)).2])
  have hp := (probe (d := d) (h := h) (r := r)).2
  have hr : |r| ≤ |d|+|d-r| := by simpa [abs_sub_comm r d] using abs_sub_le 0 d r
  have hw : W d (h+1) r ≤ W d h r + 1 := max_le (by linarith) (by linarith)
  unfold C
  linarith

theorem expand_far (r : ℝ) (hd : 12 ≤ |d|) (hh : h ≤ 2) : C d (h+1) r ≤ C d h r - 5 := by
  have he : H d (h+1) = |d| := max_eq_left (by linarith)
  have hp := (probe (d := d) (h := h) (r := r)).1
  have hk := (width (d := d) (h := h)).1
  have hr : |d-r| ≤ |d|+|r| := by simpa using abs_sub_le d 0 r
  have hw : W d (h+1) r ≤ W d h r := max_le (by linarith) (by linarith)
  unfold C
  linarith

end ConvexReports.Probe
