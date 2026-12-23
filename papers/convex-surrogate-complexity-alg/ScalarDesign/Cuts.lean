import ScalarDesign.Segment

/-!
A checker theorem for scalar polyhedral certificates, including ties. There are
h+1 sites (0 through h), and h+2 slopes indexed from the left tail. At each
law we need a contiguous range of correct labels and strict outward prices.
The gap is computed against a site; minimizers need not be unique.
-/

open Finset ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign.Cuts

def value (s : ℕ → ℝ) (i : ℕ) := ∑ j ∈ range i, s (j+1)

def line (s : ℕ → ℝ) (i : ℕ) (u : ℝ) := value s i + s i * (u-i)

def sectionLoss (h : ℕ) (s : ℕ → ℝ) (u : ℝ) :=
  (range (h+2)).sup' ⟨0,mem_range.mpr (by omega)⟩ (fun i => line s i u)

theorem supports {s : ℕ → ℝ} (hs : Monotone s) (i k : ℕ) : line s i k ≤ value s k := by
  unfold line value
  rcases le_total i k with h|h
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [sum_range_add,Nat.cast_add,add_sub_cancel_left]
    have h' := sum_le_sum (s := range d) (fun j _ => hs (show i ≤ i+j+1 by omega))
    rw [sum_const,card_range,nsmul_eq_mul,mul_comm] at h'
    exact add_le_add le_rfl h'
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [sum_range_add,Nat.cast_add]
  have h' := sum_le_sum (s := range d) (f := fun j => s (k+j+1)) (g := fun _ => s (k+d))
    fun j hj => hs (by have := mem_range.mp hj; omega)
  rw [sum_const,card_range,nsmul_eq_mul] at h'
  linarith

theorem below (s : ℕ → ℝ) {h i : ℕ} (hi : i ≤ h+1) (u : ℝ) :
    line s i u ≤ sectionLoss h s u :=
  le_sup' (s := range (h+2)) (fun j => line s j u) (mem_range.mpr (Nat.lt_succ_of_le hi))

theorem site {s : ℕ → ℝ} (hs : Monotone s) {h i : ℕ} (hi : i ≤ h+1) :
    sectionLoss h s i = value s i := by
  refine le_antisymm ((sup'_le_iff _ _).mpr fun k _ => supports hs k i) ?_
  simpa [line] using below s hi (i : ℝ)

theorem convex (h : ℕ) (s : ℕ → ℝ) : ConvexOn ℝ Set.univ (sectionLoss h s) := by
  refine ⟨convex_univ,fun u _ v _ a b ha hb he => (sup'_le_iff _ _).mpr ?_⟩
  intro i hi
  have hle : i ≤ h+1 := Nat.le_of_lt_succ (mem_range.mp hi)
  simp only [smul_eq_mul]
  refine le_trans (le_of_eq ?_) (add_le_add (mul_le_mul_of_nonneg_left (below s hle u) ha)
    (mul_le_mul_of_nonneg_left (below s hle v) hb))
  unfold line
  linarith [congrArg (· * (value s i - s i * i)) he]

/-- Repeated slopes are the same affine function, not parallel offsets. -/
theorem repeated {s : ℕ → ℝ} (hs : Monotone s) {i k : ℕ} (he : s i = s k) :
    line s i = line s k := by
  have hi := supports hs i k
  have hk := supports hs k i
  ext u
  unfold line at *
  rw [he] at *
  linarith

theorem pieces {s : ℕ → ℝ} (hs : Monotone s) {h : ℕ} (hh : 1 ≤ h)
    (hl : s 0 = min 0 (s 1)) (hr : s (h+1) = max 0 (s h)) :
    #((range (h+2)).image (line s)) ≤ h+1 := by
  have hn : ¬ Set.InjOn (line s) ↑(range (h+2)) := by
    intro hi
    by_cases h1 : s 1 ≤ 0
    · have e := hi (x₁ := 0) (x₂ := 1) (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (repeated hs (hl.trans (min_eq_right h1)))
      omega
    have hp : 0 ≤ s h := (not_le.mp h1).le.trans (hs hh)
    have e := hi (x₁ := h+1) (x₂ := h) (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
      (repeated hs (hr.trans (max_eq_right hp)))
    omega
  have hlt := lt_of_le_of_ne card_image_le (mt card_image_iff.mp hn)
  rw [card_range] at hlt
  exact Nat.le_of_lt_succ hlt

/-- Nearest site, breaking exact half ties toward zero. -/
def nearest (h : ℕ) (u : ℝ) := min h ⌈u - 1/2⌉₊

theorem before {h i : ℕ} {u : ℝ} (hi : i ≤ h) (hu : nearest h u < i) :
    u - i ≤ -(1/2) := by
  have hle : ⌈u - 1/2⌉₊ + 1 ≤ i := Nat.succ_le_of_lt
    ((min_lt_iff.mp hu).resolve_left (not_lt.mpr hi))
  have hc := Nat.cast_le (α := ℝ) |>.mpr hle
  rw [Nat.cast_add,Nat.cast_one] at hc
  linarith [Nat.le_ceil (u-1/2)]

theorem after {h i : ℕ} {u : ℝ} (hu : i < nearest h u) : 1/2 ≤ u - i := by
  have hc : i < ⌈u - 1/2⌉₊ := (lt_min_iff.mp hu).2
  linarith [Nat.lt_ceil.mp hc]

variable {Y A : Type*} [Fintype Y] (h : ℕ) (s : Y → ℕ → ℝ) (p : Y → ℝ)

def loss (y : Y) := sectionLoss h (s y)

def price (i : ℕ) := ∑ y, p y * s y i

theorem lower (hp : ∀ y, 0 ≤ p y) (hs : ∀ y, Monotone (s y))
    {i : ℕ} (hi : i ≤ h+1) (u : ℝ) :
    risk (loss h s) p i + price s p i * (u-i) ≤ risk (loss h s) p u := by
  simp only [risk,loss,price,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [site (hs y) hi,mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left (below (s y) hi u) (hp y)

theorem right_lower (hp : ∀ y, 0 ≤ p y) (hs : ∀ y, Monotone (s y))
    {i : ℕ} (hi : i ≤ h) (u : ℝ) :
    risk (loss h s) p i + price s p (i+1) * (u-i) ≤ risk (loss h s) p u := by
  simp only [risk,loss,price,sum_mul,← sum_add_distrib]
  apply sum_le_sum
  intro y _
  rw [site (hs y) (Nat.le_succ_of_le hi),mul_assoc,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (hp y)
  refine le_trans (le_of_eq ?_) (below (s y) (Nat.succ_le_succ hi) u)
  rw [line,value,value,sum_range_succ,Nat.cast_succ,Nat.succ_eq_add_one]
  ring

theorem sound (hp : ∀ y, 0 ≤ p y) (hs : ∀ y, Monotone (s y))
    (hl : price s p 0 ≤ 0) (hr : 0 ≤ price s p (h+1)) (a : ℕ → A) (M : Set A)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ h) (ha : ∀ k, i ≤ k → k ≤ j → a k ∈ M)
    {δ : ℝ} (hd : 0 < δ) (hs1 : 0 < i → price s p i ≤ -δ)
    (hs2 : j < h → δ ≤ price s p (j+1)) :
    Gap (risk (loss h s) p) (fun u => a (nearest h u)) M := by
  let R := risk (loss h s) p
  have hi := hij.trans hj
  have left (k : ℕ) (hk : k ≤ h) (u : ℝ) : R k + price s p k * (u-k) ≤ R u :=
    lower h s p hp hs (Nat.le_succ_of_le hk) u
  have right (k : ℕ) (hk : k ≤ h) (u : ℝ) : R k + price s p (k+1) * (u-k) ≤ R u :=
    right_lower h s p hp hs hk u
  have hbd : BddBelow (Set.range R) := by
    refine ⟨min (R 0) (R h - price s p (h+1) * h),?_⟩
    rintro _ ⟨u,rfl⟩
    rcases le_total u 0 with hu|hu
    · apply (min_le_left _ _).trans
      simpa only [Nat.cast_zero,sub_zero] using
        le_trans (le_add_of_nonneg_right (mul_nonneg_of_nonpos_of_nonpos hl hu))
          (show R 0 + price s p 0 * u ≤ R u by simpa using left 0 (Nat.zero_le _) u)
    · apply (min_le_right _ _).trans
      linarith [right h le_rfl u,mul_nonneg hr hu]
  have mark : ∃ v, R v ≤ R i ∧ R v ≤ R j := by
    rcases le_total (R i) (R j) with hv|hv
    · exact ⟨_,le_rfl,hv⟩
    exact ⟨_,hv,le_rfl⟩
  obtain ⟨v,hi',hj'⟩ := mark
  refine ⟨hbd,v,δ/2,by positivity,fun u hu => ?_⟩
  change R v + δ/2 ≤ R u
  rcases lt_or_ge (nearest h u) i with hb|hb
  · have hc := hs1 (Nat.zero_lt_of_lt hb)
    have hl' := mul_le_mul_of_nonpos_left (before hi hb) (hc.trans (by linarith))
    linarith [left i hi u]
  have ht := lt_of_not_ge (fun hk => hu (ha _ hb hk))
  have hc := hs2 (lt_of_lt_of_le ht (min_le_left _ _))
  linarith [right j hj u,mul_le_mul_of_nonneg_left (after ht) (hd.le.trans hc)]

end ScalarDesign.Cuts
