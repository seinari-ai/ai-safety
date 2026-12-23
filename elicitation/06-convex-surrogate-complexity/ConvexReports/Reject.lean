import ConvexReports.ProbeRisk

/-!
# Half-cost rejection: explicit link and uniform linear transfer

The link is local in label space: one bounded interval lookup after clipping.
The signed test uses m−h or m+h, and the collision test uses m itself.
-/

noncomputable section
open Set
open scoped Classical
namespace ConvexReports.Probe

variable {Y : Type*} [Fintype Y] {p : Law Y} {e : Y → ℝ} {b m h r : ℝ}

def shift (h r : ℝ) := if 0 ≤ r then h else -h

/-- In the absence of a nearby candidate, turning off the probe saves 2|r|. -/
theorem saving {d : ℝ} (hd : 8 ≤ |d-shift h r|) : C d h 0 ≤ C d h r - 2*|r| := by
  unfold shift at hd
  split at hd
  · next hr => rw [abs_of_nonneg hr]; exact stop hr hd
  · next hr =>
    have he : 8 ≤ |-d-h| := by rwa [show -d-h = -(d- -h) by ring,abs_neg]
    have hs := stop (neg_nonneg.mpr (le_of_not_ge hr)) he
    rw [abs_of_nonpos (le_of_not_ge hr)]
    simpa only [reflection,show C (-d) h 0 = C d h 0 by simpa using reflection d h 0] using hs

variable (e) in
def Test (m h r : ℝ) (i : Y) : Prop :=
  if 1/2 ≤ |r| then |(m-e i)-shift h r| < 8 else h < 2 ∧ |m-e i| < 2

omit [Fintype Y] in
theorem away (he : Spaced e) {i j : Y} (hji : j ≠ i) {v : ℝ}
    (hi : |(m-e i)-v| < 8) : 24 ≤ |(m-e j)-v| := by
  have hl := abs_sub_le (e i) (m-v) (e j)
  rw [show e i-(m-v) = -((m-e i)-v) by ring,abs_neg,
    show m-v-e j = (m-e j)-v by ring] at hl
  linarith [he i j hji.symm]

omit [Fintype Y] in
theorem unique (he : Spaced e) {i j : Y} (hi : Test e m h r i) (hj : Test e m h r j) : j = i := by
  by_contra hn
  unfold Test at hi hj
  split at hi <;> rename_i htest
  · rw [if_pos htest] at hj; linarith [away he hn hi]
  · rw [if_neg htest] at hj
    have ha := away he hn (m := m) (v := 0) (by rw [sub_zero]; linarith [hi.2])
    rw [sub_zero] at ha; linarith [hj.2]

/-- Every actual label prediction has a certificate against rejection. -/
theorem positive (he : Spaced e) (hb : Floor p e b) (hh : 0 ≤ h) (i : Y)
    (hi : Test e m h r i) : b + (1-2*p.p i) ≤ R p e (m,h,r) := by
  rcases le_total (1/2) (p.p i) with hp|hp
  · exact le_trans (by linarith) (hb _)
  unfold Test at hi
  split at hi
  · next hr =>
    have hg : R p e (m,h,0) + (-2*|r|)*(2*p.p i-1) ≤ R p e (m,h,r) := by
      apply special p (L := loss e) (z := (m,h,r)) (w := (m,h,0)) i (c := -2*|r|)
      · simpa [loss,cost] using change_r (m-e i) h r 0
      · intro j hj
        have hs := saving (r := r) (le_trans (by norm_num) (away he hj hi))
        simpa [cost,loss,sub_eq_add_neg] using hs
    have hs : 1-2*p.p i ≤ -2*|r| *(2*p.p i-1) := by
      linarith [mul_nonneg (show 0 ≤ 2*|r|-1 by linarith) (show 0 ≤ 1-2*p.p i by linarith)]
    exact (add_le_add (hb _) hs).trans hg
  · have hg : R p e (m,h+1,r) + (-5)*(2*p.p i-1) ≤ R p e (m,h,r) := by
      apply special p (L := loss e) (z := (m,h,r)) (w := (m,h+1,r)) i (c := -5)
      · simpa [loss,cost] using expand_mark r hi.2.le hi.1.le hh
      · intro j hj
        have ha := away he hj (m := m) (v := 0) (by rw [sub_zero]; linarith [hi.2])
        rw [sub_zero] at ha
        simpa [cost,loss,sub_eq_add_neg] using expand_far r (le_trans (by norm_num) ha) hi.1.le
    exact (add_le_add (hb _) (by linarith)).trans hg

/-- On rejection the loss pays for every possible majority. -/
theorem negative (hb : Floor p e b) (hh : 0 ≤ h) (hn : ¬∃ i, Test e m h r i) (i : Y) :
    b + (2*p.p i-1) ≤ R p e (m,h,r) := by
  by_cases hr : 1/2 ≤ |r|
  · have hg : R p e (m,h,0) + 2*|r| ≤ R p e (m,h,r) := by
      apply improvement p (L := loss e) (z := (m,h,r)) (w := (m,h,0)) (c := 2*|r|)
      exact fun j => saving (le_of_not_gt fun h => hn ⟨j,by rwa [Test,if_pos hr]⟩)
    exact (add_le_add (hb _) (by linarith [single p i])).trans hg
  rcases le_total (p.p i) (1/2) with hp|hp
  · exact le_trans (by linarith) (hb _)
  have hd : 2 ≤ h ∨ 2 ≤ |m-e i| := by
    by_cases h₂ : 2 ≤ h
    · exact .inl h₂
    · exact .inr (le_of_not_gt fun him => hn ⟨i,by rw [Test,if_neg hr]; exact ⟨lt_of_not_ge h₂,him⟩⟩)
  exact outside hb i hh hd (le_of_not_ge hr) hp

variable (e) in
def link (z : Report) : Option Y :=
  if ht : ∃ i, Test e z.1 (max z.2.1 0) z.2.2 i then some ht.choose else none

/-- True conditional risk: reject at 1/2 or predict i at 1−pᵢ. -/
def target (p : Law Y) : Option Y → ℝ
  | none => 1/2
  | some i => 1-p.p i

def correct (p : Law Y) : Set (Option Y) := {a | ∀ c, target p a ≤ target p c}

/-- Uniform over the alphabet, the law, the report and the competitor. -/
theorem regret (he : Spaced e) (hb : Floor p e b) (z : Report) (c : Option Y) :
    target p (link e z) - target p c ≤ R p e z - b := by
  obtain ⟨m,h,r⟩ := z
  have hclip := clip_R p e m h r
  have ht := (hb _).trans hclip
  have hh : 0 ≤ max h 0 := le_max_right _ _
  simp only [link]
  split
  · next htest =>
    let i := htest.choose
    have hc := (positive he hb hh i htest.choose_spec).trans hclip
    change target p (some i) - target p c ≤ _
    cases c with
    | none => simp only [target]; linarith
    | some j =>
      simp only [target]
      rcases eq_or_ne j i with heq|hne
      · rw [heq]; linarith
      · linarith [pair p hne]
  · next htest =>
    cases c with
    | none => linarith
    | some j =>
      simp only [target]
      linarith [(negative hb hh htest j).trans hclip]

end ConvexReports.Probe
