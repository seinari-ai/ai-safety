import WeakToStrong.Game
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Impurity sensitivity with the feasible orientation set held fixed. -/
noncomputable section
open Finset
namespace WeakToStrong.Bins
variable {I J : Type} [Fintype I] [Fintype J]

def erode (m : J → ℝ) (M : J → I → ℝ) (d : ℝ) (j : J) (i : I) :=
  max (-m j) (M j i - 2*d)

private theorem shift {a : I → ℝ} (ha : a ∈ stdSimplex ℝ _) (f : I → ℝ) (r d : ℝ) :
    avg a (fun i => r * f i - d) = r * avg a f - d := by
  conv_rhs => rhs; rw [← avg_const ha d]
  simp only [avg, mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

private theorem weak_duality {M : J → I → ℝ} {r a v u} (hr : r ∈ stdSimplex ℝ J)
    (ha : a ∈ stdSimplex ℝ I) (lo : ∀ i, v ≤ avg r (fun j => M j i))
    (hi : ∀ j, avg a (M j) ≤ u) : v ≤ u :=
  (le_avg ha lo).trans ((avg_comm a r (fun i j => M j i)).le.trans (avg_le hr hi))

/-- A row of mass m has scores in [-m,m]. On this entire interval the chord
of max(-m,x-2d) bounds it above. This keeps the adversary's prior fixed. -/
theorem erosion {m : J → ℝ} {M : J → I → ℝ} {d v w : ℝ} {r a s c}
    (hd : 0 ≤ d) (box : ∀ j i, -m j ≤ M j i ∧ M j i ≤ m j)
    (copy : ∃ j, m j = 0) (old : Saddle M v r a) (new : Saddle (erode m M d) w s c) :
    max 0 (v-2*d) ≤ w ∧ w ≤ max 0 (v-d) := by
  obtain ⟨j₀,h₀⟩ := copy
  have hv : 0 ≤ v := (le_avg old.nature (fun i => by simpa [h₀] using (box j₀ i).1)).trans
    (old.upper j₀)
  have hw : 0 ≤ w := (le_avg new.nature (u := erode m M d j₀)
    (fun i => by simpa only [erode,h₀,neg_zero] using (le_max_left (-m j₀) (M j₀ i - 2*d)))).trans (new.upper j₀)
  refine ⟨max_le hw (weak_duality old.learner new.nature ?_ new.upper),
    weak_duality new.learner old.nature new.lower ?_⟩
  · intro i
    have h := shift old.learner (fun j => M j i) 1 (2*d)
    rw [one_mul] at h
    apply le_trans (sub_le_sub (old.lower i) (le_refl (2*d)))
    rw [← h]
    exact avg_mono old.learner (fun j => by simpa only [one_mul,erode] using (le_max_right (-m j) (M j i - 2*d)))
  · intro j
    rcases lt_or_ge d (m j) with hm|hm
    · have pos := hd.trans_lt hm
      let k := 1-d/m j
      have hk : 0 ≤ k := sub_nonneg.mpr ((div_le_one pos).mpr hm.le)
      have he : k * m j = m j - d := by unfold k; rw [sub_mul,div_mul_cancel₀ _ pos.ne',one_mul]
      have h' : ∀ i, erode m M d j i ≤ k * M j i - d := by
        intro i
        apply max_le
        · linarith [mul_le_mul_of_nonneg_left (box j i).1 hk]
        · have hle : k ≤ 1 := sub_le_self _ (div_nonneg hd pos.le)
          linarith [mul_le_mul_of_nonneg_left (box j i).2 (sub_nonneg.mpr hle)]
      apply le_trans (avg_mono old.nature h')
      rw [shift old.nature]
      have hk' : k ≤ 1 := sub_le_self _ (div_nonneg hd pos.le)
      exact le_max_of_le_right (sub_le_sub
        ((mul_le_mul_of_nonneg_left (old.upper j) hk).trans (mul_le_of_le_one_left hv hk')) le_rfl)
    · apply le_max_of_le_left
      apply avg_le old.nature
      intro i
      exact max_le (by linarith [(box j i).1,(box j i).2]) (by linarith [(box j i).2])

/-- Two adversarial averages for the family with k ordinary bins. `q` gates
one exceptional bin; `x` is the mean gate on ordinary bins. -/
def envelope (k d q x : ℝ) := min ((k-2*d)*x-q) ((1-2*d)*q-(k-2)*x)
def rate (k d : ℝ) := (1-d)/(k-1-d)
def phase (k d : ℝ) := (1-(k+1)*d+2*d^2)/(k-1-d)

theorem envelope_law {k d : ℝ} (hk : 2 ≤ k) (hu : d ≤ 1/2) :
    0 ≤ rate k d ∧ rate k d ≤ 1 ∧ envelope k d 1 (rate k d) = phase k d ∧
    ∀ q x : ℝ, 0 ≤ q → q ≤ 1 → envelope k d q x ≤ max 0 (phase k d) := by
  have hp : 0 < k-1-d := by linarith
  have eq : (k-2*d) * rate k d - 1 = phase k d := by
    unfold phase rate; field_simp; ring
  have eq' : (1-2*d) - (k-2)*rate k d = phase k d := by
    unfold phase rate; field_simp; ring
  refine ⟨div_nonneg (by linarith) hp.le, (div_le_one hp).mpr (by linarith), ?_, ?_⟩
  · rw [envelope,eq,mul_one,eq',min_self]
  · intro q x hq hq'
    have hb : q*phase k d ≤ max 0 (phase k d) := by
      rcases le_total 0 (phase k d) with h|h
      · exact le_max_of_le_right (mul_le_of_le_one_left h hq')
      · exact le_max_of_le_left (mul_nonpos_of_nonneg_of_nonpos hq h)
    refine le_trans ?_ hb
    rcases le_total x (q * rate k d) with h|h
    · apply min_le_of_left_le
      linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k-2*d), congrArg (q * ·) eq]
    · apply min_le_of_right_le
      linarith [mul_le_mul_of_nonneg_left h (by linarith : 0 ≤ k-2), congrArg (q * ·) eq']

end WeakToStrong.Bins
