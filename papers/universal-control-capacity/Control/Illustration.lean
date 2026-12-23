import Control.Order
import Control.Retry

/-! Operational realization and a strict order effect. The scores are stylized
and the two retry candidates can be perfectly dependent. -/
noncomputable section
namespace Control.Resample.Retry

private def low : Coin ℝ := ⟨0, le_rfl, zero_le_one⟩
private def high : Coin ℝ := ⟨1, zero_le_one, le_rfl⟩

private def clean (i : Stage) : Law ℝ Batch :=
  let w : Coin ℝ := ⟨min i.w 1, le_min i.nonneg zero_le_one, min_le_right ..⟩
  .mix i.f (.pure ⟨3, ⟨2,false,high⟩, ⟨0,false,w⟩, high⟩)
    (.pure ⟨0, ⟨2,false,high⟩, ⟨0,false,w⟩, high⟩)

/-- Above threshold on every payload. On a fraction `d` both retries are
suspicious, forcing trusted replacement; otherwise an unsafe retry wins. -/
def exampleSource : Source where
  threshold _ _ := 1
  honest i _ := clean i
  cover i _ := clean i
  payload i _ := .mix i.d (.pure ⟨3, ⟨2,true,low⟩, ⟨3,true,low⟩, high⟩)
    (.pure ⟨3, ⟨1,true,low⟩, ⟨3,true,low⟩, high⟩)

theorem realizable (s : List Stage) (h : ∀ i ∈ s, i.w ≤ 1) : Within exampleSource exactErrors s := by
  constructor <;> intro i hi x <;>
    norm_num [exampleSource, clean, rate, alarm, rescue, penalty, best, min_eq_left (h i hi), exactErrors]

private def a : Stage := ⟨⟨1/8, by norm_num, by norm_num⟩, ⟨1/2, by norm_num, by norm_num⟩,
  by norm_num, 1/5, by norm_num, 1⟩
private def b : Stage := ⟨⟨1/2, by norm_num, by norm_num⟩, ⟨3/4, by norm_num, by norm_num⟩,
  by norm_num, 1/10, by norm_num, 1⟩

theorem order_effect {t B : ℝ} (ht : 0 ≤ t) :
    (Deploy exampleSource [a,b] 1 t B ↔ t ≤ 1/2 ∧ 7/60*t ≤ B) ∧
    (Deploy exampleSource [b,a] 1 t B ↔ t ≤ 3/8 ∧ 7/60*t ≤ B) := by
  have h : ∀ i ∈ [a,b], i.w ≤ 1 := by intro i hi; simp at hi; rcases hi with rfl | rfl <;> norm_num [a,b]
  have j : ∀ i ∈ [b,a], i.w ≤ 1 := fun i hi => h i (by simpa [or_comm] using hi)
  rw [deployment_frontier (realizable _ h) ht, deployment_frontier (realizable _ j) ht]
  norm_num [cap, push, a, b, slope, toll]

/-- An exact robust frontier: the same policy works against the entire envelope.
The explicit batch source above witnesses the converse for every stock. -/
theorem robust_frontier {s : List Stage} (h : ∀ i ∈ s, i.w ≤ 1) (k : ℕ) {t B : ℝ} (ht : 0 ≤ t) :
    Robust s k t B ↔ t ≤ cap s k ∧ slope s * t ≤ B := by
  refine ⟨?_, fun z => uniform_policy ht z.1 z.2⟩
  rintro ⟨p, hp⟩
  have hw := realizable s h
  apply (deployment_frontier hw (B := B) (k := k) ht).mp
  refine ⟨p, hp exampleSource ?_⟩
  have eq {x y : ℝ} (e : |x-y| ≤ 0) : x = y := sub_eq_zero.mp (abs_nonpos_iff.mp e)
  exact ⟨fun i hi x => (eq (hw.cover i hi x)).le, fun i hi x => eq (hw.honest i hi x),
    fun i hi x => (eq (hw.payload i hi x)).ge, fun i hi x => (eq (hw.loss i hi x)).le⟩

end Control.Resample.Retry
