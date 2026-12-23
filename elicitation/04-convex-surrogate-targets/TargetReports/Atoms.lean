import TargetReports.Discrete

/-! # Exact saturation, including discrete expected shortfall -/

noncomputable section
open MeasureTheory Set Module Filter
open scoped Classical
namespace ConvexReports.Targets
namespace Experiment
open Cuts
variable {n k : ℕ} [NeZero k]

/-- A family of integrable laws in order, with cuts carrying zero mass.
The class includes adjacent intervals sharing a boundary. -/
structure Ordered (M : Experiment (Fin (n+1))) where
  cut : Fin n → ℝ
  separates : ∀ i, Separates M i.castSucc (cut i)
  means : StrictMono (fun i => ∫ y, y ∂M.law i)

/-- Sharp calibration and elicitation dimension on the mixture simplex. -/
theorem exact {M : Experiment (Fin (n+1))} (o : M.Ordered) (s : Spectrum (Fin k))
    (hs : StrictMono s.α) : Value.Exact obs (fun p => s.value (M.mix p)) (min n (k+1)) := by
  refine ⟨by rw [show min n (k+1) = min (Fintype.card (Fin (n+1))-1) (Fintype.card (Fin k)+1) by simp]; exact M.upper_min s,fun d h => ?_⟩
  rw [← dim_coord d]
  rcases le_or_gt n k with hn|hn
  · exact (min_le_left _ _).trans (M.saturated s hs hn o.cut o.separates h)
  let e := Fin.castLEEmb (show k+2 ≤ n+1 by omega)
  let g := Fin.castLE (show k+1 ≤ n from hn)
  refine (min_le_right _ _).trans ((M.narrow e).extra s hs (fun j => o.cut (g j.succ))
    (fun j i => ?_) (o.means (show e 0 < e (Fin.succ 0) from show (0:ℕ) < 1 from zero_lt_one)) (face e h))
  exact o.separates (g j.succ) (e i)

def atoms {Y : Type*} (y : Vector Y) : Experiment Y where
  law i := Measure.dirac (y i)
  prob _ := inferInstance
  moment _ := integrable_dirac enorm_lt_top

def ordered_atoms {y : Vector (Fin (n+1))} (h : StrictMono y) : (atoms y).Ordered where
  cut i := (y i.castSucc + y i.succ)/2
  separates j i := by
    simp only [atoms,ae_dirac_eq,eventually_pure]
    have hj := h (Fin.castSucc_lt_succ (i := j))
    exact ⟨fun he => by linarith [h.monotone he],fun he => by
      have hi : j.succ ≤ i := show j.val+1 ≤ i.val from he
      linarith [h.monotone hi]⟩
  means := by simpa only [atoms,integral_dirac] using h

/-- Every positive spectrum with k distinct knots on n+1 ordered observations. -/
theorem discrete {y : Vector (Fin (n+1))} (hy : StrictMono y) (s : Spectrum (Fin k))
    (hs : StrictMono s.α) : Value.Exact obs (fun p => s.value ((atoms y).mix p)) (min n (k+1)) :=
  exact (ordered_atoms hy) s hs

end Experiment

/-- The singleton spectrum is the oriented lower-tail shortfall. -/
def singleton (a : ℝ) (ha : 0 < a) (hb : a < 1) : Spectrum (Fin 1) :=
  ⟨fun _ => a,fun _ => 1,fun _ => ha,fun _ => hb,fun _ => one_pos⟩

theorem singleton_eq {a : ℝ} (ha : 0 < a) (hb : a < 1) (μ : Measure ℝ) :
    (singleton a ha hb).value μ = Shortfall.cvar a μ := by simp [Spectrum.value,singleton]

/-- Dimension zero on one outcome, one on two outcomes, two on every larger alphabet. -/
theorem cvar {a : ℝ} (ha : 0 < a) (hb : a < 1) {n : ℕ} {y : Vector (Fin (n+1))}
    (hy : StrictMono y) : Value.Exact obs (fun p => Shortfall.cvar a ((Experiment.atoms y).mix p))
      (min n 2) := by
  have h := Experiment.discrete hy (singleton a ha hb)
    (fun i j hij => ((Subsingleton.elim i j).not_lt hij).elim)
  simpa only [singleton_eq] using h

end ConvexReports.Targets
