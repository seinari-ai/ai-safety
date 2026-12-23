import Pure.ObjectiveStrip

/-! Product cutoff on the tangential chart. Differentiating it costs a
constant independent of the slopes and width. -/
namespace ObjectiveTransport.Triple.CPZProof.HL
open MeasureTheory Set Real Finset
open scoped ContDiff
noncomputable section
variable {m : ℕ}
abbrev Chart (m : ℕ) := Fin m → ℝ
abbrev Space (m : ℕ) := Chart m × ℝ

structure Window (m : ℕ) where
  val : Chart m → ℝ
  smooth : ContDiff ℝ ∞ val
  out : ∀ x, 3 < ‖x‖ → val x = 0

private def cut : ContDiffBump (0:ℝ) := ⟨2,3,by norm_num,by norm_num⟩

def window (m : ℕ) : Window m where
  val x := ∏ i, cut (x i)
  smooth := by
    suffices ∀ s : Finset (Fin m), ContDiff ℝ ∞ (fun x : Chart m => ∏ i ∈ s, cut (x i)) from this univ
    intro s; induction s using Finset.induction_on with
    | empty => simp [contDiff_const]
    | @insert a s ha ih =>
      simp only [prod_insert ha]; exact (cut.contDiff.comp (contDiff_apply ℝ ℝ a)).mul ih
  out := by
    intro x hx
    have z := not_le.mpr hx
    rw [pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 3)] at z
    push Not at z
    obtain ⟨i,hi⟩ := z
    exact prod_eq_zero (mem_univ i) (cut.zero_of_le_dist (by simpa [cut] using hi.le))

theorem window_nn (x : Chart m) : 0 ≤ (window m).val x := by
  change 0 ≤ ∏ i, cut (x i)
  exact prod_nonneg fun i _ => cut.nonneg

theorem window_one {x : Chart m} (hx : x ∈ Icc (fun _ => (-2:ℝ)) (fun _ => 2)) :
    (window m).val x = 1 := by
  change (∏ i, cut (x i)) = 1
  refine prod_eq_one fun i _ => cut.one_of_mem_closedBall ?_
  simpa [Metric.mem_closedBall,cut] using abs_le.mpr (show -2 ≤ x i ∧ x i ≤ 2 from ⟨hx.1 i,hx.2 i⟩)

def basis (i : Fin m) : Chart m := Pi.single i 1

def Window.step (χ : Window m) (i : Fin m) : Window m where
  val x := fderiv ℝ χ.val x (basis i)
  smooth := (contDiff_infty_iff_fderiv.mp χ.smooth).2.clm_apply contDiff_const
  out := by
    intro x hx
    have h : χ.val =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy using χ.out y hy
    rw [h.fderiv_eq,fderiv_const_apply]; simp

def Window.steps (χ : Window m) (i : Fin m) : ℕ → Window m
  | 0 => χ
  | n+1 => (χ.step i).steps i n

theorem Window.bound (χ : Window m) : ∃ M : ℝ, 0 < M ∧ ∀ x, |χ.val x| ≤ M := by
  have hc : HasCompactSupport χ.val := HasCompactSupport.intro (isCompact_closedBall (0 : Chart m) 3)
    fun x hx => χ.out x (by simpa [Metric.mem_closedBall] using hx)
  obtain ⟨C,h⟩ := hc.exists_bound_of_continuous χ.smooth.continuous
  exact ⟨max C 1,by positivity,fun x => by simpa using (h x).trans (le_max_left C 1)⟩

def input (p : Flag m) (w : ℝ) (z : Space m) := (z.2 - line p z.1)/w

theorem input_cont (p : Flag m) (w : ℝ) : Continuous (input p w) :=
  (continuous_snd.sub ((lineCont p).comp continuous_fst)).div_const w

variable [NeZero m]

theorem line_bound {p : Flag m} (hp : p.unit) {x : Chart m} (hx : ‖x‖ ≤ 3) : |line p x| ≤ 5 := by
  have d (i : Fin m) : |(x-p.x) i| ≤ 4 := by
    have hi : |x i| ≤ 3 := by simpa using (norm_le_pi_norm x i).trans hx
    exact (abs_sub ..).trans (by linarith [hp.1 i])
  exact (abs_add_le ..).trans (by linarith [pairing_le hp.2.2 d,hp.2.1])

structure Pulse where
  val : ℝ → ℝ
  cont : Continuous val
  out : ∀ x, 1 < |x| → val x = 0

theorem Pulse.bound (f : Pulse) : ∃ M : ℝ, 0 < M ∧ ∀ x, |f.val x| ≤ M := by
  have hc : HasCompactSupport f.val := HasCompactSupport.intro (isCompact_Icc (a := (-1:ℝ)) (b := 1))
    fun x hx => f.out x (lt_of_not_ge fun le => hx (abs_le.mp le))
  obtain ⟨C,h⟩ := hc.exists_bound_of_continuous f.cont
  exact ⟨max C 1,by positivity,fun x => by simpa using (h x).trans (le_max_left C 1)⟩

def product (χ : Window m) (w : ℝ) (p q : Flag m) (f g : Pulse) (z : Space m) :=
  χ.val z.1 * f.val (input p w z) * g.val (input q w z)

theorem product_int (χ : Window m) {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) {p : Flag m} (hp : p.unit)
    (q : Flag m) (f g : Pulse) : Integrable (product χ w p q f g) := by
  have c : Continuous (product χ w p q f g) := ((χ.smooth.continuous.comp continuous_fst).mul
    (f.cont.comp (input_cont p w))).mul (g.cont.comp (input_cont q w))
  apply c.integrable_of_hasCompactSupport
  apply HasCompactSupport.intro ((isCompact_closedBall (0 : Chart m) 3).prod (isCompact_Icc (a:=(-6:ℝ)) (b:=6)))
  intro z hz
  by_cases hx : ‖z.1‖ ≤ 3
  · have hy : 6 < |z.2| := lt_of_not_ge fun l => hz ⟨by simpa [Metric.mem_closedBall] using hx,abs_le.mp l⟩
    have h : 1 < |input p w z| := by
      rw [input,abs_div,abs_of_pos hw,lt_div_iff₀ hw]
      linarith [line_bound hp hx,abs_sub_abs_le_abs_sub z.2 (line p z.1)]
    simp [product,f.out _ h]
  · simp [product,χ.out _ (lt_of_not_ge hx)]

end
end ObjectiveTransport.Triple.CPZProof.HL
