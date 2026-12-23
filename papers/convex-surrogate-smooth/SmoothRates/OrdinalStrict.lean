import SmoothRates.Endpoints

/-!
# The full hierarchy for ordinal quantiles

Strict convexity costs a second coordinate even for calibration with
nonattainment. Attainment at either endpoint costs the entire simplex.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates.Ordinal
variable {n : ℕ} {τ : ℝ}

def matrix (τ : ℝ) (y a : Label n) := pin τ y a.val

theorem beats (n : ℕ) (τ : ℝ) : Beats (matrix (n := n) τ) (gap τ) := by
  intro p a b
  exact sub_le_sub_left (cheapest p b) _

variable (ht : 0 < τ) (hu : τ < 1)
include ht hu

theorem conflict (hn : 0 < n) : ∀ a ∈ target τ (atom (0 : Label n)), a ∉ target τ (atom (Fin.last n)) := by
  intro a ha hb
  by_cases h : a.val ≤ 0
  · have hh := (hb 0).1 h
    rw [atom_cdf,Fin.val_last,if_neg hn.not_ge] at hh
    exact ht.not_ge hh
  · have hh := (ha 0).2 (not_le.mp h)
    rw [atom_cdf,if_pos (by simp)] at hh
    exact hu.not_ge hh

theorem switches (hn : 0 < n) : Switches (matrix (n := n) τ) := by
  intro a
  by_contra! h
  have ha (p : Sample n) : a ∈ target τ p := correct_of_min hu (h p)
  exact conflict ht hu hn a (ha _) (ha _)

theorem endpoints (n : ℕ) :
    0 < mass (bridge ht hu (0 : Label n)) 0 ∧ 0 < mass (bridge ht hu (0 : Label n)) (Fin.last n) := by
  have h (i : Label n) : mass (bridge ht hu (0 : Label n)) i =
      τ * mass (atom 0) i + (1-τ) * mass (atom (Fin.last n)) i := rfl
  have he (i : Label n) : mass (atom i) i = 1 := by simp [atom,mass,stdSimplex.vertex]
  rw [h,h,he,he]
  exact ⟨add_pos_of_pos_of_nonneg (by simpa) (mul_nonneg (by linarith) ((atom _).property.1 _)),
    add_pos_of_nonneg_of_pos (mul_nonneg ht.le ((atom _).property.1 _)) (by simpa)⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {L : Loss (Label n) E} {ψ : E → Label n}

theorem positive (hn : 0 < n) (hc : Calibrated mass (target τ) L ψ) : 0 < finrank ℝ E :=
  positive_dim (y := 0) (z := Fin.last n) hc (conflict ht hu hn)

/-- One endpoint, even without any rate assumption. -/
theorem one_endpoint (S : Single L) (hc : Calibrated mass (target τ) L ψ) {i : Label n}
    (hi : i = 0 ∨ i = Fin.last n) {x : E} (hx : Best L (mass (atom i)) x) : n ≤ finrank ℝ E := by
  have hp : 0 < mass (bridge ht hu (0 : Label n)) i := by
    rcases hi with rfl|rfl
    · exact (endpoints ht hu n).1
    · exact (endpoints ht hu n).2
  refine lower ht hu S (attained_on_support S (fun p => (hc p).1) ?_ hx) hc
  intro j hj
  have hn : j ≠ i := by rintro rfl; exact hp.ne' hj
  simp [mass,atom,stdSimplex.vertex,Pi.single_eq_of_ne hn]

theorem single_lower (S : Single L) (hc : Calibrated mass (target τ) L ψ) : min 2 n ≤ finrank ℝ E := by
  by_cases ha : ∃ u, Best L (mass (bridge ht hu (0 : Label n))) u
  · exact (min_le_right _ _).trans (lower ht hu S ha hc)
  by_cases hn : 0 < n
  · obtain ⟨hy,hz⟩ := endpoints ht hu n
    exact (min_le_left _ _).trans (nonattained_face S.convex hc ha hy hz (conflict ht hu hn))
  · omega

theorem strict_fast_lower (hn : 0 < n) (h : ∀ y, StrictConvexOn ℝ univ (L y))
    {c : ℝ} (hc : Transfer mass (gap τ) L ψ c) : 2 ≤ finrank ℝ E := by
  obtain ⟨V,hV,K,φ,_,hφ⟩ := drop (switches ht hu hn) (beats n τ) h hc
  have hp := positive ht hu hn (hφ.calibration (fun p a => (gap_iff hu p a).mpr))
  omega

theorem strict_fast_upper (n : ℕ) {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ∃ S : Model (gap (n := n) τ) (α*(1/2)) 2, S.Strict ∧ S.Regular ∧
      Calibrated mass (target τ) S.loss S.link := by
  obtain ⟨K,φ,M,hK,hM,hφ,_⟩ := scalar_smooth hu ht n ha hb
  let T : Model (gap (n := n) τ) (α*(1/2)) 1 :=
    { Report := ℝ, dim := finrank_self ℝ, loss := K, link := φ, convex := hK, transfer := hφ }
  have hr : T.Regular := by
    refine ⟨max M 0,le_max_right _ _,fun y => ⟨(hM y).1,fun x z => ?_⟩⟩
    exact ((hM y).2 x z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  exact ⟨T.up,T.up_strict,T.up_regular hr,T.up.transfer.calibration (fun p a => (gap_iff hu p a).mpr)⟩

end SmoothRates.Ordinal
