import Sequential.Adaptive
import Sequential.Horizon

/-!
# Binary verdicts with restricted, delayed or coarsened signals

Any finite collection of linear observations can be realized as finite
feedback. Conditional on the coordinate index there is one binary verdict.
We use positive masses with a known normalization per query.
-/

noncomputable section
open ConvexReports ConvexReports.Feedback Set Module
open scoped Classical
namespace Sequential

variable {Q V I X Y A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype X]
    [Fintype Y] {ss : List (Slot Q)} {s : Slot Q} {S : Survey V Q Y}

/-- Unpack a fixed first menu, preserving its precise kernel description. -/
theorem Reads.head {F : V →ₗ[ℝ] Coord (total (s::ss))} (h : Reads S (s::ss) F) :
    ∃ q ∈ s.menu, ∃ B : Vector Y →ₗ[ℝ] Coord s.width, ∃ G,
      Reads S ss G ∧ ∀ x, F x = 0 ↔ B (S.gain q x) = 0 ∧ G x = 0 := by
  cases h with
  | @step _ _ q hq B G ht => exact ⟨q,hq,B,G,ht,fun x => pack_zero _ _ _⟩

/-- Identical feedback in every slot precludes any pointwise calibrated
protocol on two disjoint decisions, even without convexity. -/
theorem Plan.indistinct {P : Q → I → Vector Y} (p : Plan P A ss) {x y : I}
    (he : ∀ s ∈ ss, ∀ q ∈ s.menu, P q x = P q y) {δ : ℝ} {a : A}
    (h : p.reaches x δ a) : p.reaches y δ a := by
  induction p with
  | done => exact h
  | @ask t ts r k ih =>
    obtain ⟨u,hu,hr⟩ := h
    have hn : r.near y δ u := by
      unfold Test.near at *
      rw [← he t (List.mem_cons_self ..) _ r.available]; exact hu
    exact ⟨u,hn,ih u (fun s hs => he s (List.mem_cons_of_mem _ hs)) hr⟩

theorem Plan.calibrates.overlap {P : Q → I → Vector Y} {p : Plan P A ss} {x y : I}
    {Γ : I → Set A} (h : p.calibrates Γ)
    (he : ∀ s ∈ ss, ∀ q ∈ s.menu, P q x = P q y) : ∃ a, a ∈ Γ x ∧ a ∈ Γ y := by
  obtain ⟨δ,hd,hx⟩ := h x
  obtain ⟨ε,hε,hy⟩ := h y
  obtain ⟨a,ha⟩ := p.live x (lt_min hd hε)
  exact ⟨a,hx a (p.reaches_mono (min_le_left _ _) ha),
    hy a (p.indistinct he (p.reaches_mono (min_le_right _ _) ha))⟩

variable [Nonempty X] [FiniteDimensional ℝ V]

private def radius (T : V →ₗ[ℝ] Vector X) (_ : X) := ‖T.toContinuousLinearMap‖ + 1

def binary (C : Q → V →ₗ[ℝ] Vector X) : Survey V Q (X × Bool) where
  base q := fair (radius (C q))
  gain q := (tilt X).comp (C q)
  positive := by intro q y; unfold fair radius; positivity
  allowed := by
    intro q x y
    have hx (j : X) : |C q x.val j| < radius (C q) j := by
      have h : ‖C q x.val‖ ≤ ‖(C q).toContinuousLinearMap‖ :=
        ((C q).toContinuousLinearMap.le_opNorm x.val).trans
          (mul_le_of_le_one_right (norm_nonneg _) x.property)
      exact ((norm_le_pi_norm (C q x.val) j).trans h).trans_lt (lt_add_of_pos_right _ zero_lt_one)
    exact (Feedback.positive (fun _ => le_rfl) hx y).le
  mass := by
    intro q
    apply Finset.sum_pos _ Finset.univ_nonempty
    intro y _; unfold fair radius; positivity
  fixed := by
    intro q x
    have he := Feedback.mass (radius (C q)) (0 : Vector X)
    simp only [Feedback.law,map_zero,add_zero] at he
    exact (Feedback.mass _ _).trans he.symm

variable {C : Q → V →ₗ[ℝ] Vector X}

/-- Full signals are available via a single binary label and a coordinate. -/
theorem full_binary (h : ∀ s ∈ ss, ∃ q ∈ s.menu, Function.Injective (C q)) :
    Full (binary C) ss := by
  intro s hs
  obtain ⟨q,hq,hf⟩ := h s hs
  refine ⟨q,hq,fun x y he => hf ?_⟩
  exact (left_inv _).symm.trans ((congrArg (signal X) he).trans (left_inv _))

theorem Reads.signal {q : Q} (hq : q ∈ s.menu) (B : Vector X →ₗ[ℝ] Coord s.width)
    {F : V →ₗ[ℝ] Coord (total ss)} (h : Reads (binary C) ss F) :
    Reads (binary C) (s::ss) (pack (B.comp (C q)) F) := by
  have he : (B.comp (Feedback.signal X)).comp ((binary C).gain q) = B.comp (C q) := by
    apply LinearMap.ext
    intro x
    change B (Feedback.signal _ (tilt X (C q x))) = _
    rw [left_inv]; rfl
  exact he ▸ (Reads.step hq (B.comp (Feedback.signal X)) h)

theorem Reads.binary_head {F : V →ₗ[ℝ] Coord (total (s::ss))} (h : Reads (binary C) (s::ss) F) :
    ∃ q ∈ s.menu, ∃ B : Vector X →ₗ[ℝ] Coord s.width, ∃ G,
      Reads (binary C) ss G ∧ ∀ x, F x = 0 ↔ B (C q x) = 0 ∧ G x = 0 := by
  obtain ⟨q,hq,B,G,hG,he⟩ := h.head
  exact ⟨q,hq,B.comp (tilt X),G,hG,he⟩

end Sequential
