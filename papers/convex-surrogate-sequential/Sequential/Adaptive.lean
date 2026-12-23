import Sequential.Factory

/-!
# Nonattainment and the closure of fixed schedules

A first uninformative scalar can transmit precision rather than data. The
least achievable downstream error then tests membership in the closure of
the linear reconstruction model, instead of membership in the model itself.
-/

noncomputable section
open ConvexReports ConvexReports.Domain Set Module
open scoped Classical
namespace Sequential

variable {Q Y V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Y]
    {S : Survey V Q Y} {s : Slot Q} {ss : List (Slot Q)} {W : Scores V A}

/-- Delete a first round carrying no information, for exact schedules. -/
theorem Resolves.erase (h : Resolves S (s::ss) W) (hz : ∀ q ∈ s.menu, S.gain q = 0) :
    Resolves S ss W := by
  obtain ⟨_,hF,he⟩ := h
  cases hF with
  | @step _ _ q hq B F tail =>
    exact ⟨F,tail,fun x hx => he x ((pack_zero _ _ _).mpr ⟨by simp [hz q hq],hx⟩)⟩

/-- Delete a first round carrying no information, for limiting schedules. -/
theorem Approaches.erase (h : Approaches S (s::ss) W) (hz : ∀ q ∈ s.menu, S.gain q = 0) :
    Approaches S ss W := by
  intro ε hε
  obtain ⟨_,hF,he⟩ := h ε hε
  cases hF with
  | @step _ _ q hq B F tail =>
    exact ⟨F,tail,fun x hx => he x ((pack_zero _ _ _).mpr ⟨by simp [hz q hq],hx⟩)⟩

abbrev tick (q : Q) : Slot Q := ⟨1,{q}⟩

/-- Score the positive precision request itself. -/
theorem clock (S : Survey V Q Y) (q : Q) :
    ∃ t : Test S.law (tick q), ∃ scale : t.domain → ℝ,
      (∀ u, 0 < scale u) ∧ ∀ i δ u, 0 < δ → t.near i δ u → scale u ≤ 2 * δ := by
  let D : Set (Coord 1) := {u | 0 < u 0}
  let m := ∑ y, S.base q y
  let L := fun (_ : Y) (u : Coord 1) => u 0 / m
  have hD : Convex ℝ D := by
    intro x hx y hy a b ha hb hab
    change 0 < x 0 at hx
    change 0 < y 0 at hy
    change 0 < a * x 0 + b * y 0
    rcases ha.eq_or_lt with he|he
    · have h : b = 1 := by linarith
      simpa [← he,h] using hy
    exact add_pos_of_pos_of_nonneg (mul_pos he hx) (mul_nonneg hb hy.le)
  have hL : Sections D L := by
    refine ⟨⟨fun _ => 1,show (0:ℝ) < 1 from zero_lt_one⟩,hD,fun _ => ⟨hD,fun x _ y _ a b _ _ _ => ?_⟩⟩
    simp only [L,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    exact le_of_eq (by ring)
  have hb (i : Ball V) (u : Coord 1) : risk L (S.law q i) u = u 0 := by
    unfold risk L
    have hm : ∑ y, S.law q i y = m := S.fixed q i
    rw [← Finset.sum_mul,hm,mul_div_cancel₀ _ (S.mass q).ne']
  have hf (i) : FiniteRisk (within D L) (S.law q i) := by
    refine ⟨0,?_⟩
    rintro _ ⟨u,rfl⟩
    change 0 ≤ risk L (S.law q i) u.val
    rw [hb]
    exact (show 0 < u.val 0 from u.property).le
  let t : Test S.law (tick q) := ⟨q,mem_singleton _,D,L,hL,hf⟩
  refine ⟨t,fun u => u.val 0,fun u => u.property,fun i δ u hd hu => ?_⟩
  have hh : risk L (S.law q i) u.val ≤ risk L (S.law q i) (fun _ => δ) + δ :=
    hu ⟨fun _ => δ,hd⟩
  rw [hb,hb] at hh
  exact hh.trans_eq (two_mul δ).symm

variable [FiniteDimensional ℝ V] [Fintype A] [Nonempty A]

/-- Every fixed query can act as the precision request; its output law is
irrelevant. All questions after the request have attained minima. -/
theorem Approaches.clocked (h : Approaches S ss W) (q : Q) :
    ∃ p : Plan S.law A (tick q :: ss), p.uniform W := by
  obtain ⟨t,c,hc,hs⟩ := clock S q
  let a := Classical.arbitrary A
  have schedules (u : t.domain) : ∃ p : Plan S.law A ss, (∀ i, p.attained i) ∧
      ∀ i δ b, p.reaches i δ b → ∀ j, W j i.val ≤ W b i.val + 2 * (c u + √δ) := by
    obtain ⟨F,hF,G,hG⟩ := (approaches_iff_linear a).mp h _ (hc u)
    exact hF.control a G hG
  choose k _ hk using schedules
  refine ⟨.ask t k,fun ε he => ?_⟩
  let δ := min (ε/8) ((ε/4)^2)
  have hd : 0 < δ := by unfold δ; positivity
  have h₁ : δ ≤ ε/8 := min_le_left _ _
  have h₂ : √δ ≤ ε/4 := Real.sqrt_le_iff.mpr ⟨by positivity,min_le_right _ _⟩
  refine ⟨δ,hd,fun i b hb j => ?_⟩
  obtain ⟨u,hu,hk'⟩ := hb
  linarith [hs i _ u hd hu,hk u i _ b hk' j]

theorem clock_iff {q : Q} (hz : S.gain q = 0) :
    (∃ p : Plan S.law A (tick q :: ss), p.uniform W) ↔ Approaches S ss W := by
  constructor
  · rintro ⟨p,h⟩
    exact h.approaches.erase (by intro r hr; rwa [show r = q from hr])
  · exact fun h => h.clocked q

end Sequential
