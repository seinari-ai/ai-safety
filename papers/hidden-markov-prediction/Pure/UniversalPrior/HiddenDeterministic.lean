import Pure.UniversalPrior.HiddenAtoms
import Pure.UniversalPrior.HiddenLaw
import Pure.UniversalPrior.AtomDrop
import Pure.UniversalPrior.UniversalTest
import Pure.UniversalPrior.RawObstruction

/-! Hidden-state necessity under the observed law. An output history is
random exactly when it is an atom, and the set of nonatoms itself is the
intersection of one uniformly enumerable geometric test. -/
namespace UniversalPrior.Hidden
open Filter Weak MeasureTheory
open scoped Topology
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

theorem atom (h : ¬ Branch c) {α} (hr : MuRandom (law c) α) :
    ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ law c (pref α n) := by
  obtain ⟨δ,hδ,hh⟩ := heavy c h
  exact AtomDrop.atom (source c) hδ hh hr

theorem random_iff_atom (h : ¬ Branch c) (α : Path) :
    MuRandom (law c) α ↔ ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ law c (pref α n) := by
  refine ⟨atom c h,?_⟩
  rintro ⟨a,ha,lo⟩ M hm _
  refine ⟨1/a,by positivity,fun n => ?_⟩
  have b := (Atomless.semi_below hm (List.nil_prefix (l := pref α n))).trans hm.root
  exact b.trans (by rw [one_div,le_inv_mul_iff₀ ha,mul_one]; exact lo n)

theorem deterministic (h : ¬ Branch c) {M} (hu : Universal M) {α} (hr : MuRandom (law c) α) :
    Tendsto (raw M α) atTop (𝓝 1) ∧ Tendsto (normalized M α) atTop (𝓝 1) :=
  predicts_atom (source c) hu (atom c h hr)

theorem exceptional (h : ¬ Branch c) :
    ∃ U : ℕ → Word → Prop, REPred (fun z : ℕ × Word => U z.1 z.2) ∧
      (∀ j, (coin c).real (opens (U j)) ≤ 1 / (2:ℝ)^j) ∧
      (∀ α, α ∉ ⋂ j, opens (U j) ↔ ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ law c (pref α n)) ∧
      ∀ α, α ∉ ⋂ j, opens (U j) → ∀ M, Universal M →
        Tendsto (raw M α) atTop (𝓝 1) ∧ Tendsto (normalized M α) atTop (𝓝 1) := by
  obtain ⟨U,he,hm,hr⟩ := CylinderLaw.universal_test (cyl_mass c) (source c)
  exact ⟨U,he,hm,fun α => (hr α).trans (random_iff_atom c h α),
    fun α ha _ hu => deterministic c h hu ((hr α).mp ha)⟩

#print axioms random_iff_atom
#print axioms deterministic
#print axioms exceptional
end UniversalPrior.Hidden
