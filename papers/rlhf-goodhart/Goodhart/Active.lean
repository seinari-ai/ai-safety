import Goodhart.Experiment

/-! Exact minimax recursion for arbitrary finite feedback kernels and randomized adaptive querying.
All branch weights are unnormalized. Impossible answers contribute zero without division by zero. -/

noncomputable section
namespace Goodhart
open Finset

structure Channel (Θ Y : Type) [Fintype Y] where
  law : Θ → Y → ℝ
  prob : ∀ θ, law θ ∈ simplex Y

variable {Θ Y Q : Type} [Fintype Y]

namespace Channel

variable (K : Channel Θ Y)

def update (w : Θ → ℝ) (y : Y) (θ : Θ) := w θ * K.law θ y

def run (f : Y → Θ → ℝ) (θ : Θ) := ∑ y, K.law θ y * f y θ

lemma run_const (x : Θ → ℝ) : K.run (fun _ => x) = x := by
  funext θ
  rw [run, ← sum_mul, (K.prob θ).2, one_mul]

/-- One observation followed by an arbitrary answer-dependent procedure. -/
def observe (F : Menu Θ) : Menu Θ where
  carrier := K.run '' {f | ∀ y, f y ∈ F.carrier}
  inhabited := (show {f : Y → Θ → ℝ | ∀ y, f y ∈ F.carrier}.Nonempty from
    ⟨fun _ => F.inhabited.choose, fun _ => F.inhabited.choose_spec⟩).image _
  compact := (isCompact_pi_infinite (s := fun _ : Y => F.carrier) fun _ => F.compact).image
    (by unfold run; fun_prop)
  convex := by
    rintro _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩ a b ha hb hab
    refine ⟨a • f + b • g, fun y => F.convex (hf y) (hg y) ha hb hab, ?_⟩
    funext θ
    simp only [run, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring

lemma dot_run [Fintype Θ] (w : Θ → ℝ) (f : Y → Θ → ℝ) :
    dot w (K.run f) = ∑ y, dot (K.update w y) (f y) := by
  simp only [dot, run, update, mul_sum, mul_assoc]
  rw [sum_comm]

lemma observe_value [Fintype Θ] (F : Menu Θ) (w : Θ → ℝ) :
    (K.observe F).value w = ∑ y, F.value (K.update w y) := by
  apply le_antisymm
  · apply Menu.value_le
    rintro _ ⟨f, hf, rfl⟩
    rw [dot_run]
    exact sum_le_sum fun y _ => F.le_value _ (hf y)
  · let f := fun y => F.best (K.update w y)
    have h := (K.observe F).le_value w (show K.run f ∈ (K.observe F).carrier from
      ⟨f, fun _ => F.best_mem _, rfl⟩)
    rw [dot_run] at h
    exact h

def passive (F : Menu Θ) : ℕ → Menu Θ
  | 0 => F
  | n+1 => K.observe (passive F n)

lemma passive_succ [Fintype Θ] (F : Menu Θ) (n : ℕ) (w : Θ → ℝ) :
    (K.passive F (n+1)).value w = ∑ y, (K.passive F n).value (K.update w y) :=
  K.observe_value _ _

end Channel

namespace Menu

/-- Combining two decision trees after they selected the same query requires conditioning on
that query. At a zero-probability query the continuation can be arbitrary. -/
private lemma branch (F : Menu Θ) {x y} (hx : x ∈ F.carrier) (hy : y ∈ F.carrier)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∃ z ∈ F.carrier, ∀ θ, (u+v) * z θ = u * x θ + v * y θ := by
  by_cases h : u + v = 0
  · have hu' : u = 0 := by linarith
    have hv' : v = 0 := by linarith
    exact ⟨x, hx, by simp [hu', hv']⟩
  refine ⟨_, F.convex hx hy (div_nonneg hu (add_nonneg hu hv)) (div_nonneg hv (add_nonneg hu hv))
    (by rw [← add_div, div_self h]), ?_⟩
  intro θ
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp

variable [Fintype Q] [Nonempty Q]

def mixRun (z : (Q → ℝ) × (Q → Θ → ℝ)) (θ : Θ) := ∑ q, z.1 q * z.2 q θ

/-- Pick any distribution on queries, then remember which query was picked. -/
def mix (G : Q → Menu Θ) : Menu Θ where
  carrier := mixRun '' (simplex Q ×ˢ {f | ∀ q, f q ∈ (G q).carrier})
  inhabited := by
    choose f hf using fun q => (G q).inhabited
    exact ⟨_, (simplex_nonempty.choose, f), ⟨simplex_nonempty.choose_spec, hf⟩, rfl⟩
  compact := ((isCompact_stdSimplex ℝ Q).prod
    (isCompact_pi_infinite (s := fun q => (G q).carrier) fun q => (G q).compact)).image
      (by unfold mixRun; fun_prop)
  convex := by
    rintro _ ⟨⟨w,f⟩, ⟨hw,hf⟩, rfl⟩ _ ⟨⟨p,g⟩, ⟨hp,hg⟩, rfl⟩ a b ha hb hab
    choose z hz he using fun q => (G q).branch (hf q) (hg q)
      (mul_nonneg ha (hw.1 q)) (mul_nonneg hb (hp.1 q))
    refine ⟨(a • w + b • p, z), ⟨convex_stdSimplex _ _ hw hp ha hb hab, hz⟩, ?_⟩
    funext θ
    simp only [mixRun, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro q _
    exact (he q θ).trans (by dsimp; ring)

lemma into_mix (G : Q → Menu Θ) (q : Q) {x} (hx : x ∈ (G q).carrier) : x ∈ (mix G).carrier := by
  classical
  choose f hf using fun i => (G i).inhabited
  refine ⟨(Pi.single q 1, Function.update f q x), ⟨single_mem_stdSimplex _ _, ?_⟩, ?_⟩
  · intro i
    by_cases h : i = q
    · subst i; simpa using hx
    · simpa [Function.update_of_ne h] using hf i
  · funext θ
    simp [mixRun, Pi.single_apply]

lemma mix_value [Fintype Θ] (G : Q → Menu Θ) (w : Θ → ℝ) :
    (mix G).value w = univ.sup' univ_nonempty (fun q => (G q).value w) := by
  apply le_antisymm
  · apply value_le
    rintro _ ⟨⟨p,f⟩, ⟨hp,hf⟩, rfl⟩
    have he : dot w (mixRun (p,f)) = dot p (fun q => dot w (f q)) := by
      simp only [dot, mixRun, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun q _ => sum_congr rfl fun θ _ => by ring
    rw [he]
    exact dot_le hp fun q => ((G q).le_value w (hf q)).trans (le_sup' (fun i => (G i).value w) (mem_univ q))
  · exact sup'_le _ _ fun q _ => (mix G).le_value w (into_mix G q ((G q).best_mem w))

end Menu

variable [Fintype Q] [Nonempty Q] (K : Q → Channel Θ Y) (F : Menu Θ)

/-- All randomized adaptive trees of the indicated depth, evaluated as vectors of true returns. -/
def active : ℕ → Menu Θ
  | 0 => F
  | n+1 => Menu.mix fun q => (K q).observe (active n)

variable [Fintype Θ]

/-- A scalar recursion on likelihood weights. There is no optimization over trees here. -/
def bellman : ℕ → (Θ → ℝ) → ℝ
  | 0, w => F.value w
  | n+1, w => univ.sup' univ_nonempty fun q => ∑ y, bellman n ((K q).update w y)

theorem active_value (n : ℕ) (w : Θ → ℝ) : (active K F n).value w = bellman K F n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [active, Menu.mix_value, bellman]
    simp_rw [Channel.observe_value, ih]

theorem adaptive_minimax [Nonempty Θ] (n : ℕ) :
    ∃ w ∈ simplex Θ, (active K F n).Exact (bellman K F n w) ∧
      ∀ p ∈ simplex Θ, bellman K F n w ≤ bellman K F n p := by
  simp_rw [← active_value]
  exact (active K F n).minimax

/-- Exact criterion for outperforming a comparator in every possible world. -/
theorem adaptive_strict_iff [Nonempty Θ] (n : ℕ) (base : Θ → ℝ) :
    (∃ x ∈ (active K F n).carrier, ∀ θ, base θ < x θ) ↔
      ∀ w ∈ simplex Θ, dot w base < bellman K F n w := by
  simp_rw [← active_value]
  exact (active K F n).strict_iff base

end Goodhart
