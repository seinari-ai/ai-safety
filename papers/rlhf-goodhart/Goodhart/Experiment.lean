import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite statistical decisions. A point of `Menu Θ` lists the payoffs of ONE implementable
randomized procedure in all worlds. A procedure cannot choose a different point in each world.
`Menu.saddle` will provide a matching adversary, not assume one. -/

noncomputable section
open Finset Set
namespace Goodhart

variable {Θ A : Type} [Fintype Θ] [Fintype A]

abbrev simplex (A : Type) [Fintype A] := stdSimplex ℝ A

def dot (p r : A → ℝ) := ∑ i, p i * r i

lemma continuous_dot_left (r : A → ℝ) : Continuous (fun p => dot p r) := by
  unfold dot; fun_prop

lemma continuous_dot_right (p : A → ℝ) : Continuous (dot p) := by
  unfold dot; fun_prop

lemma dot_combo (p r s : A → ℝ) (a b : ℝ) :
    dot p (a • r + b • s) = a * dot p r + b * dot p s := by
  simp only [dot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma dot_comm (p r : A → ℝ) : dot p r = dot r p := by
  exact sum_congr rfl fun i _ => mul_comm _ _

lemma dot_le {p r : A → ℝ} {v : ℝ} (hp : p ∈ simplex A) (hr : ∀ i, r i ≤ v) : dot p r ≤ v := by
  calc
    dot p r ≤ ∑ i, p i * v := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hp.1 i)
    _ = v := by rw [← sum_mul, hp.2, one_mul]

lemma le_dot {p r : A → ℝ} {v : ℝ} (hp : p ∈ simplex A) (hr : ∀ i, v ≤ r i) : v ≤ dot p r := by
  calc
    v = ∑ i, p i * v := by rw [← sum_mul, hp.2, one_mul]
    _ ≤ dot p r := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hr i) (hp.1 i)

lemma exists_le_dot [Nonempty A] {p : A → ℝ} (hp : p ∈ simplex A) (r : A → ℝ) :
    ∃ i, r i ≤ dot p r := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image univ r univ_nonempty
  exact ⟨i, le_dot hp fun j => hi j (mem_univ j)⟩

lemma simplex_nonempty [Nonempty A] : (simplex A).Nonempty := by
  classical
  exact ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary A)⟩

structure Menu (Θ : Type) where
  carrier : Set (Θ → ℝ)
  inhabited : carrier.Nonempty
  compact : IsCompact carrier
  convex : Convex ℝ carrier

namespace Menu

variable (F : Menu Θ)

def best (w : Θ → ℝ) : Θ → ℝ :=
  (F.compact.exists_isMaxOn F.inhabited (continuous_dot_right w).continuousOn).choose

def value (w : Θ → ℝ) := dot w (F.best w)

lemma best_mem (w : Θ → ℝ) : F.best w ∈ F.carrier :=
  (F.compact.exists_isMaxOn F.inhabited (continuous_dot_right w).continuousOn).choose_spec.1

lemma le_value (w : Θ → ℝ) {x} (hx : x ∈ F.carrier) : dot w x ≤ F.value w :=
  (F.compact.exists_isMaxOn F.inhabited (continuous_dot_right w).continuousOn).choose_spec.2 hx

lemma value_le (w : Θ → ℝ) {v : ℝ} (h : ∀ x ∈ F.carrier, dot w x ≤ v) : F.value w ≤ v :=
  h _ (F.best_mem w)

/-- Both sides of a sharp bound, including attainment. -/
def Exact (v : ℝ) : Prop :=
  (∃ x ∈ F.carrier, ∀ θ, v ≤ x θ) ∧ (∀ x ∈ F.carrier, ∃ θ, x θ ≤ v)

theorem saddle [Nonempty Θ] : ∃ w ∈ simplex Θ, ∃ x ∈ F.carrier,
    (∀ θ, F.value w ≤ x θ) ∧ (∀ p ∈ simplex Θ, F.value w ≤ F.value p) := by
  classical
  have hc : ∀ y ∈ F.carrier, QuasiconvexOn ℝ (simplex Θ) (fun w => dot w y) := by
    intro y _
    apply ConvexOn.quasiconvexOn
    refine ⟨convex_stdSimplex _ _, ?_⟩
    intro x _ z _ a b _ _ _
    simp only [smul_eq_mul]
    rw [dot_comm _ y, dot_combo, dot_comm x, dot_comm z]
  have hd : ∀ w ∈ simplex Θ, QuasiconcaveOn ℝ F.carrier (dot w) := by
    intro w _
    apply ConcaveOn.quasiconcaveOn
    refine ⟨F.convex, ?_⟩
    intro x _ z _ a b _ _ _
    exact le_of_eq (dot_combo w x z a b).symm
  obtain ⟨w, hw, x, hx, h⟩ := Sion.exists_isSaddlePointOn (f := dot) simplex_nonempty
    (convex_stdSimplex _ _) (isCompact_stdSimplex _ _)
    (fun y _ => (continuous_dot_left y).continuousOn.lowerSemicontinuousOn) hc
    F.convex F.inhabited F.compact
    (fun p _ => (continuous_dot_right p).continuousOn.upperSemicontinuousOn) hd
  refine ⟨w, hw, x, hx, fun θ => ?_, fun p hp => ?_⟩
  · have hh := h _ (single_mem_stdSimplex ℝ θ) _ (F.best_mem w)
    simpa [value, dot, Pi.single_apply] using hh
  · exact (h _ hp _ (F.best_mem w)).trans (F.le_value p hx)

theorem minimax [Nonempty Θ] : ∃ w ∈ simplex Θ, F.Exact (F.value w) ∧
    ∀ p ∈ simplex Θ, F.value w ≤ F.value p := by
  obtain ⟨w, hw, x, hx, h, hm⟩ := F.saddle
  refine ⟨w, hw, ⟨⟨x, hx, h⟩, ?_⟩, hm⟩
  intro y hy
  obtain ⟨θ, hθ⟩ := exists_le_dot hw y
  exact ⟨θ, hθ.trans (F.le_value w hy)⟩

/-- A strict improvement is feasible exactly when every prior admits one in expectation. -/
theorem strict_iff [Nonempty Θ] (base : Θ → ℝ) :
    (∃ x ∈ F.carrier, ∀ θ, base θ < x θ) ↔ ∀ w ∈ simplex Θ, dot w base < F.value w := by
  constructor
  · rintro ⟨x, hx, h⟩ w hw
    apply lt_of_lt_of_le _ (F.le_value w hx)
    obtain ⟨i, -, hi⟩ := Finset.exists_max_image univ w univ_nonempty
    have hpos : 0 < w i := by
      by_contra! hle
      have hz := sum_nonpos (s := univ) fun j hj => (hi j hj).trans hle
      rw [hw.2] at hz
      exact one_pos.not_ge hz
    exact sum_lt_sum (fun j _ => mul_le_mul_of_nonneg_left (h j).le (hw.1 j))
      ⟨i, mem_univ _, mul_lt_mul_of_pos_left (h i) hpos⟩
  · intro h
    let G : Menu Θ := {
      carrier := (fun x => x - base) '' F.carrier
      inhabited := F.inhabited.image _
      compact := F.compact.image (by fun_prop)
      convex := by
        rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
        refine ⟨_, F.convex hx hy ha hb hab, ?_⟩
        rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul] }
    obtain ⟨w, hw, z, ⟨x, hx, rfl⟩, hz, -⟩ := G.saddle
    have hp : 0 < G.value w := by
      apply lt_of_lt_of_le _ (G.le_value w (show F.best w - base ∈ G.carrier from
        ⟨_, F.best_mem w, rfl⟩))
      simpa [dot, Pi.sub_apply, mul_sub, sum_sub_distrib, value] using sub_pos.mpr (h w hw)
    exact ⟨x, hx, fun θ => sub_pos.mp (hp.trans_le (hz θ))⟩

/-- Terminal policies on any finite action set. The return uses the true reward. -/
def returns (P : Menu A) (r : Θ → A → ℝ) : Menu Θ where
  carrier := (fun p θ => dot p (r θ)) '' P.carrier
  inhabited := P.inhabited.image _
  compact := P.compact.image (continuous_pi fun θ => continuous_dot_left (r θ))
  convex := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ a b ha hb hab
    refine ⟨_, P.convex hx hy ha hb hab, ?_⟩
    funext θ
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [dot_comm _ (r θ), dot_combo, dot_comm x, dot_comm y]

lemma returns_value (P : Menu A) (r : Θ → A → ℝ) (w : Θ → ℝ) :
    (P.returns r).value w = P.value (fun i => dot w fun θ => r θ i) := by
  have e (p : A → ℝ) : dot w (fun θ => dot p (r θ)) = dot (fun i => dot w fun θ => r θ i) p := by
    simp only [dot, mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun θ _ => by ring
  apply le_antisymm
  · apply value_le
    rintro _ ⟨p, hp, rfl⟩
    rw [e]; exact P.le_value _ hp
  · apply value_le
    intro p hp
    rw [← e]; exact (P.returns r).le_value _ ⟨p, hp, rfl⟩

end Menu
end Goodhart
