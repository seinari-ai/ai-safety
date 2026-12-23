import Mathlib.Topology.Sion
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-! Two finite simplex certificates from Mathlib's saddle-point theorem. -/

noncomputable section
open Finset
namespace WeakToStrong

variable {I J : Type} [Fintype I] [Fintype J]

def avg (a u : I → ℝ) : ℝ := ∑ i, a i * u i

theorem avg_comm (a : I → ℝ) (b : J → ℝ) (u : I → J → ℝ) :
    avg a (fun i => avg b (u i)) = avg b (fun j => avg a fun i => u i j) := by
  simp only [avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

theorem avg_mono {a : I → ℝ} (ha : a ∈ stdSimplex ℝ I) {u v : I → ℝ}
    (h : ∀ i, u i ≤ v i) : avg a u ≤ avg a v :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (ha.1 i)

theorem avg_const {a : I → ℝ} (ha : a ∈ stdSimplex ℝ I) (v : ℝ) :
    avg a (fun _ => v) = v := by rw [avg, ← sum_mul, ha.2, one_mul]

theorem le_avg {a : I → ℝ} (ha : a ∈ stdSimplex ℝ I) {v : ℝ} {u : I → ℝ}
    (h : ∀ i, v ≤ u i) : v ≤ avg a u := (avg_const ha v).symm.le.trans (avg_mono ha h)

theorem avg_le {a : I → ℝ} (ha : a ∈ stdSimplex ℝ I) {v : ℝ} {u : I → ℝ}
    (h : ∀ i, u i ≤ v) : avg a u ≤ v := (avg_mono ha h).trans (avg_const ha v).le

theorem exists_le_avg [Nonempty I] {a : I → ℝ} (ha : a ∈ stdSimplex ℝ I) (u : I → ℝ) :
    ∃ i, u i ≤ avg a u := by
  obtain ⟨i, _, hi⟩ := univ.exists_min_image u univ_nonempty
  exact ⟨i, le_avg ha (fun j => hi j (mem_univ j))⟩

private theorem avg_affine (a b u : I → ℝ) (r t : ℝ) :
    avg (r • a + t • b) u = r • avg a u + t • avg b u := by
  simp only [avg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    sum_add_distrib, mul_sum]

private theorem avg_continuous (u : I → ℝ) : Continuous (fun a => avg a u) := by
  unfold avg
  fun_prop

private theorem simplex_ne (I : Type) [Fintype I] [Nonempty I] : (stdSimplex ℝ I).Nonempty := by
  classical exact ⟨_, single_mem_stdSimplex ℝ (Classical.arbitrary I)⟩

/-- Columns are chosen by the minimizing adversary, rows by the learner. -/
structure Saddle (M : J → I → ℝ) (v : ℝ) (rows : J → ℝ) (cols : I → ℝ) : Prop where
  learner : rows ∈ stdSimplex ℝ J
  nature : cols ∈ stdSimplex ℝ I
  lower : ∀ i, v ≤ avg rows (fun j => M j i)
  upper : ∀ j, avg cols (M j) ≤ v

theorem finite_saddle [Nonempty I] [Nonempty J] (M : J → I → ℝ) :
    ∃ v rows cols, Saddle M v rows cols := by
  classical
  let f := fun (a : I → ℝ) (b : J → ℝ) => avg a (fun i => avg b (fun j => M j i))
  have swap (a : I → ℝ) : (fun b => f a b) = fun b => avg b (fun j => avg a (M j)) :=
    funext fun b => avg_comm a b (fun i j => M j i)
  have cx (b : J → ℝ) : ConvexOn ℝ (stdSimplex ℝ I) (fun a => f a b) :=
    ⟨convex_stdSimplex ℝ I, fun a _ a' _ r t _ _ _ => (avg_affine a a' _ r t).le⟩
  have cy (a : I → ℝ) : ConcaveOn ℝ (stdSimplex ℝ J) (fun b => f a b) := by
    rw [swap]
    exact ⟨convex_stdSimplex ℝ J, fun b _ b' _ r t _ _ _ => (avg_affine b b' _ r t).ge⟩
  obtain ⟨a, ha, b, hb, h⟩ := Sion.exists_isSaddlePointOn (f := f)
    (simplex_ne I) (convex_stdSimplex ℝ I) (isCompact_stdSimplex ℝ I)
    (fun b _ => (avg_continuous (fun i => avg b (fun j => M j i))).continuousOn.lowerSemicontinuousOn)
    (fun b _ => (cx b).quasiconvexOn) (convex_stdSimplex ℝ J) (simplex_ne J)
    (isCompact_stdSimplex ℝ J) (fun a _ => by
      rw [swap]
      exact (avg_continuous _).continuousOn.upperSemicontinuousOn)
    (fun a _ => (cy a).quasiconcaveOn)
  refine ⟨f a b, b, a, hb, ha, ?_, ?_⟩
  · intro i
    have hl := h _ (single_mem_stdSimplex ℝ i) b hb
    simpa [f, avg, Pi.single_apply] using hl
  · intro j
    have hu := h a ha _ (single_mem_stdSimplex ℝ j)
    simpa [f, avg, Pi.single_apply] using hu

end WeakToStrong
