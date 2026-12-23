import Pure.StateMachine
import Pure.ControlledPosterior
import Pure.ControlledExtract

/-! Centering removes the stationary component before filtering. The j-th
posterior moment depends on the next moment and the marker probability. -/
namespace Controlled.State.Modes
open Matrix Sharp Machine Finset
noncomputable section
variable {d : ℕ} (a : Modes d)

def col (j : ℕ) (i : S d) : ℝ := a.embed (a.vec j) i

theorem shift (t : ℚ) (j : ℕ) : a.tr t *ᵥ a.col j = (t : ℝ) • a.col (j+1) := by
  have h := a.apply_T t (a.embed (a.vec j))
  simp only [zero_mean,zero_smul,zero_add,update,LinearMap.comp_apply,project_embed,mulVecLin_apply,a.step] at h
  ext i
  simpa [col,tr,mulVec,dotProduct] using congrArg (fun q : ℚ => (q : ℝ)) (congrFun h i)

theorem code (j) : a.col j none = a.lag j := rfl

structure Run (a : Modes d) (t : ℚ) where
  ht : 0 < t
  good : a.Good t

namespace Run
variable {t : ℚ} {a : Modes d} (r : a.Run t)

abbrev P := a.machine r.ht r.good

def post (w : Word) (j : ℕ) := r.P.eval w (a.col j) / r.P.law w

def prob (w : Word) (x : Bool × Bool) := r.P.law (w++[x]) / r.P.law w

theorem pos (w : Word) : 0 < r.P.law w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w x ih =>
    have g := r.P.eval_nn w (r.P.act x 1 - (2/5:ℝ) • (1 : S d → ℝ)) fun i => by
      have b := a.range r.ht r.good i
      change 0 ≤ r.P.edge x.1 x.2 i ⬝ᵥ 1 - 2/5 * 1
      rw [dotProduct_one]
      simp only [(a.mixing r.ht r.good).factor,← mul_sum,← Rat.cast_sum,(a.mixing r.ht r.good).total,
        Rat.cast_one,mul_one,sub_nonneg]
      change (2:ℝ)/5 ≤ if x.1=x.2 then (a.prob t i : ℝ) else 1-a.prob t i
      split
      · simpa using (Rat.cast_le (K := ℝ)).mpr b.1
      · have : (a.prob t i : ℝ) ≤ 3/5 := by simpa using (Rat.cast_le (K := ℝ)).mpr b.2
        linarith
    rw [map_sub,map_smul,smul_eq_mul,eval_unit,← eval_append,eval_unit] at g
    linarith

theorem origin (j) : r.post [] j = 0 := by
  rw [post,law_nil,div_one]
  change (fun i => (a.mass i : ℝ)) ⬝ᵥ a.col j = 0
  simpa [dotProduct,col] using congrArg (fun q : ℚ => (q : ℝ)) (a.zero_mean (a.vec j))

theorem bound (w : Word) (j : ℕ) {C : ℝ} (h : ∀ i, |a.col j i| ≤ C) : |r.post w j| ≤ C := by
  rw [post,abs_div,abs_of_pos (r.pos _),div_le_iff₀ (r.pos _)]
  exact r.P.eval_bound _ _ h

theorem marker_eval (w) : r.P.eval w (a.marked r.ht r.good).b = r.P.law w * (1 + r.post w 0) := by
  have e : (a.marked r.ht r.good).b = 1 + a.col 0 := by
    ext i
    change (marker d a.z i : ℝ) = _
    simp [a.marker_init,col]
  rw [e,map_add,eval_unit,post]; field_simp [(r.pos _).ne']

theorem chance (w x) : r.prob w x = 1/2 + sign x * t * (1 + r.post w 0) := by
  rw [prob,← eval_unit,eval_append,(a.marked r.ht r.good).split,(a.marked r.ht r.good).ones,
    map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eval_unit,r.marker_eval,Pi.one_apply]
  field_simp [(r.pos _).ne']

theorem update (w x j) : r.prob w x * r.post (w++[x]) j =
    t/2 * r.post w (j+1) + sign x * (t:ℝ)^2 * (1+r.post w 0) * a.lag (j+1) := by
  have e : (a.marked r.ht r.good).T *ᵥ a.col j = (t:ℝ) • a.col (j+1) := a.shift t j
  unfold prob
  rw [post,eval_append,(a.marked r.ht r.good).split,e,map_add,map_smul,map_smul,map_smul,r.marker_eval,
    Pi.smul_apply]
  change _ / _ * ((1/2 * ((t:ℝ) * r.P.eval w (a.col (j+1))) +
    sign x * t * ((t:ℝ) * a.col (j+1) none) * _) / _) = _
  rw [code]; unfold post
  field_simp [(r.pos w).ne',(r.pos (w++[x])).ne']

#print axioms update
end Run
end
end Controlled.State.Modes
