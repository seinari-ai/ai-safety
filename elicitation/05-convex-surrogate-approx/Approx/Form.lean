import Approx.JL

/-! # Quadratic forms with Euclidean operator norm at most one -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Ball
open JL

abbrev Mat (X : Type*) := X → Vector X

variable {X : Type*} [Fintype X] {U V : Mat X} {x y : Vector X} {r : ℝ}

def act (U : Mat X) (x : Vector X) : Vector X := fun i => dot (U i) x
def form (U : Mat X) (x : Vector X) := dot x (act U x)
def twin (U : Mat X) := ∀ i j, U i j = U j i
def bound (U : Mat X) (r : ℝ) := ∀ x, |form U x| ≤ r * sq x
structure Good (U : Mat X) : Prop where
  flip : twin U
  small : bound U 1

omit [Fintype X] in
def outer (x : Vector X) : Mat X := fun i j => x i * x j

theorem apply_outer (x y : Vector X) : form (outer y) x = (dot x y)^2 := by
  simp only [form,act,dot,outer,pow_two,sum_mul,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem dot_comm (x y : Vector X) : dot x y = dot y x :=
  sum_congr rfl fun _ _ => mul_comm ..

theorem commute (h : twin U) (x y : Vector X) : dot y (act U x) = dot (act U y) x := by
  simp only [act,dot,mul_sum,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h j i]; ring

theorem Good.action (h : Good U) (x : Vector X) : sq (act U x) ≤ sq x := by
  let y := act U x
  have he : form U (x+y) - form U (x-y) = 2 * (dot y (act U x) + dot (act U y) x) := by
    rw [dot_comm (act U y)]
    simp only [form,act,dot,Pi.add_apply,Pi.sub_apply,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [← commute h.flip x y,show dot y (act U x) = sq y by simp [sq,dot,y,pow_two]] at he
  have hp : sq (x+y) + sq (x-y) = 2 * (sq x + sq y) := by
    simp only [sq,← sum_add_distrib,mul_sum,Pi.add_apply,Pi.sub_apply]
    exact sum_congr rfl fun _ _ => by ring
  change sq y ≤ _
  linarith only [he,hp,(abs_le.mp (h.small (x+y))).2,(abs_le.mp (h.small (x-y))).1]

theorem Good.row (h : Good U) (i : X) : sq (U i) ≤ 1 := by
  have he : act U (Pi.single i 1) = U i := by
    ext j; simp [act,dot,Pi.single_apply,h.flip j i]
  have hh := h.action (Pi.single i 1)
  rw [he] at hh
  simpa [sq,Pi.single_apply,ite_pow] using hh

theorem Good.entry (h : Good U) (i j : X) : |U i j| ≤ 1 :=
  le_of_sq_le_sq (by rw [sq_abs,one_pow]; exact (entry_le (U i) j).trans (h.row i)) zero_le_one

theorem Good.neg (h : Good U) : Good (-U) := by
  refine ⟨fun i j => by simp [h.flip i j],fun x => ?_⟩
  simpa [form,act,dot] using h.small x

theorem scaled (hs : twin U) (hb : bound U r) (hr : 0 < r) : Good (r⁻¹ • U) := by
  refine ⟨fun i j => by simp [hs i j],fun x => ?_⟩
  have he : form (r⁻¹ • U) x = r⁻¹ * form U x := by
    simp only [form,act,dot,Pi.smul_apply,smul_eq_mul,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < r⁻¹),one_mul,inv_mul_le_iff₀ hr]
  exact hb x

theorem compact (X : Type*) [Fintype X] : IsCompact {U : Mat X | Good U} := by
  let K : Set (Mat X) := Set.Icc (fun _ _ => -1) (fun _ _ => 1)
  have hc : IsClosed {U : Mat X | Good U} := by
    have h₁ : IsClosed {U : Mat X | twin U} := by
      simp only [twin,Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq
        ((continuous_apply j).comp (continuous_apply i)) ((continuous_apply i).comp (continuous_apply j))
    have h₂ : IsClosed {U : Mat X | bound U 1} := by
      simp only [bound,Set.ofPred_forall]
      apply isClosed_iInter; intro x
      apply isClosed_le _ continuous_const
      unfold form act dot; fun_prop
    rw [show {U : Mat X | Good U} = {U | twin U} ∩ {U | bound U 1} from
      Set.ext fun _ => ⟨fun h => ⟨h.flip,h.small⟩,fun h => ⟨h.1,h.2⟩⟩]
    exact h₁.inter h₂
  exact (show IsCompact K from isCompact_Icc).of_isClosed_subset hc fun U h =>
    ⟨fun i j => (abs_le.mp (Good.entry h i j)).1,fun i j => (abs_le.mp (Good.entry h i j)).2⟩

end ConvexReports.Approx.Ball
