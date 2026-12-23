import Applications
import Quadratic

/-! # Variance, covariance, and arbitrary rank-two products

The factors need not be independent observations. Squaring one coordinate
and multiplying two distinct coordinates use the same zero-cone calculation.
-/
noncomputable section
open Set Module Filter
open scoped Topology Classical
namespace EDim

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : Set X} (u v w : X →ₗ[ℝ] ℝ)

def cross : Form X ℝ := LinearMap.mk₂ ℝ (fun x y => -u x * v y)
  (by intros; simp [add_mul]; ring) (by intros; simp; ring)
  (by intros; simp [mul_add]) (by intros; simp; ring)

lemma cross_apply (x y : X) : cross u v x y = -u x * v y := rfl

theorem product_cost [FiniteDimensional ℝ X] (ho : IsOpen U) (hc : Convex ℝ U)
    (hn : U.Nonempty) : cost U (fun x => w x - u x * v x) =
      finrank ℝ X - finrank ℝ (periods (cross u v) w) := by
  have h : (fun x => w x - u x * v x) = quad (cross u v) w 0 := by
    funext x
    rw [quad,cross_apply]
    ring
  rw [h]
  let D (i : Bool) := if i then u.ker else v.ker
  refine quad_cost _ _ _ ho hc hn D ?_
  intro x
  simp [D,cross_apply,mul_eq_zero,or_comm]

/-- `x = (EY,E(Y²))` in a two-moment affine chart. -/
def variance (x : ℝ × ℝ) := x.2 - x.1 * x.1

theorem variance_cost {V : Set (ℝ × ℝ)} (ho : IsOpen V) (hc : Convex ℝ V)
    (hn : V.Nonempty) : cost V variance = 2 := by
  let f := LinearMap.fst ℝ ℝ ℝ
  let g := LinearMap.snd ℝ ℝ ℝ
  have hp : periods (cross f f) g = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨x,y⟩ h
    have hh := DFunLike.congr_fun (LinearMap.mem_ker.mp h.1) (1,0)
    change -x * 1 + -1 * x = (0:ℝ) at hh
    exact Prod.ext (by change x = 0; linarith) (show y = 0 from h.2)
  change cost V (fun x => g x - f x * f x) = 2
  rw [product_cost _ _ _ ho hc hn,hp,finrank_bot,finrank_prod,finrank_self]

/-- `x = (EY,EZ,E(YZ))` in a three-moment affine chart. -/
def covariance (x : ℝ × ℝ × ℝ) := x.2.2 - x.1 * x.2.1

theorem covariance_cost {V : Set (ℝ × ℝ × ℝ)} (ho : IsOpen V) (hc : Convex ℝ V)
    (hn : V.Nonempty) : cost V covariance = 3 := by
  let f := LinearMap.fst ℝ ℝ (ℝ × ℝ)
  let g := (LinearMap.fst ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  let h := (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.snd ℝ ℝ (ℝ × ℝ))
  have hp : periods (cross f g) h = ⊥ := by
    apply (Submodule.eq_bot_iff _).mpr
    rintro ⟨x,y,z⟩ hm
    have hh := DFunLike.congr_fun (LinearMap.mem_ker.mp hm.1)
    have hx := hh (0,1,0)
    have hy := hh (1,0,0)
    change -x * 1 + -0 * y = (0:ℝ) at hx
    change -x * 0 + -1 * y = (0:ℝ) at hy
    exact Prod.ext (by change x = 0; linarith) (Prod.ext (by change y = 0; linarith)
      (show z = 0 from hm.2))
  change cost V (fun x => h x - f x * g x) = 3
  rw [product_cost _ _ _ ho hc hn,hp,finrank_bot,finrank_prod,finrank_prod,finrank_self]

theorem covariance_pair [FiniteDimensional ℝ X] {A : Type*} (G : X → A)
    {V : Set (ℝ × ℝ × ℝ)} (vo : IsOpen V) (vc : Convex ℝ V) (vn : V.Nonempty)
    (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty) :
    cost (V ×ˢ U) (pair covariance G) = 3 + cost U G := by
  obtain ⟨x,hx⟩ := vn
  have he := covariance_cost vo vc ⟨x,hx⟩
  have hg : germ covariance x = 3 := germ_of_cost vo vc hx fun _ _ o c h =>
    covariance_cost o c ⟨_,h⟩
  rw [cost_pair vo vc ho hc hn hx (hg.trans he.symm),he]

end EDim
