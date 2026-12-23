import Approx.Reject

/-! # Quantile intervals at a reciprocal boundary

Use a pair of pinball terms at the ends of an interval of radius h. The
optimal cost has slope twice the smaller distance from the quantile to the
edges of its containing atom. The grid covers every atom with mass exceeding
1/(m+1) to a depth of at least half that excess, even arbitrarily close to
the boundary.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Relative
open Targets Gate

variable {m : ℕ} {Y : Type*} [Fintype Y] {e : Y → ℝ} {p : Law Y}

abbrev J (m : ℕ) := Fin m
abbrev Block (m : ℕ) := J m → Pair

def q (j : J m) : ℝ := ((j.val:ℝ)+1)/(m+1:ℝ)

theorem bounds (j : J m) : 1 ≤ (m+1:ℝ)*q j ∧ (m+1:ℝ)*q j ≤ m := by
  rw [q,mul_div_cancel₀ _ (by positivity)]
  exact ⟨by simp,by exact_mod_cast j.isLt⟩

def gap (p : Law Y) (e : Y → ℝ) (i : Y) (j : J m) :=
  2 * min (q j - left p e i) (left p e i + p.val i - q j)

theorem cover (p : Law Y) (e : Y → ℝ) (i : Y) {ε : ℝ}
    (h : 1 ≤ (m+1:ℝ)*ε) (hi : ε < p.val i) :
    ∃ j : J m, p.val i - ε ≤ gap p e i j := by
  obtain ⟨hl,hr⟩ := left_bounds p e i
  have hd : 0 < (m+1:ℝ) := by positivity
  obtain ⟨j,hj,hj'⟩ := grid hl hr le_rfl (h.trans_lt (mul_lt_mul_of_pos_left hi hd))
  refine ⟨j,?_⟩
  have he : (m+1:ℝ)*q j = j.val+1 := mul_div_cancel₀ _ hd.ne'
  rw [gap,mul_min_of_nonneg _ _ two_pos.le,le_min_iff]
  constructor <;> apply le_of_mul_le_mul_left _ hd <;> linarith

/-- Horizontal tilt plus a quadratic height penalty. -/
def cell (r y : ℝ) (z : Pair) :=
  max |z.1-y| z.2 + (1-2*r)*(z.1-y) + (z.2-1)^2/2

def probes (e : Y → ℝ) (j : J m) (i : Y) := cell (q j) (e i)

theorem convex_cell (r y : ℝ) : ConvexOn ℝ Set.univ (cell r y) := by
  refine ⟨convex_univ,fun u _ v _ a b ha hb hab => ?_⟩
  have hh := (Gate.convex (show (0:ℝ) ≤ 0 from le_rfl) (show (0:ℝ) ≤ 0 from le_rfl) 0 y).2
    (Set.mem_univ u) (Set.mem_univ v) ha hb hab
  simp only [cell,cost,zero_mul,zero_add,smul_eq_mul,Prod.fst_add,Prod.snd_add,
    Prod.smul_fst,Prod.smul_snd] at hh ⊢
  linarith [congrArg (· * ((1-2*r)*y)) hab]

theorem bound_cell (j : J m) (y : ℝ) (z : Pair) : 0 ≤ cell (q j) y z ∧
    ‖z‖ ≤ (m+1:ℝ)*cell (q j) y z + (|y|+2) := by
  obtain ⟨x,h⟩ := z
  obtain ⟨hu,hv⟩ := bounds j
  let a := max |x-y| h
  have ha : |x-y| ≤ a := le_max_left _ _
  have hb : h ≤ a := le_max_right _ _
  have hd : 0 < (m+1:ℝ) := by positivity
  have h₀ := (abs_nonneg _).trans ha
  have ht : a ≤ (m+1:ℝ)*(a+(1-2*q j)*(x-y)) := by
    rcases le_total 0 (1-2*q j) with he|he
    · linarith [mul_le_mul_of_nonneg_right hv h₀,mul_le_mul_of_nonneg_right hu h₀,
        mul_le_mul_of_nonneg_left (abs_le.mp ha).1 (mul_nonneg hd.le he)]
    linarith [mul_le_mul_of_nonneg_right hv h₀,
      mul_le_mul_of_nonpos_left (abs_le.mp ha).2 (mul_nonpos_of_nonneg_of_nonpos hd.le he)]
  have hh : a+(h-1)^2/2 ≤ (m+1:ℝ)*cell (q j) y (x,h) := by
    change _ ≤ (m+1:ℝ)*(a+(1-2*q j)*(x-y)+(h-1)^2/2)
    linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) (sq_nonneg (h-1))]
  refine ⟨nonneg_of_mul_nonneg_right (by linarith [sq_nonneg (h-1)]) hd,?_⟩
  have hk := abs_sub_le x y 0
  rw [sub_zero,sub_zero] at hk
  simp only [Prod.norm_def,Real.norm_eq_abs,max_le_iff,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [(abs_le.mp hk).1,(abs_le.mp hk).2,
    abs_nonneg y,sq_nonneg (h-1),sq_nonneg h]

theorem radial (e : Y → ℝ) (j : J m) (p : Law Y) (z : Pair) :
    0 ≤ risk (probes e j) p.val z ∧ ‖z‖ ≤ (m+1:ℝ)*risk (probes e j) p.val z + bound p e := by
  refine ⟨sum_nonneg fun i _ => mul_nonneg (p.property.1 _) (bound_cell j (e i) z).1,?_⟩
  have hg := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left
    (bound_cell j (e i) z).2 (p.property.1 i)
  simp only [← sum_mul,p.property.2,one_mul,mul_add,sum_add_distrib,
    mul_left_comm (p.val _) (m+1:ℝ),← mul_sum] at hg
  simpa only [risk,probes,bound,mul_add,sum_add_distrib,← sum_mul,p.property.2,one_mul] using hg

end ConvexReports.Approx.Relative
