import Pure.TransportTV
import Pure.TransportDomain
import Pure.TransportIX

/-! A row strategy records one row mass and, conditionally for each possible
returned symbol, a binary decision. The two cells for any given symbol add
to the row mass divided by the alphabet size. -/
namespace TransportGame.Categorical
open Finset Real Mirror
noncomputable section
variable {X D : Type} [Fintype X] [Fintype D]

def block (v : Cell X D → ℝ) (x : X) := ∑ a, (v (x,a,true) + v (x,a,false))

def radius (v : Cell X D → ℝ) (i : Cell X D) := block v i.1 / Fintype.card D

def balanced (v : Cell X D → ℝ) := ∀ x a, v (x,a,true)+v (x,a,false) = block v x / Fintype.card D

theorem block_sum (v : Cell X D → ℝ) : ∑ x, block v x = ∑ i, v i := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,block]

theorem block_mem {v : Cell X D → ℝ} (h : v ∈ stdSimplex ℝ (Cell X D)) :
    block v ∈ stdSimplex ℝ X := by
  exact ⟨fun x => sum_nonneg fun _ _ => add_nonneg (h.1 _) (h.1 _),(block_sum v).trans h.2⟩

variable [Nonempty X] [Nonempty D]

def rows (X D : Type) [Fintype X] [Fintype D] [Nonempty X] [Nonempty D] : Domain (Cell X D) where
  carrier := stdSimplex ℝ (Cell X D) ∩ {v | balanced v}
  closed := by
    refine (isCompact_stdSimplex ℝ (Cell X D)).isClosed.inter ?_
    simp only [balanced,Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_iInter fun a => isClosed_eq
      (by fun_prop) (by unfold block; fun_prop)
  convex := by
    intro u hu v hv a b ha hb eq
    refine ⟨convex_stdSimplex ℝ _ hu.1 hv.1 ha hb eq,fun x i => ?_⟩
    have f : block (a • u + b • v) x = a * block u x + b * block v x := by
      unfold block; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    rw [f]; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination a * hu.2 x i + b * hv.2 x i
  simplex := fun _ hv => hv.1
  start := by
    refine ⟨uniform_mem.1,fun x i => ?_⟩
    have h : (Fintype.card D:ℝ) ≠ 0 := by exact_mod_cast (Fintype.card_pos (α := D)).ne'
    simp only [block,uniform,sum_const,card_univ,nsmul_eq_mul]
    rw [mul_div_cancel_left₀ _ h]

theorem le_radius {v : Cell X D → ℝ} (hv : v ∈ (rows X D).carrier) (i : Cell X D) : v i ≤ radius v i := by
  obtain ⟨x,a,b⟩ := i
  have eq := hv.2 x a
  cases b <;> simp only [radius] <;> linarith [hv.1.1 (x,a,true),hv.1.1 (x,a,false)]

theorem radius_pos {v : Cell X D → ℝ} (hv : v ∈ (rows X D).carrier) (pos : interior v) (i) :
    0 < radius v i := (pos.2 i).trans_le (le_radius hv i)

def errorBit (v : Cell X D → ℝ) (i : Cell X D) := v i / radius v i

theorem error_mem {v : Cell X D → ℝ} (hv : v ∈ (rows X D).carrier) (pos : interior v) (i) :
    errorBit v i ∈ Set.Icc (0:ℝ) 1 := by
  have h := radius_pos hv pos i
  exact ⟨div_nonneg (pos.1.1 _) h.le,(div_le_iff₀ h).mpr (by rw [one_mul]; exact le_radius hv i)⟩

/-- A conditional distribution on the observed (symbol,flag) given a row. -/
def channel (M : Cell X D → ℝ) : Prop := (∀ i, 0 ≤ M i) ∧ ∀ x, block M x = 1

def mean (u M : Cell X D → ℝ) := (Fintype.card D:ℝ) * ∑ i, u i * M i

omit [Nonempty X] [Nonempty D] in
theorem row_avg (M : Cell X D → ℝ) (hm : channel M) (f : X → ℝ) :
    ∑ i, M i * f i.1 = ∑ x, f x := by
  rw [← block_sum]; refine sum_congr rfl fun x _ => ?_
  simp only [block,← add_mul,← sum_mul]; exact (congrArg (· * f x) (hm.2 x)).trans (one_mul _)

end
end TransportGame.Categorical
