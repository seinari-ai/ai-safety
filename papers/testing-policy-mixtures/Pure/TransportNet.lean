import Pure.TransportPacking

/-! Finite dyadic nets of the weighted strict threshold class. -/
namespace TransportGame.Pool.Threshold
open Finset Real
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] {p : D → ℝ}
  {A : Finset (Finset D)} {V : D → G → ℝ}

def mesh (j : ℕ) : ℝ := 1 / ((2:ℝ)^j)^2

theorem mesh_pos (j : ℕ) : 0 < mesh j := by unfold mesh; positivity

theorem dist_swap (p : D → ℝ) (s t : Finset D) : dist p s t = dist p t s := by
  unfold dist; congr 1; ext a; simp [iff_comm]

theorem net (hp : p ∈ stdSimplex ℝ D) (h : ∀ S ∈ A, Realized V S) (j : ℕ) :
    ∃ B : Finset (Finset D), B ⊆ A ∧ (B.card:ℝ) ≤ exp (20*(Fintype.card G+1:ℝ)*(j+1)) ∧
      ∀ S ∈ A, ∃ T ∈ B, dist p S T ≤ mesh j := by
  let sep (B : Finset (Finset D)) := ∀ S ∈ B, ∀ T ∈ B, S ≠ T → mesh j ≤ dist p S T
  let C := A.powerset.filter sep
  have e : ∅ ∈ C := by simp [C,sep]
  obtain ⟨B,hb,maxi⟩ := C.exists_max_image card ⟨_,e⟩
  obtain ⟨r,b⟩ := mem_filter.mp hb
  have sub := mem_powerset.mp r
  refine ⟨B,sub,?_,?_⟩
  · have sz : mesh j ≤ 1 := by unfold mesh; exact one_div_le_one_div_of_le (by norm_num) (one_le_pow₀ (one_le_pow₀ (by norm_num))) |>.trans (by norm_num)
    refine (packing hp (fun S u => h S (sub u)) (mesh_pos j) sz b).trans (exp_le_exp.mpr ?_)
    have a : log (8 / mesh j) ≤ 7 + 2*(j:ℝ) := by
      rw [mesh,one_div,div_inv_eq_mul,log_mul (by norm_num) (by positivity),log_pow,log_pow]; push_cast
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<8),
        mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)) (Nat.cast_nonneg (α:=ℝ) j)]
    have n := Nat.cast_nonneg (α:=ℝ) (Fintype.card G)
    linarith only [mul_le_mul_of_nonneg_left a n,n,Nat.cast_nonneg (α:=ℝ) j,mul_nonneg n (Nat.cast_nonneg (α:=ℝ) j)]
  · intro S u; by_contra! z
    have ns : S ∉ B := by
      intro k; have m := z S k; simp [dist,avg] at m; exact (mesh_pos j).not_ge m.le
    have add : insert S B ∈ C := by
      rw [show C = _ from rfl,mem_filter,mem_powerset]; refine ⟨insert_subset_iff.mpr ⟨u,sub⟩,?_⟩
      intro s hs t ht ne
      rcases mem_insert.mp hs with rfl|us <;> rcases mem_insert.mp ht with rfl|ut
      · exact False.elim (ne rfl)
      · exact (z t ut).le
      · rw [dist_swap]; exact (z s us).le
      · exact b s us t ut ne
    have g := maxi _ add; rw [card_insert_of_notMem ns] at g; omega

theorem mesh_small {x : ℝ} (hx : 0 < x) : ∃ j, mesh j < x := by
  obtain ⟨j,z⟩ := exists_nat_gt (1/x)
  refine ⟨j,?_⟩
  have r : (j:ℝ) < 2^j := by exact_mod_cast Nat.lt_two_pow_self
  rw [mesh,div_lt_iff₀ (by positivity)]
  have b : 1 ≤ (2:ℝ)^j := one_le_pow₀ (by norm_num)
  linarith only [(div_lt_iff₀ hx).mp (z.trans r),mul_le_mul_of_nonneg_left (show (2:ℝ)^j ≤ (2^j)^2 by nlinarith) hx.le]

#print axioms net
end
end TransportGame.Pool.Threshold
