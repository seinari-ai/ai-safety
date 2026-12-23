import Pure.TransportRows

/-! Implicit exploration divides by the probability of selecting a row,
never by the probability of seeing the returned symbol. -/
namespace TransportGame.Categorical
open Finset Real Mirror
noncomputable section
variable {X D Ω : Type} [Fintype X] [Fintype D] [Nonempty X] [Nonempty D]
  {u v M : Cell X D → ℝ} {η γ : ℝ}

def fee (η γ : ℝ) (v u : Cell X D → ℝ) (i : Cell X D) :=
  (u i + γ + η * √(radius v i))/(radius v i+γ)

theorem fee_mgf [Fintype Ω] {w : Ω → ℝ} (a : Ω → Cell X D)
    (hw : w ∈ stdSimplex ℝ Ω) (hv : v ∈ (rows X D).carrier) (pos : interior v)
    (hm : channel M) (hu : u ∈ (rows X D).carrier)
    (he : η ∈ Set.Ioc (0:ℝ) 1) (hg : γ ∈ Set.Ioc (0:ℝ) 1)
    (mom : ∀ f : Cell X D → ℝ, ∑ o, w o * f (a o) = ∑ i, block v i.1 * M i * f i) :
    ∑ o, w o * exp (γ/3 * (fee η γ v u (a o) - mean u M)) ≤
      exp (γ/3 * (Fintype.card (Cell X D) * γ + η * √(Fintype.card (Cell X D) : ℝ))) := by
  let d : ℝ := Fintype.card D
  let m : ℝ := Fintype.card X
  have dp : 1 ≤ d := by unfold d; exact_mod_cast (show 1 ≤ Fintype.card D from Fintype.card_pos)
  have dpos : 0 < d := by linarith
  have mp : 0 ≤ m := by unfold m; positivity
  have hp := block_mem hv.1
  let c := fun i => u i + γ + η * √(radius v i)
  have hg' := hg.1; have he' := he.1
  have each (i) : exp (γ/3 * fee η γ v u i) ≤ 1 + γ/3 * c i / radius v i := by
    have r := radius_pos hv pos i
    have b : radius v i ≤ 1 := (div_le_iff₀ dpos).mpr (by rw [one_mul]; exact (mass_le hp i.1).trans dp)
    have h : c i ≤ 3 := by
      have s := mul_le_one₀ he.2 (sqrt_nonneg _) (Real.sqrt_le_one.mpr b)
      unfold c; linarith [mass_le hu.1 i,hg.2]
    have t : 0 ≤ c i := by unfold c; have := hu.1.1 i; positivity
    unfold fee; rw [← mul_div_assoc]
    exact ix_scalar r hg' (by change 0 ≤ γ/3*c i; positivity) (by change γ/3*c i ≤ γ; nlinarith)
  have pp (x) : 0 < block v x := by
    obtain ⟨a⟩ := ‹Nonempty D›
    have h : 0 < block v x / d := radius_pos hv pos (x,a,true)
    simpa using (lt_div_iff₀ dpos).mp h
  have eq (i : Cell X D) : block v i.1 * M i * (γ/3 * c i / radius v i) =
      γ/3 * (d*(u i * M i) + M i * (d*γ + η * √d * √(block v i.1))) := by
    unfold c radius; change block v i.1 * M i * (γ/3 * (u i+γ+η*√(block v i.1/d)) / (block v i.1/d)) = _
    have bs := pp i.1; have ds := sqrt_pos_of_pos dpos
    rw [sqrt_div bs.le]
    have e : d / √d = √d := by rw [div_eq_iff ds.ne',← sq,sq_sqrt dpos.le]
    rw [show d*γ + η*√d*√(block v i.1) = d*(γ + η*(√(block v i.1)/√d)) by
      rw [mul_add,show d * (η * (√(block v i.1) / √d)) = η * (d / √d) * √(block v i.1) by ring,e]]
    field_simp; ring
  have cost : ∑ x, (d*γ + η * √d * √(block v x)) ≤
      Fintype.card (Cell X D) * γ + η * √(Fintype.card (Cell X D) : ℝ) := by
    rw [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← mul_sum]
    have card : (Fintype.card (Cell X D):ℝ) = m*d*2 := by simp [Cell,m,d,mul_assoc]
    rw [card]
    refine add_le_add (by change m*(d*γ) ≤ _; nlinarith [mul_nonneg mp (mul_nonneg dpos.le hg'.le)]) ?_
    calc
      _ ≤ η * √d * √m := mul_le_mul_of_nonneg_left (sqrt_sum hp) (by positivity)
      _ = η * √(m*d) := by rw [sqrt_mul mp]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sqrt_le_sqrt (by nlinarith [mul_nonneg mp dpos.le])) he'.le
  have calc_mom : ∑ o, w o * exp (γ/3 * fee η γ v u (a o)) ≤
      1 + γ/3 * (mean u M + (Fintype.card (Cell X D) * γ + η * √(Fintype.card (Cell X D) : ℝ))) := by
    refine le_trans (sum_le_sum (s := univ) (fun o _ => mul_le_mul_of_nonneg_left (each (a o)) (hw.1 o))) ?_
    simp only [mul_add (w _),mul_one,sum_add_distrib,hw.2]
    rw [mom (fun i => γ/3 * c i / radius v i)]
    simp only [eq,← mul_sum,sum_add_distrib]
    rw [row_avg M hm (fun x => d*γ + η * √d * √(block v x))]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (add_le_add_right cost _) (by positivity)) _
  simp only [mul_sub (γ/3),exp_sub,← mul_assoc (w _),div_eq_mul_inv _ (exp _),← sum_mul]
  rw [← div_eq_mul_inv,div_le_iff₀ (exp_pos _),← exp_add]
  refine calc_mom.trans (le_trans ?_ (add_one_le_exp _)); exact le_of_eq (by ring)

#print axioms fee_mgf
end
end TransportGame.Categorical
