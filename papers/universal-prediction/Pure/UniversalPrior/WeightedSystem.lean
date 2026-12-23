import Pure.UniversalPrior.WeightedMeasure
import Pure.UniversalPrior.Masked

/-! The biased coin has full support and accepts every row. Thus its certified
reserve is the exact mass of its paired block, with zero row-entry gap. -/
namespace UniversalPrior.Weighted
open Weak MeasureTheory Bernoulli Primrec

private theorem lower (w : Bias) (x : Word) : 1/(2:ℝ)^(w.base*x.length) ≤ law w.p x := by
  induction x using List.reverseRecOn with
  | nil => simp [law]
  | append_singleton l b ih =>
    rw [Bernoulli.step,List.length_append,List.length_singleton,Nat.mul_succ,pow_add]
    exact le_trans (by rw [← one_div_mul_one_div, mul_comm])
      (mul_le_mul (w.small b) ih (by positivity) (chance_pos w _).le)

private theorem upper (w : Bias) {x : Word} {d : ℕ} (h : x.length = w.base*d) :
    mass w (Weak.cyl x) ≤ 1/(2:ℝ)^d := by
  let q := max (chance w.p false) (chance w.p true)
  have hq : 0 < q := lt_max_of_lt_left (chance_pos w _)
  have hq' : q^w.base ≤ 1/2 := by
    unfold q; rcases max_choice (chance w.p false) (chance w.p true) with he|he <;> rw [he] <;> apply w.large
  have bound (y : Word) : law w.p y ≤ q^y.length := by
    induction y using List.reverseRecOn with
    | nil => simp [law]
    | append_singleton y b ih =>
      rw [Bernoulli.step,List.length_append,List.length_singleton,pow_succ']
      refine mul_le_mul ?_ ih (law_pos w _).le hq.le
      cases b; exact le_max_left _ _; exact le_max_right _ _
  rw [cyl_mass]; apply (bound x).trans
  rw [h,pow_mul,← one_div_pow]
  exact pow_le_pow_left₀ (by positivity) hq' _

private theorem full (w : Bias) : PrimrecPred (fun y => 0 < law w.p y) :=
  (Primrec.eq.comp (Primrec.id (α := Word)) .id).of_eq (fun y => iff_of_true rfl (law_pos w y))

private theorem inside (w : Bias) (i y) : y++[w.x] <+: early w i y := by
  refine ⟨List.replicate (i+2) w.x ++ List.replicate (i+3) (!w.x),?_⟩
  simp [early,pattern,List.replicate_succ]

private theorem cuts (w : Bias) : Lower (ρ w) ∧ Lower (fun i => 1-ρ w i) := by
  simpa only [pattern_mass] using And.intro ((source w.comp).lower.pull (prim_pattern w))
    ((source w.comp).upper.pull (prim_pattern w))

noncomputable def system (w : Bias) : Masked.System where
  μ := law w.p
  src := source w.comp
  ν := coin w
  prob := inferInstance
  cylinder := cyl_mass w
  support := full w
  x := w.x
  row := fun _ => True
  row_eff := (full w).of_eq (fun y => iff_of_true (law_pos w y) trivial)
  cell := early w
  cell_eff := prim_early w
  inside := inside w
  len := early_length w
  ρ := ρ w
  ρ_pos := ρ_pos w
  ρ_lt := fun i => (sub_pos.mp (keep_pos w i)).le
  ρ_low := (cuts w).1
  ρ_up := (cuts w).2
  ρ_bound := ⟨id,.id,fun k => (ρ_le w k).trans (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) (by unfold span; omega)))⟩
  cell_mass := fun i y _ => (law_early w i y).le
  good := fun _ => True
  sibling := chance w.p (!w.x)
  sib_pos := fun _ _ _ => law_pos w _
  sibling_pos := chance_pos w _
  sib_mass := fun y _ => (Bernoulli.step w.p y (!w.x)).ge
  slack := ρ w
  slack_pos := ρ_pos w
  slack_le := fun _ => le_rfl
  slack_low := (cuts w).1
  slack_up := (cuts w).2
  gap := 0
  base := w.base
  base_pos := w.base_pos
  small := fun y _ => lower w y
  large := fun y d h => by rw [← cyl_mass]; exact upper w h
  margin := fun i => by simpa [early_length,law_early,show law w.p [] = 1 by simp [law]] using lower w (early w i [])
  period := 1
  period_pos := by decide
  reserve := by
    intro i n z h _
    have eq : {α : Path | ((True ∧ 0 < law w.p (pref α n)) ∧ True) ∧ α ∈ Weak.cyl (early w i (pref α n))} =
        block w i n := by ext α; simp [block,law_pos w]
    rw [eq]
    change ρ w i * law w.p z ≤ mass w (Weak.cyl z ∩ block w i n)
    rw [block_mass w _ _ h,cyl_mass]

end UniversalPrior.Weighted
