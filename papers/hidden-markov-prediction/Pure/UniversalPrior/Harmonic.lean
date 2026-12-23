import Pure.UniversalPrior.Reciprocal
import Pure.UniversalPrior.Normalized

/-! A computable atomless source on which normalized prediction succeeds
at every random history. Trial n has independent success chance 1/(n+2). -/
namespace UniversalPrior.Harmonic
open Filter Primrec
open scoped Topology

noncomputable def law := Reciprocal.law Nat.succ

theorem source : Source law := Reciprocal.source _ Primrec.succ

theorem law_step (x : Word) (b : Bool) : law (x ++ [b]) = law x *
    ((if b = true then 1 else (x.length:ℝ)+1)/((x.length:ℝ)+2)) := by
  unfold law
  rw [Reciprocal.step]; congr 1
  cases b <;> simp [val] <;> field_simp <;> ring

theorem bound (x : Word) : 0 < law x ∧ law x * (x.length+1:ℝ) ≤ 1 := by
  induction x using List.reverseRecOn with
  | nil => simp [source.root]
  | append_singleton x b ih =>
    rw [law_step,List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,
      show (x.length:ℝ) + 1 + 1 = x.length + 2 by ring,mul_assoc,div_mul_cancel₀ _ (by positivity)]
    have hp := ih.1
    constructor
    · split <;> positivity
    · exact (mul_le_mul_of_nonneg_left (by split <;> simp) hp.le).trans ih.2

private theorem decay {f : ℕ → ℝ} (hf : ∀ n, 0 ≤ f n)
    (hb : ∀ n, f n * (n+1:ℝ) ≤ 1) : Tendsto f atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro e he
  obtain ⟨N,hN⟩ := exists_nat_gt (1/e)
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (hf n)]
  have ht := hN.trans_le (Nat.cast_le.mpr hn)
  exact lt_of_mul_lt_mul_right ((hb n).trans_lt (by linarith [(div_lt_iff₀ he).mp ht])) (by positivity)

theorem atomless : Atomless law := fun α =>
  decay (fun n => (bound _).1.le) (fun n => by simpa [pref] using (bound (pref α n)).2)

theorem conditional (x : Word) : law (x++[true]) / law x = 1 / (x.length+2:ℝ) := by
  rw [law_step,mul_div_cancel_left₀ _ (bound _).1.ne']; simp

theorem vanishing (α : ℕ → Bool) : Tendsto (minority law α) atTop (𝓝 0) := by
  apply decay
  · intro n
    exact le_min (div_nonneg (source.nonneg _) (source.nonneg _)) (div_nonneg (source.nonneg _) (source.nonneg _))
  · intro n
    unfold minority
    apply (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity : 0 ≤ (n:ℝ)+1)).trans
    rw [conditional,show (pref α n).length = n by simp [pref]]
    field_simp; linarith

theorem predicts {M : Word → ℝ} (hu : Universal M) {α : ℕ → Bool} (ha : MuTests law α) :
    Tendsto (fun n => normalized M α n - raw law α n) atTop (𝓝 0) :=
  normalized_of_tests source hu ha (vanishing α)

#print axioms predicts
#print axioms atomless
end UniversalPrior.Harmonic
