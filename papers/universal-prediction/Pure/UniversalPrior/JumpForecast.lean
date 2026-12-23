import Pure.UniversalPrior.JumpLimit

/-! Positive side of Lattimore–Hutter §7, question 2. The oracle computes
arbitrary-precision rational values of exact real martingales. -/
namespace UniversalPrior
open Filter Primrec Oracle Hellinger Real
open scoped Topology

def JumpRandom (α : ℕ → Bool) : Prop := ∀ t, Fair t → ComputableReal t →
  ∃ C, ∀ n, t (pref α n) ≤ C

variable {M : Word → ℝ} {α : ℕ → Bool}

private theorem half : LimitReal (fun _ : Word => (1:ℝ)/2) := by
  simpa [val,one_add_one_eq_two] using LimitReal.code (Primrec.const (α := Word) ((1,1) : ℕ × ℕ))

private theorem modSq {f g : Word → ℝ} (hf : LimitReal f) (hg : LimitReal g) :
    LimitReal (fun x => (f x - g x)^2) := by
  have u := (hf.mul hf).add (hg.mul hg)
  have v := (hf.mul hg).add (hf.mul hg)
  convert u.sub v (fun x => by nlinarith [sq_nonneg (f x - g x)]) using 1
  ext x; ring

theorem Hellinger.effective (hu : Universal M) : ComputableReal (complete (capital M)) := by
  have h := (universal_iff.mp hu).2.1
  have ll := LimitReal.lower h
  have hp (b : Bool) : LimitReal (prob M b) :=
    (ll.comp (list_append.comp .id (.const [b]))).div ll hu.pos
  have hl : LimitReal (loss M) :=
    (modSq (hp false).sqrt half.sqrt).add (modSq (hp true).sqrt half.sqrt)
  have one : LimitReal (fun _ : Word => (1:ℝ)) := by
    simpa [val] using LimitReal.code (Primrec.const (α := Word) ((1,0) : ℕ × ℕ))
  have hs : LimitReal (capital M) := by
    unfold capital; simpa only [mul_one_div] using (LimitReal.lower h.toRatio).sqrt.mul (one.add (hl.past.mul half))
  have hav : LimitReal (fun x => (capital M (x++[false])+capital M (x++[true]))/2) := by
    simpa only [mul_one_div,id_eq] using ((hs.comp (list_append.comp .id (.const [false]))).add
      (hs.comp (list_append.comp .id (.const [true])))).mul half
  have he : LimitReal (slack (capital M)) := hs.sub hav (fun x => sub_nonneg.mp (slack_nonneg (super hu) x))
  exact (hs.add he.past).computable

/-- The two one-step errors together are square summable. Both the raw
and normalized forecast on the observed bit converge to fair coin. -/
theorem JumpRandom.forecasts (hr : JumpRandom α) (hu : Universal M) :
    Summable (fun n => loss M (pref α n)) ∧
    Summable (fun n => (prob M false (pref α n) - 1/2)^2 + (prob M true (pref α n) - 1/2)^2) ∧
    Tendsto (raw M α) atTop (𝓝 (1/2)) ∧ Tendsto (normalized M α) atTop (𝓝 (1/2)) := by
  have hs := finite_loss hu (hr _ (completion (super hu)) (Hellinger.effective hu))
  exact ⟨hs,finite_sq hu hs,Hellinger.forecasts hu hs⟩

#print axioms Oracle.LimitReal.computable
#print axioms Hellinger.effective
#print axioms JumpRandom.forecasts
end UniversalPrior
