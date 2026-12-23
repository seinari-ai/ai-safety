import Pure.UniversalPrior.Published

/-! Computable binary probability sources and their random histories.
The two enumerable cuts of μ are represented by lower approximations to
μ and 1−μ. Randomness uses the universal semimeasure criterion. -/
namespace UniversalPrior
structure Source (μ : Word → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  root : μ [] = 1
  step : ∀ x, μ (x++[false]) + μ (x++[true]) = μ x
  lower : Lower μ
  upper : Lower (fun x => 1 - μ x)

def Atomless (μ : Word → ℝ) : Prop :=
  ∀ α : ℕ → Bool, Filter.Tendsto (fun n => μ (pref α n)) Filter.atTop (nhds 0)

def MuRandom (μ : Word → ℝ) (α : ℕ → Bool) : Prop :=
  ∀ S, Semimeasure S → Lower S → ∃ C : ℝ, 0 < C ∧ ∀ n, S (pref α n) ≤ C * μ (pref α n)

variable {μ M : Word → ℝ} {α : ℕ → Bool}

theorem Source.semi (h : Source μ) : Semimeasure μ :=
  ⟨h.nonneg,h.root.le,fun x => (h.step x).le⟩

theorem Universal.pos (h : Universal M) (x : Word) : 0 < M x := by
  have hp := (universal_iff.mp h).2.2.toDominant.pos x
  unfold ratio at hp
  exact pos_of_mul_pos_right hp (by positivity)

theorem muRandom_iff (hu : Universal M) : MuRandom μ α ↔
    ∃ c : ℝ, 0 < c ∧ ∀ n, c < μ (pref α n) / M (pref α n) := by
  obtain ⟨hm,hl,hd⟩ := universal_iff.mp hu
  constructor
  · intro h
    obtain ⟨C,hC,hb⟩ := h M hm hl
    refine ⟨1/(C+1),by positivity,fun n => ?_⟩
    have hp := hu.pos (pref α n)
    have hμ := pos_of_mul_pos_right (hp.trans_le (hb n)) hC.le
    rw [div_lt_div_iff₀ (by positivity) hp]
    linarith [hb n]
  · rintro ⟨c,hc,h⟩ S hs he
    obtain ⟨d,hd',hg⟩ := hd S hs he
    refine ⟨1/(c*d),by positivity,fun n => ?_⟩
    have ht := (lt_div_iff₀ (hu.pos _)).mp (h n)
    have hb := (mul_le_mul_of_nonneg_left (hg (pref α n)) hc.le).trans ht.le
    rw [← mul_assoc] at hb
    rwa [one_div,le_inv_mul_iff₀ (by positivity)]
end UniversalPrior
