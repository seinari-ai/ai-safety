import Pure.UniversalPrior.Transfer
import Pure.UniversalPrior.Mixture

/-! Transport the fair-coin ratio result to the semimeasure formulation.
Both directions of the change of units preserve lower semicomputability. -/
namespace UniversalPrior
open Filter
open scoped Topology Classical

structure Semimeasure (M : Word → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ M x
  root : M [] ≤ 1
  step : ∀ x, M (x ++ [false]) + M (x ++ [true]) ≤ M x

def DominantM (M : Word → ℝ) : Prop :=
  ∀ S, Semimeasure S → Lower S → ∃ c : ℝ, 0 < c ∧ ∀ x, c * S x ≤ M x

noncomputable def ratio (M : Word → ℝ) (x : Word) := (2:ℝ)^x.length * M x

variable {M : Word → ℝ}

theorem Semimeasure.toSuper (hm : Semimeasure M) : Super (ratio M) := by
  refine ⟨fun x => mul_nonneg (by positivity) (hm.nonneg x), by simpa [ratio] using hm.root, ?_⟩
  intro x
  simp only [ratio, List.length_append, List.length_singleton, pow_succ', ← mul_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left (hm.step x) (by positivity)

theorem Lower.toRatio (hl : Lower M) : Lower (ratio M) := by
  have hw : Primrec (fun x : Word => (2^x.length, (0:ℕ))) :=
    (prim_pow2.comp Primrec.list_length).pair (.const 0)
  unfold ratio
  simpa [val] using hl.scale hw (fun x => by simp [val])

theorem Super.toSemimeasure {r : Word → ℝ} (hr : Super r) :
    Semimeasure (fun x => r x / (2:ℝ)^x.length) := by
  refine ⟨fun x => div_nonneg (hr.nonneg x) (by positivity), by simpa using hr.root, ?_⟩
  intro x
  simp only [List.length_append, List.length_singleton, pow_succ', ← add_div, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr (hr.step x))
    (by positivity)

theorem Lower.toSemimeasure {r : Word → ℝ} (hl : Lower r) :
    Lower (fun x => r x / (2:ℝ)^x.length) := by
  have hw : Primrec (fun x : Word => ((1:ℕ), 2^x.length - 1)) :=
    (Primrec.const 1).pair (Primrec.nat_sub.comp (prim_pow2.comp Primrec.list_length) (.const 1))
  have hv (x : Word) : val (1, 2^x.length - 1) = 1 / (2:ℝ)^x.length := by
    have h : 1 ≤ (2:ℕ)^x.length := Nat.two_pow_pos _
    simp [val, Nat.cast_sub h]
  simpa only [hv, one_div, ← div_eq_inv_mul] using hl.scale hw (fun x => by rw [hv]; positivity)

theorem DominantM.toDominant (hd : DominantM M) : Dominant (ratio M) := by
  intro r hr hl
  let S (x : Word) := r x / (2:ℝ)^x.length
  have hs : Semimeasure S := hr.toSemimeasure
  have he : Lower S := hl.toSemimeasure
  obtain ⟨c, hc, h⟩ := hd S hs he
  refine ⟨c, hc, fun x => ?_⟩
  simpa only [S, ← mul_div_assoc, div_le_iff₀' (by positivity : (0:ℝ) < 2^x.length), ratio] using h x

noncomputable def raw (M : Word → ℝ) (α : ℕ → Bool) (n : ℕ) :=
  M (pref α (n+1)) / M (pref α n)

noncomputable def normalized (M : Word → ℝ) (α : ℕ → Bool) (n : ℕ) :=
  M (pref α (n+1)) / (M (pref α n ++ [false]) + M (pref α n ++ [true]))

def MassErrorAt (M : Word → ℝ) (α : ℕ → Bool) (ε : ℝ) (n : ℕ) : Prop :=
  1/2 + ε < raw M α n ∧ 1/2 + ε < normalized M α n

theorem errorAt_ratio (α : ℕ → Bool) (ε : ℝ) : ErrorAt (ratio M) α ε = MassErrorAt M α ε := by
  funext n
  simp only [ErrorAt, MassErrorAt, raw, normalized, pref_succ, ratio, List.length_append,
    List.length_singleton, pow_succ', ← mul_add, ← mul_assoc]
  rw [mul_div_mul_left _ _ (by positivity), mul_div_mul_left _ _ (by positivity)]

private theorem no_limit {f : ℕ → ℝ} {ε : ℝ} (hε : 0 < ε)
    (h : ∀ N, ∃ n ≥ N, 1/2 + ε < f n) : ¬ Tendsto f atTop (𝓝 (1/2)) := by
  intro ht
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (lt_add_of_pos_right _ hε)))
  obtain ⟨n, hn, he⟩ := h N
  exact he.not_ge (hN n hn).le

/-- The strict lower bound on fair-coin mass divided by the universal prior,
uniform over the prefixes of this history. -/
theorem Random.fair_lower {α : ℕ → Bool} (ha : Random α) (hm : Semimeasure M)
    (hl : Lower M) (hd : DominantM M) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c < (1 / (2:ℝ)^n) / M (pref α n) := by
  obtain ⟨C, hC⟩ := ha _ hm.toSuper hl.toRatio
  have hpos := hd.toDominant.pos
  have hCpos := (hpos _).trans_le (hC 0)
  refine ⟨1 / (C+1), by positivity, fun n => ?_⟩
  rw [div_div]
  simpa [ratio, pref] using one_div_lt_one_div_of_lt (hpos _) ((hC n).trans_lt (lt_add_one C))

/-- Simultaneous overshoots have positive lower density. Neither actual-bit
forecast converges to the fair-coin probability. -/
theorem mass_transfer_with {P : (ℕ → Bool) → Prop} (hm : Semimeasure M) (hl : Lower M) (hd : DominantM M)
    (h : ∀ r, Super r → Lower r → Dominant r → ∃ α, P α ∧ Random α ∧ Errors r α ∧ DenseErrors r α) :
    ∃ α, P α ∧ Random α ∧ (∃ ε : ℝ, 0 < ε ∧ ∃ B K : ℕ, ∀ n,
      n ≤ B * (((Finset.range n).filter (MassErrorAt M α ε)).card + K)) ∧
      ¬ Tendsto (raw M α) atTop (𝓝 (1/2)) ∧ ¬ Tendsto (normalized M α) atTop (𝓝 (1/2)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c < (1 / (2:ℝ)^n) / M (pref α n)) := by
  obtain ⟨α, hP, ha, ⟨ε, hε, he⟩, hden⟩ := h _ hm.toSuper hl.toRatio hd.toDominant
  rw [errorAt_ratio] at he
  refine ⟨α, hP, ha, by simpa only [DenseErrors, errorAt_ratio] using hden,
    no_limit hε fun N => ?_, no_limit hε fun N => ?_, ha.fair_lower hm hl hd⟩
  · obtain ⟨n, hn, hraw, _⟩ := he N
    exact ⟨n, hn, hraw⟩
  · obtain ⟨n, hn, _, hnorm⟩ := he N
    exact ⟨n, hn, hnorm⟩

theorem mass_transfer (hm : Semimeasure M) (hl : Lower M) (hd : DominantM M)
    (h : ∀ r, Super r → Lower r → Dominant r → ∃ α, Random α ∧ Errors r α ∧ DenseErrors r α) :
    ∃ α, Random α ∧ (∃ ε : ℝ, 0 < ε ∧ ∃ B K : ℕ, ∀ n,
      n ≤ B * (((Finset.range n).filter (MassErrorAt M α ε)).card + K)) ∧
      ¬ Tendsto (raw M α) atTop (𝓝 (1/2)) ∧ ¬ Tendsto (normalized M α) atTop (𝓝 (1/2)) ∧
      (∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, c < (1 / (2:ℝ)^n) / M (pref α n)) := by
  simpa only [true_and] using mass_transfer_with (P := fun _ => True) hm hl hd
    (by simpa only [true_and] using h)

end UniversalPrior
