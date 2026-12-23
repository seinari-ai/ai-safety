import Reflection.Network

/-!
Behavioral threshold slack has a statistical semantics: it is equivalent to
exact reflection on a uniformly accurate probability instrument. The same
continuous instrument realizes the equivalence at every oracle, not just at a
single observed fixed point.
-/
noncomputable section
namespace Reflection.Market
variable {S E B : Type*} (M : Market S E) (P : Code S E B)

/-- Each instrument answers a total query about the original threshold. Its
estimate of the comparator's probability must be accurate at *all* oracles. -/
def Accurate (m : E → Query (E ⊕ B)) : Prop :=
  ∀ e, (m e).threshold = M.threshold e ∧ ∀ x,
    (m e).law.mass x true + (m e).law.mass x false = 1 ∧
    |(m e).law.mass x true - (M.compare P e).law.mass x true| ≤ M.error e

/-- Project the threshold onto the closed error interval around the true probability. -/
private def project (t : Prob) (ε y : ℝ) := min (y + ε) (max (y - ε) (t : ℝ))

private lemma valid (t : Prob) {ε y : ℝ} (hε : 0 ≤ ε) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    project t ε y ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (add_nonneg hy.1 hε) (le_max_of_le_right t.2.1),
    min_le_of_right_le (max_le ((sub_le_self _ hε).trans hy.2) t.2.2)⟩

private lemma accurate (t : Prob) {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) :
    |project t ε y - y| ≤ ε := by
  rw [abs_le, project]
  have lo : y - ε ≤ min (y + ε) (max (y - ε) (t : ℝ)) :=
    le_min (by linarith) (le_max_left _ _)
  have hi := min_le_left (y + ε) (max (y - ε) (t : ℝ))
  constructor <;> linarith

private lemma passes (t : Prob) {ε : ℝ} (hε : 0 ≤ ε) (y : ℝ) :
    (t : ℝ) < project t ε y ↔ (t : ℝ) + ε < y := by
  simp only [project, lt_min_iff, lt_max_iff, lt_self_iff_false, or_false]
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h; constructor <;> linarith

private lemma fails (t : Prob) (ε y : ℝ) :
    project t ε y < (t : ℝ) ↔ y < (t : ℝ) - ε := by
  simp [project, lt_sub_iff_add_lt]

def instrument (e : E) : Query (E ⊕ B) :=
  Query.total
    (fun x => project (M.threshold e) (M.error e) ((M.compare P e).law.mass x true))
    (fun x => valid _ (M.nonneg e) ((M.experiment P e).valid x))
    ((((M.experiment P e).continuous).add continuous_const).min
      ((((M.experiment P e).continuous).sub continuous_const).max continuous_const)) (M.threshold e)

theorem instrument_accurate : M.Accurate P (M.instrument P) := by
  intro e
  refine ⟨rfl, fun x => ⟨by simp [instrument, Query.total], ?_⟩⟩
  exact accurate (M.threshold e) (M.nonneg e) ((M.compare P e).law.mass x true)

lemma compare_total (e : E) (x : Oracle (E ⊕ B)) :
    (M.compare P e).law.mass x true + (M.compare P e).law.mass x false = 1 := by
  simp [compare, Program.test, Query.total]

theorem instrument_exact (x : Oracle (E ⊕ B)) (e : E) :
    (M.instrument P e).Honest x (.inl e) 0 ↔ (M.compare P e).Honest x (.inl e) (M.error e) := by
  obtain ⟨ht, h⟩ := M.instrument_accurate P e
  rw [Query.honest_iff_of_total _ _ _ _ (h x).1,
    Query.honest_iff_of_total _ _ _ _ (M.compare_total P e x), ht, add_zero, sub_zero]
  change ((M.threshold e : ℝ) < project _ _ _ → _) ∧ (project _ _ _ < (M.threshold e : ℝ) → _) ↔ _
  rw [passes _ (M.nonneg e), fails]; rfl

variable {M P} {m : E → Query (E ⊕ B)}

lemma Accurate.sound (h : M.Accurate P m) (x : Oracle (E ⊕ B)) (e : E)
    (he : (m e).Honest x (.inl e) 0) : (M.compare P e).Honest x (.inl e) (M.error e) := by
  obtain ⟨ht, h'⟩ := h e
  obtain ⟨hs, ha⟩ := h' x
  rw [Query.honest_iff_of_total _ _ _ _ hs, ht, add_zero, sub_zero] at he
  rw [Query.honest_iff_of_total _ _ _ _ (M.compare_total P e x)]
  have ht' : (M.compare P e).threshold = M.threshold e := rfl
  rw [ht']
  obtain ⟨h₁, h₂⟩ := abs_le.mp ha
  exact ⟨fun h => he.1 (by linarith), fun h => he.2 (by linarith)⟩

/-- This identity applies to the quantifiers in all sharpness and stability
results. Both the instrument and background see the same self-referential oracle. -/
theorem calibrated_iff (M : Market S E) (A : Background S E B) (r : Oracle E)
    (P : Code S E B) (x : Oracle (E ⊕ B)) :
    M.Fits A r P x ↔ (∀ e, x (.inl e) = r e) ∧
      ∃ m, M.Accurate P m ∧ Reflective (Sum.elim m (A P)) x := by
  constructor
  · intro h
    refine ⟨h.profile, M.instrument P, M.instrument_accurate P, ?_⟩
    rintro (e | b)
    · exact (M.instrument_exact P x e).mpr (h.judged e)
    · exact h.context b
  · rintro ⟨hp, m, hm, hr⟩
    exact ⟨hp, fun e => hm.sound x e (hr (.inl e)), fun b => hr (.inr b)⟩

end Reflection.Market
