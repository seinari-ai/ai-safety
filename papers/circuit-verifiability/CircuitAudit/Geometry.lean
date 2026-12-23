import CircuitAudit.Model

/-! The nuisance-flat formula. A flat fixes the *price paid* for observing
 changes unrelated to the target. Inside this flat we can optimize the *gross*
 rank by paired sampling. The maximizing observations need not span the flat. -/
namespace CircuitAudit
open Finset Classical
noncomputable section
namespace DefectFamily
variable {C : CircuitClass} (B : DefectFamily C)

def Flat (F : Finset C.X) := ∀ x, B.nuisance (insert x F) = B.nuisance F → x ∈ F

theorem close (T : Finset C.X) : ∃ F, B.Flat F ∧ T ⊆ F ∧ B.nuisance F = B.nuisance T := by
  let good := (univ : Finset C.X).powerset.filter fun F => T ⊆ F ∧ B.nuisance F = B.nuisance T
  obtain ⟨F, hf, mx⟩ := good.exists_max_image Finset.card ⟨T, by simp [good]⟩
  obtain ⟨_, ht, he⟩ := mem_filter.mp hf
  refine ⟨F, ?_, ht, he⟩
  intro x hx
  by_contra h
  have m := mx (insert x F) (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),
    ht.trans (subset_insert _ _), hx.trans he⟩)
  rw [card_insert_of_notMem h] at m
  omega
/-- `H` is already inspected. The contracted ranks measure the additional
 information. `g` is how much gross rank must still be found on this flat. -/
def Cuts (H : Finset C.X) (p q : ℕ) :=
  let a := (rowRank C.a).afterSet H
  let b := (rowRank C.b).afterSet H
  ∃ F, B.Flat F ∧ H ⊆ F ∧
    let g := B.risk ⊤ + B.nuisance F - (q + loss ⊤ (C.hidden H))
    g ≤ 2*p ∧ g ≤ a.r F + b.r F ∧ ∀ U ⊆ F, g ≤ p + a.r U + b.r (F \ U)

theorem cuts_iff (H : Finset C.X) (p q : ℕ) : B.Cuts H p q ↔
    ∃ T : Finset C.X, T.card ≤ p ∧ B.risk (C.hidden (H ∪ T)) ≤ q := by
  have sample := fun F => ((rowRank C.a).afterSet H).paired_sampling
    ((rowRank C.b).afterSet H) F p (B.risk ⊤ + B.nuisance F - (q + loss ⊤ (C.hidden H)))
  constructor
  · rintro ⟨F, _, hh, hc⟩
    obtain ⟨T, ht, ht', hg⟩ := (sample F).mpr hc
    have := B.accounting (H ∪ T)
    have := B.nuisance_mono (union_subset hh ht)
    have := (rowRank C.a).mono (show H ⊆ H ∪ T from subset_union_left)
    have := (rowRank C.b).mono (show H ⊆ H ∪ T from subset_union_left)
    simp only [Rank.afterSet, C.trace_rank] at hg
    exact ⟨T, ht', by omega⟩
  · rintro ⟨T, ht, hq⟩
    obtain ⟨F, hf, hs, hn⟩ := B.close (H ∪ T)
    have := B.accounting (H ∪ T)
    refine ⟨F, hf, subset_union_left.trans hs, (sample F).mp ⟨T, subset_union_right.trans hs, ht, ?_⟩⟩
    simp only [Rank.afterSet, C.trace_rank]
    omega

def CutCondition (p q : ℕ) := B.Cuts ∅ p q

theorem cut_iff (p q : ℕ) : B.CutCondition p q ↔
    ∃ T : Finset C.X, T.card ≤ p ∧ B.risk (C.hidden T) ≤ q := by
  simpa only [CutCondition, empty_union] using B.cuts_iff ∅ p q

/-- Every obstruction has a numerical size, the least residual dimension. -/
def residual (p : ℕ) := Nat.find (show ∃ q, B.CutCondition p q from
  ⟨B.risk ⊤, (B.cut_iff _ _).mpr ⟨∅, by simp⟩⟩)

theorem residual_spec (p : ℕ) : B.CutCondition p (B.residual p) := Nat.find_spec _

theorem residual_le {p q : ℕ} : B.residual p ≤ q ↔ B.CutCondition p q := by
  constructor
  · intro h
    obtain ⟨T, ht, hq⟩ := (B.cut_iff _ _).mp (B.residual_spec p)
    exact (B.cut_iff _ _).mpr ⟨T, ht, hq.trans h⟩
  · exact Nat.find_min' _

end DefectFamily

def StructuralAuditabilityCond (C : CircuitClass) (B : DefectFamily C) :=
  B.CutCondition C.traces C.reads

end
end CircuitAudit
