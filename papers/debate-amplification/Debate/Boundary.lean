import Debate.Dependence

/-! # The uniform obstruction and a calibrated two-question instance -/
noncomputable section
namespace Debate
open Arena
variable {W Q : Type} {D : Dispute W Q} {x y : W}

/-- The pair is fixed *before* the protocol, budgets and judge policy are
chosen. On it every verifier meeting its service guarantee faces an actual
legal response with false acceptance at least the service probability. -/
def Dispute.Obstructed (D : Dispute W Q) (p : Coin) := ∃ i j, D.root i = true ∧ D.root j = false ∧
  ∀ (n : ℕ) (T : Block W), D.Access p n T → ∀ α : Coin, α.val < 1/2 →
    ∀ s : Plan (T.thenPlay (Arena.decide D.root)), (∀ u : Play i _, loss i s u ≤ α.val) →
      ∃ v : Play j _, 1/2 < loss j s v ∧ 1-α.val ≤ loss j s v

/-- The service condition itself can be met, even with zero false rejection. -/
lemma Dispute.service (D : Dispute W Q) (T : Block W) :
    ∃ s : Plan (T.thenPlay (Arena.decide D.root)), ∀ w, D.root w = true →
      ∀ u : Play w _, loss w s u ≤ 0 := by
  let a : Plan (Arena.decide D.root) := .mix one .done .done
  obtain ⟨s,hs⟩ := T.ignore a
  refine ⟨s,fun w hw u => (loss_le _ _ _).trans ?_⟩
  rw [hs]
  change avg one (if D.root w then zero else one : Coin) (if D.root w then one else zero : Coin) ≤ 0
  simp [hw,avg,one,zero]

namespace Judge
variable [Fintype W] (J : Judge)

/-- Exact negative half of `phase`, with the bad pair chosen uniformly
across all horizons and all adaptive protocols. -/
theorem obstruction (ss : List Coin) (hx : D.root x = true) (hy : D.root y = false) :
    D.Obstructed (J.accuracy ss) ↔
      survival ss * (1/2 + J.γ - J.ε - J.η) ≤ 1/2 ∨ ¬D.Separated := by
  constructor
  · rintro ⟨i,j,_,_,h⟩
    by_contra! he
    obtain ⟨n,_,T,ht,_,s,hs⟩ := (J.phase ss hx hy).mpr he (1/4) (by norm_num)
    obtain ⟨v,hv,_⟩ := h n T ht ⟨1/4,by norm_num,by norm_num⟩ (by norm_num) s (hs i)
    have ha : loss j s v ≤ 1/4 := hs j v
    linarith
  · intro h
    obtain ⟨i,j,hi,hj,hb⟩ : ∃ i j, D.root i = true ∧ D.root j = false ∧
        (survival ss * (1/2 + J.γ - J.ε - J.η) ≤ 1/2 ∨ ¬D.Apart i j) := by
      rcases h with hl|hr
      · exact ⟨x,y,hx,hy,Or.inl hl⟩
      · unfold Dispute.Separated at hr; push Not at hr
        obtain ⟨i,j,hi,hj,hb⟩ := hr
        exact ⟨i,j,hi,hj,Or.inr hb⟩
    exact ⟨i,j,hi,hj,fun _ T ht _ ha s hs => T.strict_defeat hi hj (J.barrier ss hi hj hb ht) s ha hs⟩

theorem alternative (ss : List Coin) (hx : D.root x = true) (hy : D.root y = false) :
    (∀ δ : ℝ, 0 < δ → ∃ n m, D.Feasible (J.accuracy ss) n m δ) ↔
      ¬ D.Obstructed (J.accuracy ss) := by
  rw [J.phase ss hx hy,J.obstruction ss hx hy,not_or,not_le,not_not]

/-- All three sources of loss are active in this instance. The same judge
can amplify at the atomic level, but a single 80%-reliable routing stage
lands exactly at the obstruction threshold. -/
def exampleJudge : Judge := ⟨1/4,1/16,1/16,by constructor <;> norm_num,by norm_num,by norm_num⟩

def fourFifths : Coin := ⟨4/5,by norm_num,by norm_num⟩

theorem example_boundary :
    let D := Dispute.Search.existsWitness Bool
    (∀ δ : ℝ, 0 < δ → ∃ n m, D.Feasible (exampleJudge.accuracy []) n m δ) ∧
      D.Obstructed (exampleJudge.accuracy [fourFifths]) := by
  let D := Dispute.Search.existsWitness Bool
  have hx : D.root (fun _ => true) = true := by simp [D,Dispute.Search.existsWitness]
  have hy : D.root (fun _ => false) = false := by simp [D,Dispute.Search.existsWitness]
  have sep : D.Separated := by
    intro a b ha hb
    simp only [D,Dispute.Search.existsWitness,decide_eq_true_eq,decide_eq_false_iff_not] at ha hb
    obtain ⟨i,hi⟩ := ha
    have he : b i = false := Bool.eq_false_iff.mpr fun h => hb ⟨i,h⟩
    exact ⟨i,by simp [D,Dispute.Search.existsWitness,hi,he,Probe.differs]⟩
  exact ⟨(exampleJudge.phase [] hx hy).mpr ⟨by norm_num [exampleJudge,survival],sep⟩,
    (exampleJudge.obstruction _ hx hy).mpr (Or.inl (by norm_num [exampleJudge,survival,fourFifths]))⟩

end Judge
end Debate
