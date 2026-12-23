import Pure.UniversalPrior.SchnorrRound
import Pure.UniversalPrior.SchnorrMenu
import Pure.UniversalPrior.WeakReplay

/-! The agenda, epoch and cut projections shared by masked replays. -/
namespace UniversalPrior.Weak
open scoped Classical
noncomputable section
abbrev SAgenda := List (ℕ × Mask)
abbrev SLedger := List Word × SAgenda
abbrev SRecord := ℕ → Round → ℕ → SLedger

def sslots (s : SAgenda) (j : ℕ) := (s.filter (fun r => r.1 == j)).map Prod.snd
def higher (s : SAgenda) (j : ℕ) := (s.filter (fun r => decide (r.1 < j))).map Prod.snd
def lowerChunks (s : SAgenda) (j : ℕ) := (s.filter (fun r => decide (j < r.1))).map (fun r => r.2.1)
def epoch (t : ℕ) := max t.unpair.1 t.unpair.2

def scuts (r : SRecord) : Event := fun i v y => ∃ t, y ∈ (r i v t).1

theorem mem_sslots {s : SAgenda} {j : ℕ} {h : Mask} : h ∈ sslots s j ↔ (j,h) ∈ s := by simp [sslots]

theorem mem_higher {s : SAgenda} {j : ℕ} {h : Mask} : h ∈ higher s j ↔ ∃ k < j, (k,h) ∈ s := by
  simp [higher,and_comm]

theorem mem_lowerChunks {s : SAgenda} {j : ℕ} {x : Word} :
    x ∈ lowerChunks s j ↔ ∃ k > j, ∃ g, (k,g) ∈ s ∧ g.1 = x := by
  simp [lowerChunks,and_comm]

end

end UniversalPrior.Weak
