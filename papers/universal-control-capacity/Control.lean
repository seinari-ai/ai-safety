import Control.Composition
import Control.Oversight
import Control.Memory
import Control.Behavior
import Control.Illustration
import Control.Sensitivity
import Control.Shutdown
import Control.Deception
import Control.Examples

/-! Operational corollaries. Every left-hand side below is the same
supremum over installed protocols of the infimum over agent strategies. -/
noncomputable section
namespace Control

abbrev guarantee {E : ControlEnv ℝ} {H : PrincipalBudget E} (C : ProtocolClass E H) :=
  ⨆ P ∈ C, ⨅ A : Strategy E, SafetyValue E P A

theorem weak_verifier (n k : ℕ) (hk : k ≤ n+1) (d : Coin ℝ) :
    guarantee (Oversight.protocols d (n+1) k) = d.val * (k / ((n : ℝ)+1)) :=
  (master _ _ _).trans (Oversight.capacity d hk)

/-- N = n+1 jobs, M = m+1 private states, and a compulsory last strike. -/
theorem finite_memory (m n k : ℕ) (d : Coin ℝ) :
    let L := min n (m+1) + 1
    guarantee (Memory.protocols m n k d) = d.val * ((min k L : ℕ) / (L : ℝ)) :=
  (master _ _ _).trans (Memory.capacity m n k d)

theorem fallible_debate {U V Q : Type} [Finite U] [Finite V] [Finite Q] [Nonempty U] [Nonempty V]
    (D : Debate.Dispute U V Q) [Decidable (Debate.Separated D)]
    (p : Coin ℝ) (hp : 1/2 ≤ p.val) (n : ℕ) :
    guarantee (Debate.protocols p D n) = if Debate.Separated D then Debate.best p n 1 1 / 2 else 1/2 := by
  apply (master _ _ _).trans
  split
  next h => exact Debate.clear p D hp h n
  next h => exact Debate.blind p D h n

theorem off_switch (hard : Bool) (lo hi : Coin ℝ) (h : lo.val ≤ hi.val) :
    guarantee (Shutdown.protocols (Shutdown.adversarial hard lo hi)) =
      if lo.val + hi.val ≤ 1 then 1/2 else hi.val / (1 + hi.val - lo.val) :=
  (master _ _ _).trans (Shutdown.robust hard lo hi h)

theorem deception_audit {Q : Type} [Fintype Q] [DecidableEq Q] (n d : ℕ)
    (hn : n ≤ Fintype.card Q) (hd : d ≤ Fintype.card Q) :
    let _ := Deception.pool_ne hd
    guarantee ((Deception.sensor (Deception.planted (Q := Q) (d := d))).protocols n) =
      1 / (1 + Deception.miss (Fintype.card Q) n d) := by
  let _ := Deception.pool_ne hd
  exact (master _ _ _).trans (Deception.planted_capacity hn hd)

end Control
