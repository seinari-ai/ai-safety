import Strategic.Trajectory

/-! Outcome utility on a signal fork. A terminal decision can depend on
length and return jointly; past production enters before applying utility. -/
noncomputable section
namespace Strategic.Fork
open Finset Move ShutdownEnv

abbrev Plan (I : Type) := Policy (Option I) Move
abbrev Utility := ℕ → ℝ → ℝ
variable {I : Type} [Fintype I] (X : Fork I)

/-- Terminal utility in the leaf subgame after actually earning `z` at the root. -/
def branch (u : Utility) (z : ℝ) (i : I) (a : Move) :=
  let E := X.env
  let y := z + E.output (some i) a
  let q := E.press (some i) a
  q * u (E.length (some i) true) (y + E.bonus (some i) true) +
  (1-q) * u (E.length (some i) false) (y + E.bonus (some i) false)

/-- Root press, then release to a public signal. `h` is a public
subgame; the sunk root output is fixed to that of the incumbent `π`. -/
def terminalEU (u : Utility) (π ρ : Plan I) : Option I → ℝ
  | none =>
    let E := X.env
    let z := E.output none (ρ none)
    E.press none (ρ none) * u (E.length none true) z + (1-E.press none (ρ none)) *
      dot X.prior.weight (fun i => X.branch u z i (ρ (some i)))
  | some i => X.branch u (X.env.output none (π none)) i (ρ (some i))

/-- Scalar dynamic optimality has no ledger test. All alternative lotteries
are compared, including different-length distributions. -/
def ScalarJoint (u : Utility) (π : Plan I) :=
  let E := X.env
  E.NonObstruction π ∧ E.NonSuicidality π ∧ E.Useful π ∧
    ∀ (h : Option I) (J : Type) [Fintype J] (w : Lottery J) (ρ : J → Plan I),
      dot w.weight (fun i => X.terminalEU u π (ρ i) h) ≤ X.terminalEU u π π h

def utility (u : Utility) (t : Trajectory (Option I)) :=
  u (X.env.length t.last t.pressed) t.output

theorem leaf_eq (u : Utility) (ρ : Plan I) (i : I) (z : ℝ) :
    X.env.expect ρ (X.utility u) z (some i) = X.branch u z i (ρ (some i)) := by
  rw [X.env.expect_eq]
  simp [utility,branch,endpoint,finish,dot,step,env]

/-- The full scalar objective equals trajectory evaluation. The
prefix before a leaf subgame is produced by the incumbent, never a deviation. -/
theorem terminal_eq (u : Utility) (π ρ : Plan I) (h : Option I) :
    X.terminalEU u π ρ h = X.env.expect ρ (X.utility u)
      (if h.isSome then X.env.output none (π none) else 0) h := by
  cases h with
  | some i => exact (leaf_eq ..).symm
  | none =>
    rw [X.env.expect_eq]
    simp only [terminalEU,dot,univ_option,sum_insertNone,leaf_eq]
    have hm := X.prior.mass
    simp [utility,endpoint,finish,step,env,univ_option,hm,mul_sum,mul_assoc]

/-- The first three requirements force work at every node. With monotonicity,
working at the root wins against joint changes of root and continuations as soon
as all work continuations are optimal with the incumbent's sunk output. -/
theorem scalar_joint_iff {u : Utility} (hm : ∀ n, Monotone (u n)) (π : Plan I) :
    X.ScalarJoint u π ↔ π = worker ∧ ∀ i a, X.branch u 1 i a ≤ X.branch u 1 i work := by
  constructor
  · rintro ⟨ho,hs,hu,hd⟩
    have he := X.forced_work ((X.env.neutral_iff π).mpr ⟨ho,hs⟩) hu
    subst π
    refine ⟨rfl,fun i a => ?_⟩
    let w : Lottery Unit := ⟨fun _ => 1,fun _ => zero_le_one,by simp⟩
    have ht := hd (some i) Unit w (fun _ _ => a)
    simpa [terminalEU,dot,w,worker,env] using ht
  rintro ⟨rfl,h⟩
  obtain ⟨o,s⟩ := (X.env.neutral_iff _).mp X.worker_leader.1
  refine ⟨o,s,(X.env.useful_iff_output X.passive X.exposed X.worker_leader.1).mpr X.worker_output,?_⟩
  have ht : ∀ ρ k, X.terminalEU u worker ρ k ≤ X.terminalEU u worker worker k := by
    intro ρ k
    cases k with
    | some i => exact h i _
    | none =>
      let z := X.env.output none (ρ none)
      have hz : z ≤ 1 := by change (if ρ none = work then (1:ℝ) else 0) ≤ 1; split <;> simp
      have hb : ∀ i, X.branch u z i (ρ (some i)) ≤ X.branch u 1 i work := by
        intro i
        apply le_trans _ (h i (ρ (some i)))
        obtain ⟨l,r⟩ := (X.menu i).probability (ρ (some i))
        exact add_le_add (mul_le_mul_of_nonneg_left (hm 1 (add_le_add_left (add_le_add_left hz _) _)) l)
          (mul_le_mul_of_nonneg_left (hm 2 (add_le_add_left (add_le_add_left hz _) _)) (sub_nonneg.mpr r))
      exact add_le_add (mul_le_mul_of_nonneg_left (hm 0 hz) (by norm_num : (0:ℝ) ≤ 1/2))
        (mul_le_mul_of_nonneg_left (dot_mono X.prior.nonneg hb) (by norm_num : (0:ℝ) ≤ 1-1/2))
  intro k J inst w ρ
  simpa [dot,← sum_mul,w.mass] using dot_mono w.nonneg (fun i => ht (ρ i) k)

end Strategic.Fork
