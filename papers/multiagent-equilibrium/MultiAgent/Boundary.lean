import MultiAgent.Economics

/-! Minimal trace hypotheses, and the price of losing detection. -/
namespace MultiAgent.Inspection
open Machine Compiler
variable {N : ℕ} {G : EmbeddedGame N} (C : Fin N → ℕ) (φ : Field G)

/-- Profiles need not be syntax trees. A trace relation can even include
several possible runs; P must hold on each of them. -/
structure Device (G : EmbeddedGame N) where
  Profile : Type
  base : Profile → G.Play
  trace : Profile → Group N → G.Book → Prop

variable (M : Device G)

def Has (P : Test G) (x : G.Play) : Prop :=
  ∃ p, M.base p = x ∧ ∀ S, S ≠ ∅ → ∀ z, M.trace p S z → P x S z

def Opaque : Prop := ∀ p S, S ≠ ∅ → ∃ d : Rule G, ∀ z,
  M.trace p S (reply C φ S d z)

def Accurate : Prop := ∀ x (d : Group N → Rule G), ∃ p, M.base p = x ∧
  ∀ S, S ≠ ∅ → ∀ y, M.trace p S y → ∃ z, reply C φ S (d S) z = y

/-- Minimal for *all* projected-book tests: vanishing of either simulation
has a separating test, the trace set of the missing simulation's input. -/
theorem device_iff : (∀ P x, Has M P x ↔ Feasible C φ P x) ↔
    Opaque C φ M ∧ Accurate C φ M := by
  constructor
  · intro h
    constructor
    · intro p
      exact (h (fun _ => M.trace p) (M.base p)).mp ⟨p,rfl,fun _ _ _ => id⟩
    · intro x d
      exact (h (fun _ S y => ∃ z, reply C φ S (d S) z = y) x).mpr
        fun S _ => ⟨d S,fun z => ⟨z,rfl⟩⟩
  · rintro ⟨op,ac⟩ P x
    constructor
    · rintro ⟨p,_,hp⟩ S hn
      obtain ⟨d,hd⟩ := op p S hn
      exact ⟨d,fun z => hp S hn _ (hd z)⟩
    · intro ok
      have ex (S) : ∃ d : Rule G, S ≠ ∅ → ∀ z : G.Book, P x S (reply C φ S d z) := by
        by_cases hn : S = ∅
        · exact ⟨fun _ _ => 0,fun h => (h hn).elim⟩
        obtain ⟨d,hd⟩ := ok S hn; exact ⟨d,fun _ => hd⟩
      choose d hd using ex
      obtain ⟨p,hx,hp⟩ := ac x d
      refine ⟨p,hx,fun S hn y hy => ?_⟩
      obtain ⟨z,rfl⟩ := hp S hn y hy
      exact hd S hn z

noncomputable def actual (O : ReflectiveOracle) : Device G where
  Profile := Codes G
  base p := result C φ p O
  trace p S y := ∃ q, changed p q = S ∧ traceBook S (run C φ q O) = y

theorem interpreter (O : ReflectiveOracle) :
    Opaque C φ (actual C φ O) ∧ Accurate C φ (actual C φ O) := by
  apply (device_iff ..).mp
  intro P x
  rw [← implementation_iff C φ P x O]
  constructor
  · rintro ⟨p,hx,h⟩
    exact ⟨p,hx,fun q hn => h _ hn _ ⟨q,rfl,rfl⟩⟩
  · rintro ⟨p,hx,h⟩
    refine ⟨p,hx,?_⟩; rintro S hn y ⟨q,rfl,rfl⟩; exact h q hn

/-- Extensional source blindness at enactment. The response can still use
all preceding wires, with arbitrary computation. -/
def BlindTo (p : Codes G) (O : ReflectiveOracle) (j : Fin N) : Prop :=
  ∀ c v i, i ≠ j → enact (Function.update p j c) O v i = enact p O v i

/-- No observer can retaliate against an undetectable same-field rewrite,
including when the changer requested an early rank. -/
theorem hidden_deviation {p : Codes G} {O : ReflectiveOracle} {j : Fin N}
    (blind : BlindTo p O j) (st : Strong C φ p O) (z : G.Plan)
    (same : (∃ i, time C p j < time C p i) → φ j z = φ j (run C φ p O j)) :
    G.u (Function.update (result C φ p O) j (z none)) j ≤ G.u (result C φ p O) j := by
  let c := sensor (G := G) (p j).rank fun _ _ => z
  let q := Function.update p j c
  have t : time C q = time C p := by
    funext i; by_cases h : i = j <;> simp [time,q,h,c,sensor]
  have e (v) : enact q O v j = z := by
    rw [sensor_enact O q v j (r := (p j).rank) (f := fun _ _ => z) (by simp [q,c])]
  have w (k : ℕ) (before : ∃ l, k ≤ time C p l) : wires q O (time C p) φ k = wires p O (time C p) φ k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      funext i
      obtain ⟨l,hl⟩ := before
      simp only [wires,ih ⟨l,by omega⟩]
      split
      next he =>
        by_cases hi : i = j
        · subst i; rw [e, same ⟨l,by omega⟩]; simp only [run,settle,he]
        · rw [show enact q O _ i = _ from blind c _ i hi]
      next => rfl
  have r : result C φ q O = Function.update (result C φ p O) j (z none) := by
    funext i
    simp only [result,normal,run,settle,t,w _ ⟨i, le_rfl⟩]
    by_cases hi : i = j
    · subst i; rw [Function.update_self,e]
    · rw [Function.update_of_ne hi]; exact congrFun (blind c _ i hi) _
  rw [← r]
  exact le_of_not_gt fun lt => st {j} (Finset.singleton_ne_empty _) q
    (fun i hi => Function.update_of_ne (by simpa using hi) ..) fun i hi =>
    (Finset.mem_singleton.mp hi).symm ▸ lt

end MultiAgent.Inspection
