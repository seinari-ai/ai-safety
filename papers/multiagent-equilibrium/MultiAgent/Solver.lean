import MultiAgent.Equilibrium

/-! An executable constructor. No evaluation of a reflective oracle, search
through source trees, or enumeration of contingent plans is needed. -/

namespace MultiAgent
variable {N : ℕ} (G : EmbeddedGame N)

instance (x y : G.Play) : Decidable (Dominates G x y) := by unfold Dominates; infer_instance
instance (x : G.Play) : Decidable (Efficient G x) := by unfold Efficient; infer_instance
instance (x : G.Play) (S : Group N) (y : G.Play) : Decidable (Blocked G x S y) := by
  unfold Blocked; infer_instance
instance (x : G.Play) (S : Group N) (y : G.Play) (i : Fin N) (a : G.Move) (c : G.Play) :
    Decidable (Exposed G x S y i a c) := by unfold Exposed; dsimp only; infer_instance
instance (x : G.Play) (S : Group N) (y : G.Play) : Decidable (Safe G x S y) := by
  unfold Safe; infer_instance
instance (F H : Family N) [DecidablePred F] [DecidablePred H]
    (x : G.Play) (S : Group N) (b : G.Play) : Decidable (Cover G F H x S b) := by
  unfold Cover; infer_instance
instance (F H : Family N) [DecidablePred F] [DecidablePred H]
    (x : G.Play) : Decidable (Secure G F H x) := by unfold Secure; infer_instance
instance : Decidable (CooperativeStabilityCond G) := by unfold CooperativeStabilityCond; infer_instance

namespace Solver
open Compiler

private def words (m : ℕ) : (k : ℕ) → List (Fin k → Fin m)
  | 0 => [Fin.elim0]
  | k+1 => (List.finRange m).flatMap fun a =>
      (words m k).map fun y => Fin.cons (α := fun _ => Fin m) a y

private theorem words_complete {m k : ℕ} (x : Fin k → Fin m) : x ∈ words m k := by
  induction k with
  | zero => simp [words, Subsingleton.elim x (Fin.elim0 : Fin 0 → Fin m)]
  | succ k ih =>
    rw [words, List.mem_flatMap]
    exact ⟨x 0, List.mem_finRange _, List.mem_map.mpr ⟨Fin.tail x, ih _, Fin.cons_self_tail x⟩⟩

abbrev allGroups : Family N := fun _ => True

def target : Option G.Play := (words (G.width+1) N).find? fun x =>
  decide (Efficient G x ∧ Secure G allGroups allGroups x)

def response (x : G.Play) (S : Group N) : G.Play :=
  ((words (G.width+1) N).find? (fun b => decide (Cover G allGroups allGroups x S b))).getD x

def synthesize : Option (Codes G) := (target G).map fun x => install x (response G x)

theorem complete : (synthesize G).isSome = true ↔ CooperativeStabilityCond G := by
  simp only [synthesize, target, Option.isSome_map, List.find?_isSome, decide_eq_true_eq,
    words_complete, true_and]
  rfl

theorem response_spec {x : G.Play} (h : Secure G allGroups allGroups x)
    (S : Group N) (hn : S ≠ ∅) : Cover G allGroups allGroups x S (response G x S) := by
  unfold response
  cases he : (words (G.width + 1) N).find? (fun b => decide (Cover G allGroups allGroups x S b)) with
  | none =>
    obtain ⟨b,hb⟩ := h S hn
    exact (List.find?_eq_none.mp he b (words_complete b) (decide_eq_true hb)).elim
  | some b =>
    have hb := List.find?_some he
    exact of_decide_eq_true hb

/-- Every returned profile works under every calibrated realization. -/
theorem sound {p : Codes G} (hp : synthesize G = some p) (O : ReflectiveOracle) :
    let σ : ProgramProfile G O := ⟨p⟩
    ParetoEfficient G σ ∧ ReflectivelyStable G O σ ∧ JointResistance G σ ∧ ExposureFree G σ := by
  unfold synthesize at hp
  obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hp
  unfold target at hx
  have ht : Efficient G x ∧ Secure G allGroups allGroups x := by simpa using List.find?_some hx
  let σ : ProgramProfile G O := ⟨install x (response G x)⟩
  have hi : Enforces O σ.code (localTest G allGroups allGroups) := by
    refine (implement O (localTest G allGroups allGroups) x (response G x) ?_).2
    intro S hn z
    have hr := response_spec G ht.2 S hn (normal z)
    exact ⟨hr.1, fun hs i hi a => hr.2 hs i hi a (fun j => splice S z (response G x S) j (some (i,a)))⟩
  have he : outcome σ = x := installed_play ..
  obtain ⟨hr,hv⟩ := (enforcement_local σ _ _).mp hi
  obtain ⟨h1,h2⟩ := (resists_iff σ).mp hr
  exact ⟨(efficient_iff G σ).mpr (he.symm ▸ ht.1), h1, h2, hv⟩

theorem decision (O : ReflectiveOracle) : (synthesize G).isSome = true ↔
    ∃ σ : ProgramProfile G O, ParetoEfficient G σ ∧ ReflectivelyStable G O σ ∧
      JointResistance G σ ∧ ExposureFree G σ := (complete G).trans (master_iff G O).symm

end Solver
end MultiAgent
