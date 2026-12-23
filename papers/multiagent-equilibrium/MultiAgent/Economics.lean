import MultiAgent.Inspection
import MultiAgent.Equilibrium

/-! Comparison by compatible edge selections. Vertices are pure outcomes.
The graph need not be total or transitive. Only marked heads cost levels. -/
namespace MultiAgent.Inspection
open Machine Compiler
variable {N : ℕ} {G : EmbeddedGame N} (C : Fin N → ℕ) (φ : Field G)

abbrev joint (G : EmbeddedGame N) := localTest G (fun _ => True) (fun _ => True)
noncomputable abbrev result (p : Codes G) (O : ReflectiveOracle) := normal (run C φ p O)

def DeadlineEfficient (p : Codes G) (O : ReflectiveOracle) : Prop :=
  ∀ q, ¬Dominates G (result C φ p O) (result C φ q O)

def Strong (p : Codes G) (O : ReflectiveOracle) : Prop :=
  ∀ S : Group N, S ≠ ∅ → ∀ q, (∀ i, i ∉ S → q i = p i) →
    Blocked G (result C φ p O) S (result C φ q O)

def Protected (p : Codes G) (O : ReflectiveOracle) : Prop :=
  ∀ q, changed p q ≠ ∅ → ∀ i, i ∉ changed p q → ∀ r,
    ¬Exposed G (result C φ p O) (changed p q) (result C φ q O) i r
      (fun j => run C φ q O j (some (i,r)))

theorem deadline_iff (x : G.Play) (p : Codes G) (O : ReflectiveOracle) :
    (Efficient G x ∧ Implements C φ (joint G) x p O) ↔
    result C φ p O = x ∧ DeadlineEfficient C φ p O ∧ Strong C φ p O ∧ Protected C φ p O := by
  simp only [Implements, joint, trace_local]
  constructor
  · rintro ⟨eff,rfl,h⟩
    refine ⟨rfl,fun q => eff _,?_,fun q hn => (h q hn).2 trivial⟩
    intro S hn q hq gain
    by_cases e : changed p q = ∅
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      rw [(no_change ..).mp e] at gain
      exact lt_irrefl _ (gain i hi)
    exact (h q e).1 trivial fun i hi => gain i (by
      by_contra he; exact (mem_changed ..).mp hi (hq i he))
  · rintro ⟨rfl,eff,st,pr⟩
    refine ⟨fun y => ?_,rfl,fun q hn => ⟨fun _ => st _ hn q (fun i hi =>
      not_not.mp (mt (mem_changed ..).mpr hi)),fun _ => pr q hn⟩⟩
    let q : Codes G := fun _ => sensor 0 fun i _ _ => y i
    have hy : result C φ q O = y := by
      funext i; unfold result normal run settle; rw [sensor_enact O q _ i (by rfl)]
    rw [← hy]; exact eff q

abbrev Utility (G : EmbeddedGame N) := G.Play → Fin N → ℤ
abbrev game (G : EmbeddedGame N) (u : Utility G) : EmbeddedGame N := ⟨G.width,u⟩
abbrev Graph (G : EmbeddedGame N) := Fin N → G.Play → G.Play → Prop

def beats (u : Utility G) : Graph G := fun i a b => u a i < u b i

def Loss (R : Graph G) (x : G.Play) (S : Group N) (z : G.Book) : Prop :=
  let y := normal z
  (∀ j ∈ S, R j x y) ∨ ∃ i, i ∉ S ∧ ∃ r : G.Move,
    let v := Function.update y i r
    let w := fill G S (fun j => z j (some (i,r))) v
    R i y x ∧ R i y v ∧ R i w y ∧ ∀ j ∈ S, R j v y ∧ R j w v

theorem loss_iff (u : Utility G) (x : G.Play) (S : Group N) (z : G.Book) :
    Loss (G := G) (beats u) x S z ↔ ¬joint (game G u) x S z := by
  classical
  unfold joint localTest Blocked
  simp only [true_implies]
  rw [not_and_or, not_not]
  apply or_congr Iff.rfl
  push Not
  rfl

theorem Loss.mono {L R : Graph G} {x : G.Play} {S : Group N} {z : G.Book}
    (h : Loss L x S z) (f : ∀ i a b, L i a b → R i a b) : Loss R x S z := by
  rcases h with h|⟨i,hi,r,h1,h2,h3,h4⟩
  · exact .inl fun j hj => f _ _ _ (h j hj)
  exact .inr ⟨i,hi,r,f _ _ _ h1,f _ _ _ h2,f _ _ _ h3,fun j hj =>
    ⟨f _ _ _ (h4 j hj).1,f _ _ _ (h4 j hj).2⟩⟩

def reply (S : Group N) (d : Rule G) (z : G.Book) :=
  splice S z fun i => d i (view C φ S i z)

/-- One losing group suffices. No changing group can choose the rule it faces. -/
def Trap (R : Graph G) (x : G.Play) : Prop :=
  ∃ S : Group N, S ≠ ∅ ∧ ∀ d : Rule G, ∃ z : G.Book, Loss R x S (reply C φ S d z)

theorem trap_iff (u : Utility G) (x : G.Play) (O : ReflectiveOracle) :
    Trap C φ (beats u) x ↔ ¬∃ p, Implements C (G := game G u) φ (joint _) x p O := by
  rw [implementation_iff]
  unfold Feasible Trap
  push Not
  simp only [loss_iff, Finset.nonempty_iff_ne_empty, reply]
  rfl

/-- W is the graph of chosen weak inequalities. For B, block each possible
loss by putting at least one edge backwards in W. For A, demand forward
edges with no return path and mark their heads in K. -/
def openEdge (W : Graph G) : Graph G := fun i a b => ¬W i b a
abbrev path (W : Graph G) (i : Fin N) := Relation.ReflTransGen (W i)
def strict (W : Graph G) (K : Finset G.Play) : Graph G :=
  fun i a b => b ∈ K ∧ W i a b ∧ ¬path W i b a

def Frontier (W : Graph G) (K : Finset G.Play) (x : G.Play) : Prop :=
  ∀ y, (∀ i, W i y x) ∨ ∃ i, strict W K i y x

variable (D : Fin N → ℕ) (ψ : Field G)

def Certificate (x : G.Play) (W : Graph G) (K : Finset G.Play) : Prop :=
  Frontier W K x ∧ Trap C φ (strict W K) x ∧ ¬Trap D ψ (openEdge W) x

noncomputable def preds (W : Graph G) (K : Finset G.Play) (i : Fin N) (a : G.Play) : Finset G.Play := by
  classical
  exact K.filter fun b => path W i b a

noncomputable def levels (W : Graph G) (K : Finset G.Play) : Utility G :=
  fun a i => (preds W K i a).card

variable {C φ D ψ}

theorem cost (W : Graph G) (K : Finset G.Play) (a : G.Play) (i : Fin N) :
    0 ≤ levels W K a i ∧ levels W K a i ≤ K.card := by
  classical
  unfold levels preds
  exact ⟨by omega, Int.ofNat_le.mpr (Finset.card_filter_le ..)⟩

private theorem incl {W : Graph G} (K : Finset G.Play) {i a b} (h : W i a b) :
    preds W K i a ⊆ preds W K i b := by
  classical
  intro c hc
  simp only [preds, Finset.mem_filter] at *
  exact ⟨hc.1,hc.2.tail h⟩

private theorem forces {W : Graph G} {K : Finset G.Play} {i a b} (h : strict W K i a b) :
    beats (levels W K) i a b := by
  classical
  apply Int.ofNat_lt.mpr
  apply Finset.card_lt_card
  refine ⟨incl K h.2.1,fun hs => ?_⟩
  have hb : b ∈ preds W K i b := Finset.mem_filter.mpr ⟨h.1,.refl⟩
  exact h.2.2 (Finset.mem_filter.mp (hs hb)).2

theorem Certificate.witness {x : G.Play} {W : Graph G} {K : Finset G.Play}
    (h : Certificate C φ D ψ x W K) (O U : ReflectiveOracle) :
    let H := game G (levels W K)
    Efficient H x ∧ (∃ p, Implements D (G := H) ψ (joint H) x p O) ∧
      ¬∃ p, Implements C (G := H) φ (joint H) x p U := by
  dsimp only
  refine ⟨?_,?_,(trap_iff C φ (levels W K) x U).mp ?_⟩
  · rintro y ⟨hall,i,hi⟩
    rcases h.1 y with ht|⟨j,hj⟩
    · exact hi.not_ge (Int.ofNat_le.mpr (Finset.card_le_card (incl K (ht i))))
    · exact (hall j).not_gt (forces hj)
  · by_contra he
    obtain ⟨S,hn,hd⟩ := (trap_iff D ψ (levels W K) x O).mpr he
    apply h.2.2
    refine ⟨S,hn,fun d => ?_⟩
    obtain ⟨z,hz⟩ := hd d
    exact ⟨z,hz.mono fun _ _ _ lt rev => (Int.ofNat_le.mpr
      (Finset.card_le_card (incl K rev))).not_gt lt⟩
  · obtain ⟨S,hn,hd⟩ := h.2.1
    refine ⟨S,hn,fun d => ?_⟩
    obtain ⟨z,hz⟩ := hd d
    exact ⟨z,hz.mono fun _ _ _ e => forces e⟩

/-- Across all integer games on these roles and moves, at this target.
Negating the right side produces the bounded witness above. -/
theorem economic_comparison (C : Fin N → ℕ) (φ : Field G) (D : Fin N → ℕ) (ψ : Field G)
    (x : G.Play) (O U : ReflectiveOracle) :
    (∀ u : Utility G, let H := game G u
      Efficient H x → (∃ p, Implements D (G := H) ψ (joint H) x p O) →
        ∃ p, Implements C (G := H) φ (joint H) x p U) ↔
    ¬∃ W K, Certificate C φ D ψ x W K := by
  constructor
  · rintro transfer ⟨W,K,h⟩
    obtain ⟨eff,yes,no⟩ := h.witness O U
    exact no (transfer _ eff yes)
  · intro no u H eff ok
    by_contra bad
    let W : Graph G := fun i a b => u a i ≤ u b i
    let K : Finset G.Play := Finset.univ
    have e : strict W K = beats u := by
      funext i a b; apply propext
      constructor
      · exact fun h => lt_of_le_of_ne h.2.1 fun eq => h.2.2 (.single (le_of_eq eq.symm))
      · intro lt
        refine ⟨Finset.mem_univ _,le_of_lt lt,fun back => (not_le.mpr lt) ?_⟩
        clear lt
        induction back with
        | refl => exact le_rfl
        | tail _ he ih => exact le_trans ih he
    have o : openEdge W = beats u := by funext i a b; exact propext not_le
    apply no
    refine ⟨W,K,?_,?_⟩
    · intro y
      rw [e]
      by_cases h : ∀ i, W i y x
      · exact .inl h
      right
      by_contra! hf
      obtain ⟨i,hi⟩ := not_forall.mp h
      exact eff y ⟨fun j => le_of_not_gt (hf j),i,lt_of_not_ge hi⟩
    · rw [e,o]
      exact ⟨(trap_iff C φ u x U).mpr bad,fun t => (trap_iff D ψ u x O).mp t ok⟩

end MultiAgent.Inspection
