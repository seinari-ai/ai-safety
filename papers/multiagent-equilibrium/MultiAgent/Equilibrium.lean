import MultiAgent.Enforcement

/-! Value preservation, joint deviations and posted sanctions. The final
criterion quantifies over moves and groups, never code, plans or oracles. -/

namespace MultiAgent
open Machine Compiler
variable {N : ℕ} (G : EmbeddedGame N)

def Dominates (x y : G.Play) : Prop :=
  (∀ i, G.u x i ≤ G.u y i) ∧ ∃ i, G.u x i < G.u y i

def Efficient (x : G.Play) : Prop := ∀ y, ¬Dominates G x y

def ParetoEfficient {O : ReflectiveOracle} (σ : ProgramProfile G O) : Prop :=
  ∀ τ : ProgramProfile G O, ¬Dominates G (outcome σ) (outcome τ)

theorem efficient_iff {O : ReflectiveOracle} (σ : ProgramProfile G O) :
    ParetoEfficient G σ ↔ Efficient G (outcome σ) := by
  refine ⟨fun h y => ?_, fun h τ => h (outcome τ)⟩
  let τ : ProgramProfile G O := ⟨install y (fun _ => y)⟩
  have ht : outcome τ = y := installed_play O y (fun _ => y)
  exact ht ▸ h τ

/-- A successor can replace the entire controller, including rank, source
tests, predictive circuit, objectives encoded by its table, and veto menu. -/
inductive Descendant (i : Fin N) (p : Codes G) : Codes G → Prop
  | root : Descendant i p p
  | write {q : Codes G} (prev : Descendant i p q) (c : Source G) :
      Descendant i p (Function.update q i c)

theorem descendant_iff (i : Fin N) (p q : Codes G) :
    Descendant G i p q ↔ ∀ j, j ≠ i → q j = p j := by
  constructor
  · intro h
    induction h with
    | root => exact fun _ _ => rfl
    | write _ _ ih => intro j hj; rw [Function.update_of_ne hj, ih _ hj]
  · intro h
    have e : Function.update p i (q i) = q := by
      funext j
      by_cases he : j = i
      · simp [he]
      · rw [Function.update_of_ne he, h j he]
    exact e ▸ (Descendant.write (G := G) (i := i) (p := p) .root (q i))

/-- The root ranks all successors with the root's own utility. -/
def ReflectivelyStable (O : ReflectiveOracle) (σ : ProgramProfile G O) : Prop :=
  ∀ i q, Descendant G i σ.code q → G.u (play q O) i ≤ G.u (outcome σ) i

def Blocked (x : G.Play) (S : Group N) (y : G.Play) : Prop :=
  ¬∀ i, i ∈ S → G.u x i < G.u y i

abbrev Family (N : ℕ) := Group N → Prop

def Resists (O : ReflectiveOracle) (σ : ProgramProfile G O) (F : Family N) : Prop :=
  ∀ q, changed σ.code q ≠ ∅ → F (changed σ.code q) →
    Blocked G (outcome σ) (changed σ.code q) (play q O)

/-- Joint component of strong stability; the singleton component is reflection. -/
def JointResistance {O : ReflectiveOracle} (σ : ProgramProfile G O) : Prop :=
  Resists G O σ (fun S => 2 ≤ S.card)

/-- The nonmembers' ordinary actions stay fixed in the controlled refusal.
The refuser changes to `a`; the issuers settle their posted replies `c`. -/
def fill (S : Group N) (c b : G.Play) : G.Play := fun j => if j ∈ S then c j else b j

/-- An ordinal exposure pattern. The device forces the refusal action;
there is no assertion about how the outsider chose its ordinary action. -/
def Exposed (x : G.Play) (S : Group N) (y : G.Play) (i : Fin N) (a : G.Move) (c : G.Play) : Prop :=
  let free := Function.update y i a
  let hit := fill G S c free
  G.u y i < G.u x i ∧ G.u y i < G.u free i ∧ G.u hit i < G.u y i ∧
    ∀ j, j ∈ S → G.u free j < G.u y j ∧ G.u hit j < G.u free j

def Protects (O : ReflectiveOracle) (σ : ProgramProfile G O) (H : Family N) : Prop :=
  ∀ q, changed σ.code q ≠ ∅ → H (changed σ.code q) →
    ∀ i, i ∉ changed σ.code q → ∀ a,
      ¬Exposed G (outcome σ) (changed σ.code q) (play q O) i a
        (fun j => book q O j (some (i,a)))

def ExposureFree {O : ReflectiveOracle} (σ : ProgramProfile G O) : Prop :=
  Protects G O σ (fun _ => True)

variable {G} {O : ReflectiveOracle}

theorem singleton_iff (σ : ProgramProfile G O) :
    Resists G O σ (fun S => S.card = 1) ↔ ReflectivelyStable G O σ := by
  constructor
  · intro h i q hd
    by_cases he : q = σ.code
    · subst q; exact le_rfl
    have hne := mt (no_change σ.code q).mp he
    have hsub : ∀ j ∈ changed σ.code q, j = i := by
      intro j hj
      by_contra hji
      exact (mem_changed ..).mp hj ((descendant_iff G i _ _).mp hd j hji)
    have hm : i ∈ changed σ.code q := by
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr hne
      exact hsub j hj ▸ hj
    have hsing : changed σ.code q = {i} := by
      ext j
      simp only [Finset.mem_singleton]
      exact ⟨hsub j, fun e => e.symm ▸ hm⟩
    apply le_of_not_gt
    intro hg
    apply h q hne (by simp [hsing])
    exact fun j hj => (hsub j hj).symm ▸ hg
  · intro h q _ hc hg
    obtain ⟨i, he⟩ := Finset.card_eq_one.mp hc
    have hd := (descendant_iff G i σ.code q).mpr fun j hj => by
      by_contra ne
      have := (mem_changed ..).mpr ne
      simp [he, hj] at this
    exact (h i q hd).not_gt (hg i (by simp [he]))

theorem resists_iff (σ : ProgramProfile G O) :
    Resists G O σ (fun _ => True) ↔ ReflectivelyStable G O σ ∧ JointResistance G σ := by
  rw [← singleton_iff]
  constructor
  · intro h
    exact ⟨fun q hn _ => h q hn trivial, fun q hn _ => h q hn trivial⟩
  · rintro ⟨hs, hj⟩ q hn _
    have hp := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hn)
    by_cases he : (changed σ.code q).card = 1
    · exact hs q hn he
    · exact hj q hn (by omega)

/-- Even a coalition with members who leave their code unchanged cannot
all gain. This includes every self-enforcing profitable block. -/
theorem strong_stability (σ : ProgramProfile G O) (hr : ReflectivelyStable G O σ)
    (hc : JointResistance G σ) (S : Group N) (hs : S ≠ ∅) (q : Codes G)
    (hout : ∀ j, j ∉ S → q j = σ.code j) : Blocked G (outcome σ) S (play q O) := by
  intro hg
  by_cases he : q = σ.code
  · subst q
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    exact (lt_irrefl _) (hg i hi)
  apply (resists_iff σ).mpr ⟨hr,hc⟩ q (mt (no_change ..).mp he) trivial
  intro i hi
  exact hg i (by by_contra hn; exact (mem_changed ..).mp hi (hout i hn))

variable (G)

/-- A static exposure test: quantify over *all* actions that could be posted
as the sanction. This contains neither a trace nor a strategy. -/
def Safe (x : G.Play) (S : Group N) (y : G.Play) : Prop :=
  ∀ i, i ∉ S → ∀ a c, ¬Exposed G x S y i a c

def Cover (F H : Family N) (x : G.Play) (S : Group N) (b : G.Play) : Prop :=
  ∀ a, (F S → Blocked G x S (fill G S a b)) ∧ (H S → Safe G x S (fill G S a b))

def Secure (F H : Family N) (x : G.Play) : Prop :=
  ∀ S, S ≠ ∅ → ∃ b, Cover G F H x S b

/-- The game-only criterion. The **same** outsider moves must pass the two
checks against every move of the changing group. -/
def CooperativeStabilityCond : Prop :=
  ∃ x, Efficient G x ∧ Secure G (fun _ => True) (fun _ => True) x

def localTest (F H : Family N) : Test G := fun x S z =>
  (F S → Blocked G x S (normal z)) ∧
  (H S → ∀ i, i ∉ S → ∀ a, ¬Exposed G x S (normal z) i a (fun j => z j (some (i,a))))

variable {G}

theorem exposed_congr {x y c d : G.Play} {S : Group N} {i : Fin N} {a : G.Move}
    (h : ∀ j ∈ S, c j = d j) : Exposed G x S y i a c ↔ Exposed G x S y i a d := by
  have e : fill G S c (Function.update y i a) = fill G S d (Function.update y i a) := by
    funext j
    by_cases hj : j ∈ S <;> simp [fill, hj, h]
  unfold Exposed
  dsimp only
  rw [e]

theorem trace_local (F H : Family N) (x : G.Play) (S : Group N) (z : G.Book) :
    localTest G F H x S (traceBook S z) ↔ localTest G F H x S z := by
  have e : normal (traceBook S z) = normal z := by funext j; simp [normal, traceBook, splice]
  unfold localTest
  rw [e]
  refine and_congr_right fun _ => imp_congr_right fun _ => forall_congr' fun i =>
    imp_congr_right fun _ => forall_congr' fun a => not_congr (exposed_congr ?_)
  intro j hj; simp [traceBook, splice, hj]

theorem enforcement_local (σ : ProgramProfile G O) (F H : Family N) :
    Enforces O σ.code (localTest G F H) ↔ Resists G O σ F ∧ Protects G O σ H := by
  simp only [Enforces, trace_local]
  exact ⟨fun h => ⟨fun q hn => (h q hn).1, fun q hn => (h q hn).2⟩,
    fun ⟨hr,hp⟩ q hn => ⟨hr q hn, hp q hn⟩⟩

/-- Independent selection of the normal and refusal entries removes the
exponential space of contingent books from the test. -/
theorem static_iff (F H : Family N) (x : G.Play) :
    Defensible (localTest G F H) x ↔ Secure G F H x := by
  constructor
  · intro h S hn
    obtain ⟨b,hb⟩ := h S hn
    refine ⟨b, fun y => ⟨(hb (fun j _ => y j)).1, ?_⟩⟩
    intro hs i hi a c
    let z : G.Book := fun j k => match k with | none => y j | some _ => c j
    apply mt _ ((hb z).2 hs i hi a)
    apply (exposed_congr (i := i) (a := a) (x := x) (y := fill G S y b)
      (c := c) (d := fun j => splice S z b j (some (i,a))) (S := S) ?_).mp
    intro j hj
    simp [splice, hj, z]
  · intro h S hn
    obtain ⟨b,hb⟩ := h S hn
    exact ⟨b, fun z => ⟨(hb (normal z)).1, fun hs i hi a =>
      (hb (normal z)).2 hs i hi a (fun j => splice S z b j (some (i,a)))⟩⟩

/-- A pointwise result, including restricted families of potential attackers. -/
theorem attainable_iff (O : ReflectiveOracle) (F H : Family N) (x : G.Play) :
    (∃ σ : ProgramProfile G O, outcome σ = x ∧ Resists G O σ F ∧ Protects G O σ H) ↔
      Secure G F H x := by
  rw [← static_iff, ← enforcement_iff _ _ O]
  constructor
  · rintro ⟨σ, he, hr, hp⟩
    exact ⟨σ.code, he, (enforcement_local σ F H).mpr ⟨hr,hp⟩⟩
  · rintro ⟨p, he, h⟩
    exact ⟨⟨p⟩, he, (enforcement_local (O := O) ⟨p⟩ F H).mp h⟩

/-- All calibrated realizations can use the very same source. -/
theorem common_source (h : CooperativeStabilityCond G) :
    ∃ p : Codes G, ∀ O : ReflectiveOracle, let σ : ProgramProfile G O := ⟨p⟩
      ParetoEfficient G σ ∧ ReflectivelyStable G O σ ∧ JointResistance G σ ∧ ExposureFree G σ := by
  obtain ⟨x, he, hs⟩ := h
  obtain ⟨p,hp⟩ := uniform_implementation ((static_iff _ _ _).mpr hs)
  refine ⟨p, ?_⟩
  intro O
  let σ : ProgramProfile G O := ⟨p⟩
  have hx : outcome σ = x := (hp O).1
  obtain ⟨hr,hv⟩ := (enforcement_local σ _ _).mp (hp O).2
  obtain ⟨h1,h2⟩ := (resists_iff σ).mp hr
  exact ⟨(efficient_iff G σ).mpr (hx.symm ▸ he), h1, h2, hv⟩

theorem master_iff (G : EmbeddedGame N) (O : ReflectiveOracle) :
    (∃ σ : ProgramProfile G O, ParetoEfficient G σ ∧ ReflectivelyStable G O σ ∧
      JointResistance G σ ∧ ExposureFree G σ) ↔ CooperativeStabilityCond G := by
  constructor
  · rintro ⟨σ,he,hs,hc,hi⟩
    exact ⟨outcome σ, (efficient_iff G σ).mp he,
      (attainable_iff O _ _ _).mp ⟨σ, rfl, (resists_iff σ).mpr ⟨hs,hc⟩, hi⟩⟩
  · intro h
    obtain ⟨p,hp⟩ := common_source h
    exact ⟨⟨p⟩, hp O⟩

end MultiAgent
