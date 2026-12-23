import Reflection.Program

/-!
Programs are evaluated in one shared oracle environment. On each proposed rewrite
we flip a fair coin between running the candidate and negating the incumbent.
Thus a threshold in probability units is a reserve in value units. A profile
fixes the probabilities of answering yes, not the results of individual draws.
-/
noncomputable section
namespace Reflection
open Set
variable {S E B : Type*}

/-- Program names S, proposed rewrites E. Multiple tests of a pair are allowed. -/
structure Market (S E : Type*) where
  src : E → S
  dst : E → S
  threshold : E → Prob
  error : E → ℝ
  nonneg : ∀ e, 0 ≤ error e

/-- Installed source at each program name. The right summand contains arbitrary
background queries, possibly inspecting this very table. -/
abbrev Code (S E B : Type*) := S → Program (E ⊕ B)
abbrev Background (S E B : Type*) := Code S E B → B → Query (E ⊕ B)

def val (P : Code S E B) (x : Oracle (E ⊕ B)) (s : S) := Program.run x (P s)

def loss (P : Code S E B) (x : Oracle (E ⊕ B)) (a b : S) := val P x a - val P x b

namespace Market
variable (M : Market S E)

def margin (e : E) := 2 * (M.threshold e : ℝ) - 1
def debit (e : E) := 2 * M.error e - M.margin e
def credit (e : E) := 2 * M.error e + M.margin e

def experiment (P : Code S E B) (e : E) : Program (E ⊕ B) :=
  .toss half (P (M.dst e)) (.negate (P (M.src e)))

def compare (P : Code S E B) (e : E) : Query (E ⊕ B) :=
  (M.experiment P e).test (M.threshold e)

/-- The executable comparator and its exact conversion factor. -/
theorem compare_probability (P : Code S E B) (x : Oracle (E ⊕ B)) (e : E) :
    (M.compare P e).law.mass x true = (1 - loss P x (M.src e) (M.dst e)) / 2 := by
  simp only [compare, experiment, Program.test, Query.total, Program.run, mix, half, loss, val, ↓reduceIte]
  ring

/-- All proposed tests are observable, including those that are never installed.
The background is exact; each comparison has its own tolerance. -/
structure Fits (A : Background S E B) (r : Oracle E) (P : Code S E B)
    (x : Oracle (E ⊕ B)) : Prop where
  profile : ∀ e, x (.inl e) = r e
  judged : ∀ e, (M.compare P e).Honest x (.inl e) (M.error e)
  context : ∀ b, (A P b).Honest x (.inr b) 0

/-- Before observing a profile, every code table has a simultaneous solution,
including feedback loops. In fact all comparisons can be exact. -/
theorem equilibrium (A : Background S E B) (P : Code S E B) :
    ∃ r x, M.Fits A r P x ∧ Reflective (Sum.elim (M.compare P) (A P)) x := by
  obtain ⟨x, hx⟩ := reflective_exists (Sum.elim (M.compare P) (A P))
  exact ⟨fun e => x (.inl e), x, ⟨fun _ => rfl,
    fun e => (hx (.inl e)).weaken (M.nonneg e), fun b => hx (.inr b)⟩, hx⟩

/-- A yes draw in the support bounds forward loss. A no draw in the support
bounds reverse loss. A genuinely mixed answer imposes both inequalities. -/
theorem honest_iff (P : Code S E B) (x : Oracle (E ⊕ B)) (e : E) :
    (M.compare P e).Honest x (.inl e) (M.error e) ↔
    (x (.inl e) ≠ 0 → loss P x (M.src e) (M.dst e) ≤ M.debit e) ∧
    (x (.inl e) ≠ 1 → loss P x (M.dst e) (M.src e) ≤ M.credit e) := by
  rw [compare, Program.honest_test, experiment]
  simp only [Program.run, mix, half, loss, val, debit, credit, margin]
  constructor
  · rintro ⟨hy, hn⟩
    exact ⟨fun h => le_of_not_gt fun h' => h (hn (by linarith)),
      fun h => le_of_not_gt fun h' => h (hy (by linarith))⟩
  · rintro ⟨hy, hn⟩
    exact ⟨fun h => by_contra fun h' => by linarith [hn h'],
      fun h => by_contra fun h' => by linarith [hy h']⟩

variable (r : Oracle E)

/-- Signed evidence graph. The unit arcs implement the range of a single
common utility, including between names with no proposal linking them. -/
inductive Arc : S → S → ℝ → Prop where
  | range (u v : S) : Arc u v 1
  | yes (e : E) (h : r e ≠ 0) : Arc (M.src e) (M.dst e) (M.debit e)
  | no (e : E) (h : r e ≠ 1) : Arc (M.dst e) (M.src e) (M.credit e)

/-- Walks in the evidence graph, not execution histories. -/
inductive Walk : S → S → ℝ → Prop where
  | nil (u : S) : Walk u u 0
  | snoc {u v w a b} : Walk u v a → M.Arc r v w b → Walk u w (a + b)

def Solvent := ∀ u c, M.Walk r u u c → 0 ≤ c

def Potential (V : S → ℝ) : Prop := ∀ ⦃u v c⦄, M.Arc r u v c → V u - V v ≤ c

/-- Infimum, since both the program and the query populations can be infinite. -/
def price (u v : S) := sInf {c | M.Walk r u v c}

variable {M r} {A : Background S E B} {P : Code S E B} {x : Oracle (E ⊕ B)}

lemma Fits.potential (h : M.Fits A r P x) : M.Potential r (val P x) := by
  intro u v c ha
  cases ha with
  | range u v => exact (sub_le_self _ (Program.valid (P v) x).1).trans (Program.valid (P u) x).2
  | yes e he => exact ((M.honest_iff P x e).mp (h.judged e)).1 (by rwa [h.profile])
  | no e he => exact ((M.honest_iff P x e).mp (h.judged e)).2 (by rwa [h.profile])

/-- Every admissible potential can be implemented, even against an arbitrary
background of self-referential queries that sees the installed code. -/
theorem realize (A : Background S E B) {V : S → ℝ} (hv : ∀ u, V u ∈ Icc (0 : ℝ) 1)
    (h : M.Potential r V) :
    ∃ P x, M.Fits A r P x ∧ val P x = V := by
  let P : Code S E B := fun u => .coin ⟨V u, hv u⟩
  let m := Sum.elim (M.compare P) (A P)
  obtain ⟨x, he, hb⟩ := reflective_extension m (range Sum.inl) (Sum.elim r (fun _ => 0))
  have hp (e) : x (.inl e) = r e := he _ (mem_range_self e)
  refine ⟨P, x, ⟨hp, fun e => ?_, fun b => hb (.inr b) (by simp)⟩, rfl⟩
  rw [honest_iff, hp]
  exact ⟨fun h' => h (.yes e h'), fun h' => h (.no e h')⟩

lemma Walk.bound {u v : S} {c : ℝ} (h : M.Walk r u v c) {V : S → ℝ}
    (hv : M.Potential r V) : V u - V v ≤ c := by
  induction h with
  | nil => simp
  | snoc _ he ih => linarith [hv he]

lemma Potential.solvent {V : S → ℝ} (h : M.Potential r V) : M.Solvent r :=
  fun _ _ hw => by simpa using hw.bound h

lemma Fits.solvent (h : M.Fits A r P x) : M.Solvent r := h.potential.solvent

variable (M r) in
lemma walk_one (u v : S) : M.Walk r u v 1 := by
  simpa using Walk.snoc (.nil u) (Arc.range (M := M) (r := r) u v)

lemma Solvent.lower (h : M.Solvent r) (u v : S) : BddBelow {c | M.Walk r u v c} := by
  refine ⟨-1, fun c hc => ?_⟩
  have := h u _ (Walk.snoc hc (.range v u))
  linarith

lemma Solvent.price_le (h : M.Solvent r) {u v : S} {c : ℝ} (hw : M.Walk r u v c) :
    M.price r u v ≤ c := csInf_le (h.lower _ _) hw

lemma Solvent.price_self (h : M.Solvent r) (u : S) : M.price r u u = 0 :=
  le_antisymm (h.price_le (.nil _)) (le_csInf ⟨0, Walk.nil _⟩ (h u))

lemma Solvent.price_arc (h : M.Solvent r) (o : S) {u v : S} {c : ℝ} (e : M.Arc r u v c) :
    M.price r o v ≤ M.price r o u + c := by
  apply sub_le_iff_le_add.mp
  exact le_csInf ⟨1, M.walk_one r o u⟩ fun _ hw => sub_le_iff_le_add.mpr (h.price_le (.snoc hw e))

lemma Potential.le_price {V : S → ℝ} (h : M.Potential r V) (u v : S) :
    V u - V v ≤ M.price r u v :=
  le_csInf ⟨1, M.walk_one r u v⟩ fun _ hw => Walk.bound hw h

lemma Fits.le_price (h : M.Fits A r P x) (u v : S) : loss P x u v ≤ M.price r u v :=
  h.potential.le_price u v

/-- The signed distance vector, translated and reversed into the unit interval,
attains the worst allowed loss to *all* destinations from o at once. -/
theorem Solvent.attain (h : M.Solvent r) (A : Background S E B) (o : S) :
    ∃ P x, M.Fits A r P x ∧ loss P x o = M.price r o := by
  let D := M.price r o
  let a := sSup (range D)
  let V := fun u => a - D u
  have hv (u) : V u ∈ Icc (0 : ℝ) 1 := by
    refine ⟨sub_nonneg.mpr (le_csSup ?_ (mem_range_self u)), sub_le_iff_le_add'.mpr ?_⟩
    · refine ⟨1, ?_⟩
      rintro _ ⟨v, rfl⟩; exact h.price_le (M.walk_one r o v)
    · apply csSup_le ⟨D u, mem_range_self u⟩
      rintro _ ⟨v, rfl⟩; exact h.price_arc o (.range u v)
  have hp : M.Potential r V := by
    intro u v c he
    unfold V D; linarith [h.price_arc o he]
  obtain ⟨P, x, hx, he⟩ := realize A hv hp
  refine ⟨P, x, hx, ?_⟩
  funext v
  simp [loss, he, V, D, h.price_self]

/-- Exact feasibility test for a specified response profile. -/
theorem feasible_iff (M : Market S E) (r : Oracle E) (A : Background S E B) (o : S) :
    (∃ P x, M.Fits A r P x) ↔ M.Solvent r := by
  constructor
  · rintro ⟨P, x, h⟩; exact h.solvent
  · intro h; obtain ⟨P, x, hx, _⟩ := h.attain A o; exact ⟨P, x, hx⟩

/-- A path-only form of the certificate, including nonattained infima. -/
theorem Solvent.price_iff (h : M.Solvent r) (u v : S) (b : ℝ) :
    M.price r u v ≤ b ↔ ∀ δ : ℝ, 0 < δ → ∃ c, M.Walk r u v c ∧ c < b + δ := by
  constructor
  · intro hb δ hδ
    exact exists_lt_of_csInf_lt ⟨1, M.walk_one r u v⟩ (hb.trans_lt (lt_add_of_pos_right _ hδ))
  · intro hp
    apply le_of_forall_pos_lt_add
    intro δ hδ; obtain ⟨c, hw, hc⟩ := hp δ hδ; exact (h.price_le hw).trans_lt hc

end Market
end Reflection
