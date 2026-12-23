import Mathlib.Data.Nat.Basic

/-!
A Hilbert calculus with a one-hole code interface. `check` represents the test
"the result of substituting this code into itself has a proof". We construct
the Löb sentence, rather than postulating a modal fixed-point rule. No assumption
that the object theory is Lean or that it proves its own soundness is used.
-/
namespace Reflection
universe u

structure Calculus (F : Type u) where
  imp : F → F → F
  bot : F
  box : F → F
  proves : F → Prop
  mp : ∀ {p q}, proves (imp p q) → proves p → proves q
  k : ∀ p q, proves (imp p (imp q p))
  s : ∀ p q r, proves (imp (imp p (imp q r)) (imp (imp p q) (imp p r)))
  necessitate : ∀ {p}, proves p → proves (box p)
  distribute : ∀ p q, proves (imp (box (imp p q)) (imp (box p) (box q)))
  introspect : ∀ p, proves (imp (box p) (box (box p)))
  Code : Type u
  plug : Code → Code → F
  imply : Code → F → Code
  plug_imply : ∀ c p d, plug (imply c p) d = imp (plug c d) p
  check : Code
  check_in : ∀ c, proves (imp (box (plug c c)) (plug check c))
  check_out : ∀ c, proves (imp (plug check c) (box (plug c c)))

namespace Calculus
variable {F : Type u} (T : Calculus F)

/-- External, bivalent interpretation of the fragment. -/
structure Sound where
  truth : F → Prop
  valid : ∀ {p}, T.proves p → truth p
  falsity : ¬ truth T.bot
  arrow : ∀ p q, truth (T.imp p q) ↔ (truth p → truth q)
  proof : ∀ p, truth (T.box p) ↔ T.proves p

lemma Sound.consistent (M : T.Sound) : ¬ T.proves T.bot := fun h => M.falsity (M.valid h)

lemma weaken {p} (hp : T.proves p) (q) : T.proves (T.imp q p) := T.mp (T.k p q) hp

lemma identity (p) : T.proves (T.imp p p) :=
  T.mp (T.mp (T.s p (T.imp p p) p) (T.k p _)) (T.k p p)

lemma comp {p q r} (hp : T.proves (T.imp p q)) (hq : T.proves (T.imp q r)) :
    T.proves (T.imp p r) := T.mp (T.mp (T.s p q r) (T.weaken hq p)) hp

lemma precompose {p q} (h : T.proves (T.imp p q)) (r) :
    T.proves (T.imp (T.imp q r) (T.imp p r)) := by
  have h₁ := T.comp (T.k (T.imp q r) p) (T.s p q r)
  exact T.mp (T.mp (T.s _ _ _) h₁) (T.weaken h _)

lemma lift_imp {p q} (h : T.proves (T.imp p q)) :
    T.proves (T.imp (T.box p) (T.box q)) := T.mp (T.distribute p q) (T.necessitate h)

/-- Substitution at the code of `check(·) → p` produces the desired sentence. -/
theorem diagonal (p : F) : ∃ a, T.proves (T.imp a (T.imp (T.box a) p)) ∧
    T.proves (T.imp (T.imp (T.box a) p) a) := by
  let c := T.imply T.check p
  have he : T.plug c c = T.imp (T.plug T.check c) p := T.plug_imply _ _ _
  refine ⟨T.plug c c, ?_, ?_⟩
  · exact (congrArg (fun z => T.proves (T.imp z (T.imp (T.box (T.plug c c)) p))) he.symm).mp
      (T.precompose (T.check_in c) p)
  · have h := T.precompose (T.check_out c) p
    exact (congrArg (fun z => T.proves (T.imp (T.imp (T.box (T.plug c c)) p) z)) he.symm).mp h

/-- Löb's rule from K, S, the three derivability conditions and substitution. -/
theorem lob {p : F} (h : T.proves (T.imp (T.box p) p)) : T.proves p := by
  obtain ⟨a, ha, hb⟩ := T.diagonal p
  have h₁ := T.comp (T.lift_imp ha) (T.distribute (T.box a) p)
  have h₂ := T.mp (T.mp (T.s _ _ _) h₁) (T.introspect a)
  have h₃ := T.comp h₂ h
  exact T.mp h₃ (T.necessitate (T.mp hb h₃))

/-- The successor's proof predicate need only contain the parent's, provably
on this particular contract. The successor itself need not be sound. -/
def Includes (next : F → F) (p : F) := T.proves (T.imp (T.box p) (next p))

def Licenses (next : F → F) (p : F) := T.proves (T.imp (next p) p)

theorem license_iff {next : F → F} {p : F} (h : T.Includes next p) :
    T.Licenses next p ↔ T.proves p :=
  ⟨fun hp => T.lob (T.comp h hp), fun hp => T.weaken hp _⟩

theorem no_blanket {next : F → F} (h : T.Includes next T.bot) (hc : ¬ T.proves T.bot) :
    ¬ ∀ p, T.Licenses next p := fun ht => hc ((T.license_iff h).mp (ht T.bot))

/-- Even a single *true* target can be obstructed. Con(T) is that target. -/
theorem true_obstruction (M : T.Sound) :
    ∃ p, M.truth p ∧ ¬ T.Licenses T.box p := by
  have hc := M.consistent T
  refine ⟨T.imp (T.box T.bot) T.bot, (M.arrow _ _).mpr (fun h => ?_), ?_⟩
  · exact (hc ((M.proof _).mp h)).elim
  · exact fun h => hc (T.lob (T.lob h))

end Calculus

/-! A concrete witness that the code, derivability and soundness requirements
coexist. A sentence is a bit at each natural proof depth, eventually constant.
Truth is the final bit; theoremhood requires every bit. -/
namespace Depth

def Stable (p : ℕ → Prop) := ∃ b : Prop, ∃ n, ∀ k ≥ n, p k ↔ b
abbrev Sentence := {p : ℕ → Prop // Stable p}

def bottom : Sentence := ⟨fun _ => False, False, 0, fun _ _ => Iff.rfl⟩

def imp (p q : Sentence) : Sentence :=
  ⟨fun n => p.val n → q.val n, by
    obtain ⟨a, i, hi⟩ := p.property
    obtain ⟨b, j, hj⟩ := q.property
    exact ⟨a → b, max i j, fun k hk => imp_congr (hi k (by omega)) (hj k (by omega))⟩⟩

lemma stable_down {p : ℕ → Prop} (h : ∀ i j, i ≤ j → p j → p i) : Stable p := by
  classical
  by_cases hall : ∀ n, p n
  · exact ⟨True, 0, fun k _ => iff_true_intro (hall k)⟩
  obtain ⟨n, hn⟩ := not_forall.mp hall
  exact ⟨False, n, fun k hk => iff_false_intro (fun hp => hn (h n k hk hp))⟩

def box (p : Sentence) : Sentence :=
  ⟨fun n => ∀ k < n, p.val k,
    stable_down (fun _ _ hij h k hk => h k (Nat.lt_of_lt_of_le hk hij))⟩

/-- One-hole codes append closed consequents to a test of self-substitution. -/
private def applyAt (b : Prop) (n : ℕ) : List Sentence → Prop
  | [] => b
  | p :: c => applyAt b n c → p.val n

private def stage (c : List Sentence) (n : ℕ) : Prop :=
  ∀ k, (_ : k < n) → applyAt (stage c k) k c
termination_by n

private def plug : List Sentence → List Sentence → Sentence
  | [], d => ⟨stage d, stable_down (by
      intro i j hij hj
      rw [stage] at hj ⊢
      exact fun k hk => hj k (Nat.lt_of_lt_of_le hk hij))⟩
  | p :: c, d => imp (plug c d) p

private lemma applied (c d : List Sentence) (n : ℕ) :
    (plug c d).val n ↔ applyAt (stage d n) n c := by
  induction c with
  | nil => rfl
  | cons p c ih => exact imp_congr ih Iff.rfl

private lemma checked (c : List Sentence) (n : ℕ) :
    (plug [] c).val n ↔ (box (plug c c)).val n := by
  change stage c n ↔ ∀ k < n, (plug c c).val k
  rw [stage]
  exact forall_congr' fun k => forall_congr' fun _ => (applied c c k).symm

def system : Calculus Sentence where
  imp := imp
  bot := bottom
  box := box
  proves p := ∀ n, p.val n
  mp h hp n := h n (hp n)
  k _ _ _ hp _ := hp
  s _ _ _ _ h k p := h p (k p)
  necessitate h _ k _ := h k
  distribute _ _ _ h f k hk := h k hk (f k hk)
  introspect _ _ h _ hk j hj := h j (Nat.lt_trans hj hk)
  Code := List Sentence
  plug := plug
  imply c p := p :: c
  plug_imply _ _ _ := rfl
  check := []
  check_in c n := (checked c n).mpr
  check_out c n := (checked c n).mp

def truth (p : Sentence) := ∃ n, ∀ k ≥ n, p.val k

def sound : system.Sound where
  truth := truth
  valid h := ⟨0, fun n _ => h n⟩
  falsity := by rintro ⟨n, h⟩; exact h n le_rfl
  arrow p q := by
    constructor
    · rintro ⟨i, h⟩ ⟨j, hp⟩
      exact ⟨max i j, fun k hk => h k (by omega) (hp k (by omega))⟩
    · intro h
      obtain ⟨b, i, hi⟩ := p.property
      by_cases hb : b
      · obtain ⟨j, hj⟩ := h ⟨i, fun k hk => (hi k hk).mpr hb⟩
        exact ⟨j, fun k hk _ => hj k hk⟩
      · exact ⟨i, fun k hk hp => (hb ((hi k hk).mp hp)).elim⟩
  proof p := by
    constructor
    · rintro ⟨n, h⟩ k
      exact h (max n (k+1)) (by omega) k (by omega)
    · exact fun h => ⟨0, fun _ _ k _ => h k⟩

theorem obstruction : ∃ p, truth p ∧ ¬ system.Licenses system.box p :=
  system.true_obstruction sound

end Depth
end Reflection
