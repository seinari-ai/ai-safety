import Reflection.Network
import Reflection.Lob

/-!
Adaptive self-modification. A controller can inspect the current source table,
query probabilities and the entire previous history. The operational tree is
indexed by the currently installed program. On rejection that program stays in
place. Acceptance installs the proposed program, with a new continuation.
-/
noncomputable section
namespace Reflection.Market
open Set
universe s e
variable {S : Type s} {E : Type e} {B F : Type*} {M : Market S E} {allow : E → Prop} {o u : S}
  {r : Oracle E} {A : Background S E B}

/-- The permitted proposal relation can, in particular, be a deductive gate. -/
inductive Plan (M : Market S E) (allow : E → Prop) : S → Type (max s e) where
  | stop (s) : Plan M allow s
  | toss {s} (p : Prob) (yes no : Plan M allow s) : Plan M allow s
  | offer (e : E) (license : allow e) (yes : Plan M allow (M.dst e))
      (no : Plan M allow (M.src e)) : Plan M allow (M.src e)

namespace Plan
instance : Nonempty (M.Plan allow u) := ⟨.stop u⟩

/-- Height counts attempts to rewrite, not private random bits. -/
def height : {v : S} → M.Plan allow v → ℕ
  | _, .stop _ => 0
  | _, .toss _ y n => max y.height n.height
  | _, .offer _ _ y n => max y.height n.height + 1

def eval (r : Oracle E) (V : S → ℝ) : {v : S} → M.Plan allow v → ℝ
  | v, .stop _ => V v
  | _, .toss p y n => mix p (eval r V y) (eval r V n)
  | _, .offer e _ y n => mix (r e) (eval r V y) (eval r V n)

lemma mono (t : M.Plan allow u) (r : Oracle E) {V W : S → ℝ} (h : ∀ v, V v ≤ W v) :
    t.eval r V ≤ t.eval r W := by
  induction t with
  | stop v => exact h v
  | toss p _ _ hy hn => exact mix_mono p hy hn
  | offer e _ _ _ hy hn => exact mix_mono (r e) hy hn

lemma le (t : M.Plan allow u) (r : Oracle E) {V : S → ℝ} {b : ℝ} (h : ∀ v, V v ≤ b) :
    t.eval r V ≤ b := by
  induction t with
  | stop v => exact h v
  | toss p _ _ hy hn => exact mix_le p hy hn
  | offer e _ _ _ hy hn => exact mix_le (r e) hy hn

lemma sub_eval (t : M.Plan allow u) (r : Oracle E) (c : ℝ) (V : S → ℝ) :
    c - t.eval r V = t.eval r (fun v => c - V v) := by
  induction t with
  | stop => rfl
  | toss p _ _ hy hn | offer _ _ _ _ hy hn =>
    simp only [eval, ← hy, ← hn, mix]; ring

/-- Actual loss in a common utility, with the same oracle in all counterfactuals. -/
def regret (t : M.Plan allow u) (P : Code S E B) (x : Oracle (E ⊕ B)) :=
  val P x u - t.eval (fun e => x (.inl e)) (val P x)

lemma regret_eq (t : M.Plan allow u) {P : Code S E B} {x : Oracle (E ⊕ B)}
    (h : M.Fits A r P x) : t.regret P x = t.eval r (loss P x u) := by
  unfold regret
  rw [funext h.profile, sub_eval]; rfl

lemma regret_le (t : M.Plan allow u) {P : Code S E B} {x : Oracle (E ⊕ B)}
    (h : M.Fits A r P x) : t.regret P x ≤ t.eval r (M.price r u) := by
  rw [t.regret_eq h]; exact t.mono r (h.le_price u)

/-- One realizing installation, chosen before the tree, is worst for every
fixed tree from the same incumbent (including trees with randomized offers). -/
theorem simultaneous (h : M.Solvent r) (A : Background S E B) (o : S) :
    ∃ P x, M.Fits A r P x ∧ ∀ (allow : E → Prop) (t : M.Plan allow o),
      t.regret P x = t.eval r (M.price r o) := by
  obtain ⟨P, x, hx, he⟩ := h.attain A o
  exact ⟨P, x, hx, fun _ t => by rw [t.regret_eq hx, he]⟩

end Plan

/-- Even exact introspection of the oracle's probabilities is allowed. It does
not disclose future independent draws. The choice at each reached history can
inspect all installed and proposed sources. -/
abbrev Controller (M : Market S E) (B : Type*) (allow : E → Prop) (o : S) :=
  Code S E B → Oracle (E ⊕ B) → M.Plan allow o

/-- A meaningful performance guarantee includes feasibility. -/
def Robust (M : Market S E) (A : Background S E B) (r : Oracle E) (allow : E → Prop)
    (o : S) (H : ℕ) (b : ℝ) : Prop :=
  (∃ P x, M.Fits A r P x) ∧ ∀ P x, M.Fits A r P x → ∀ C : M.Controller B allow o,
    (C P x).height ≤ H → (C P x).regret P x ≤ b

/-- Exact reduction from all code-inspecting controllers in all realizations
to finite trees in a single, explicit terminal-payoff problem. -/
theorem robust_iff (M : Market S E) (A : Background S E B) (r : Oracle E)
    (allow : E → Prop) (o : S) (H : ℕ) (b : ℝ) :
    M.Robust A r allow o H b ↔ M.Solvent r ∧
      ∀ t : M.Plan allow o, t.height ≤ H → t.eval r (M.price r o) ≤ b := by
  rw [Robust, feasible_iff M r A o]
  refine and_congr_right fun h => ⟨?_, ?_⟩
  · intro hrob t ht
    obtain ⟨P, x, hx, he⟩ := Plan.simultaneous h A o
    rw [← he allow t]
    exact hrob P x hx (fun _ _ => t) ht
  · intro htree P x hx C ht
    exact ((C P x).regret_le hx).trans (htree _ ht)

/-! The finite-horizon dual: a bound for each remaining height and incumbent.
This eliminates quantification over histories, even on infinite graphs. -/

def Envelope (M : Market S E) (r : Oracle E) (allow : E → Prop) (o : S)
    (U : ℕ → S → ℝ) : Prop :=
  (∀ n u, M.price r o u ≤ U n u) ∧ ∀ n e, allow e →
    mix (r e) (U n (M.dst e)) (U n (M.src e)) ≤ U (n + 1) (M.src e)

lemma Envelope.bound {U : ℕ → S → ℝ} (h : M.Envelope r allow o U)
    (t : M.Plan allow u) {n : ℕ} (hn : t.height ≤ n) : t.eval r (M.price r o) ≤ U n u := by
  induction t generalizing n with
  | stop => exact h.1 _ _
  | toss p y z hy hz =>
    rw [Plan.height, max_le_iff] at hn
    exact mix_le p (hy hn.1) (hz hn.2)
  | offer e he y z hy hz =>
    cases n with
    | zero => simp [Plan.height] at hn
    | succ n =>
      rw [Plan.height, Nat.succ_le_succ_iff, max_le_iff] at hn
      exact (mix_mono _ (hy hn.1) (hz hn.2)).trans (h.2 n e he)

/-- The two continuations are chosen independently. Suprema need not be achieved. -/
private lemma mix_sup {Y N : Type*} [Nonempty Y] [Nonempty N]
    (p : Prob) (f : Y → ℝ) (g : N → ℝ) (b : ℝ)
    (h : ∀ y n, mix p (f y) (g n) ≤ b) : mix p (⨆ y, f y) (⨆ n, g n) ≤ b := by
  apply le_of_forall_pos_lt_add
  intro δ hδ
  obtain ⟨y, hy⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ y, f y) (half_pos hδ))
  obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup (sub_lt_self (⨆ n, g n) (half_pos hδ))
  have hm := mix_mono p hy.le hn.le
  have hb := h y n
  unfold mix at *; linarith

private abbrev Limited (M : Market S E) (allow : E → Prop) (n : ℕ) (u : S) :=
  {t : M.Plan allow u // t.height ≤ n}

private instance (n : ℕ) : Nonempty (M.Limited allow n u) := ⟨⟨.stop u, Nat.zero_le n⟩⟩

/-- Value of the finite-horizon terminal problem with distance as reward. -/
def best (M : Market S E) (r : Oracle E) (allow : E → Prop) (o : S) (n : ℕ) (u : S) : ℝ :=
  ⨆ t : M.Limited allow n u, t.val.eval r (M.price r o)

private lemma le_best (hs : M.Solvent r) (t : M.Plan allow u) {n : ℕ} (ht : t.height ≤ n) :
    t.eval r (M.price r o) ≤ M.best r allow o n u := by
  unfold best
  refine le_ciSup (f := fun t : M.Limited allow n u => t.val.eval r (M.price r o)) ?_ ⟨t, ht⟩
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩
  exact a.val.le r fun v => hs.price_le (M.walk_one r o v)

theorem best_envelope (hs : M.Solvent r) (allow : E → Prop) (o : S) :
    M.Envelope r allow o (M.best r allow o) := by
  constructor
  · exact fun n u => le_best (o := o) (allow := allow) (n := n) hs (Plan.stop u) (Nat.zero_le n)
  intro n e he
  unfold best
  apply mix_sup
  intro y z
  exact le_best hs (.offer e he y.val z.val) (Nat.succ_le_succ (max_le y.property z.property))

theorem finite_boundary (M : Market S E) (A : Background S E B) (r : Oracle E)
    (allow : E → Prop) (o : S) (H : ℕ) (b : ℝ) :
    M.Robust A r allow o H b ↔ M.Solvent r ∧ ∃ U, M.Envelope r allow o U ∧ U H o ≤ b := by
  rw [robust_iff]
  refine and_congr_right fun hs => ⟨?_, ?_⟩
  · intro hb
    exact ⟨_, best_envelope hs allow o, ciSup_le fun t => hb _ t.property⟩
  · rintro ⟨U, hu, hb⟩ t ht
    exact (hu.bound t ht).trans hb

/-! Arbitrarily many finite retries change the certificate. The control graph
contains just executable transitions with positive probability of acceptance.
It is distinct from the signed evidence graph. -/
inductive Reach (M : Market S E) (r : Oracle E) (allow : E → Prop) (o : S) : S → Prop where
  | start : Reach M r allow o o
  | step (e) : Reach M r allow o (M.src e) → allow e → r e ≠ 0 → Reach M r allow o (M.dst e)

private def forever (M : Market S E) (r : Oracle E) (allow : E → Prop) (o u : S) : ℝ :=
  ⨆ t : M.Plan allow u, t.eval r (M.price r o)

private lemma le_forever (hs : M.Solvent r) (t : M.Plan allow u) :
    t.eval r (M.price r o) ≤ M.forever r allow o u := by
  refine le_ciSup (f := fun a : M.Plan allow u => a.eval r (M.price r o)) ?_ t
  refine ⟨1, ?_⟩
  rintro _ ⟨a, rfl⟩; exact a.le r fun v => hs.price_le (M.walk_one r o v)

/-- Once repeated attempts are available, a positive-probability transition
cannot increase the supremum obtainable by the adversary. -/
private lemma retry (hs : M.Solvent r) (o : S) (e : E) (he : allow e) (hp : r e ≠ 0) :
    M.forever r allow o (M.dst e) ≤ M.forever r allow o (M.src e) := by
  have h : mix (r e) (M.forever r allow o (M.dst e)) (M.forever r allow o (M.src e)) ≤
      M.forever r allow o (M.src e) := by
    apply mix_sup
    exact fun y n => le_forever hs (.offer e he y n)
  have pos : 0 < (r e : ℝ) := lt_of_le_of_ne (r e).2.1
    (Ne.symm (mt Icc.coe_eq_zero.mp hp))
  apply le_of_not_gt
  intro hn
  have := mul_pos pos (sub_pos.mpr hn)
  unfold mix at h; linarith

lemma Reach.bound {b : ℝ} (h : ∀ v, M.Reach r allow o v → M.price r o v ≤ b)
    (t : M.Plan allow u) (hu : M.Reach r allow o u) : t.eval r (M.price r o) ≤ b := by
  induction t with
  | stop => exact h _ hu
  | toss p _ _ hy hn => exact mix_le p (hy hu) (hn hu)
  | offer e he _ _ hy hn =>
    by_cases hp : r e = 0
    · rw [Plan.eval, hp, mix_zero]; exact hn hu
    · exact mix_le (r e) (hy (.step e hu he hp)) (hn hu)

/-- Exact stability at all finite horizons, in expected value. -/
theorem retry_boundary (M : Market S E) (A : Background S E B) (r : Oracle E)
    (allow : E → Prop) (o : S) (b : ℝ) :
    (∀ H, M.Robust A r allow o H b) ↔ M.Solvent r ∧
      ∀ v, M.Reach r allow o v → M.price r o v ≤ b := by
  simp only [robust_iff]
  constructor
  · intro h
    have hs := (h 0).1
    refine ⟨hs, fun v hv => ?_⟩
    have hb : M.forever r allow o o ≤ b := ciSup_le fun t => (h t.height).2 t le_rfl
    have hv' : M.forever r allow o v ≤ b := by
      induction hv with
      | start => exact hb
      | step e _ he hp ih => exact (retry hs o e he hp).trans ih
    exact (le_forever hs (.stop v)).trans hv'
  · rintro ⟨hs, h⟩ H
    exact ⟨hs, fun t _ => Reach.bound h t .start⟩

/-- A distinct calculus can be installed at every program name. Containment
is a theorem in the *parent*, not a statement about the metatheory. -/
structure Review (M : Market S E) (F : Type*) where
  theory : S → Calculus F
  goal : E → F
  includes : ∀ e, (theory (M.src e)).Includes (theory (M.dst e)).box (goal e)

def Review.licensed (G : M.Review F) (e : E) :=
  (G.theory (M.src e)).Licenses (G.theory (M.dst e)).box (G.goal e)

def Review.direct (G : M.Review F) (e : E) := (G.theory (M.src e)).proves (G.goal e)

theorem Review.eliminate (G : M.Review F) : G.licensed = G.direct :=
  funext fun e => propext ((G.theory (M.src e)).license_iff (G.includes e))

/-- Joint boundary. The left side speaks about installed code, self-reflection
proofs, fixed points and adaptive execution. The right side uses direct proofs,
reachability, and signed walks; it quantifies over none of those executions. -/
theorem reflective_boundary (M : Market S E) (G : M.Review F) (A : Background S E B)
    (r : Oracle E) (o : S) (b : ℝ) :
    (∀ H, M.Robust A r G.licensed o H b) ↔ M.Solvent r ∧
      ∀ v, M.Reach r G.direct o v → ∀ δ : ℝ, 0 < δ →
        ∃ c, M.Walk r o v c ∧ c < b + δ := by
  rw [G.eliminate, retry_boundary]
  exact and_congr_right fun hs => forall_congr' fun v => imp_congr_right fun _ => hs.price_iff o v b

end Reflection.Market
