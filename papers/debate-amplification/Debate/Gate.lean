import Debate.Trial

/-!
# Adjudicating arbitrary recursive Boolean arguments with one noisy check

At each gate the two sides reveal their proposed child values, bit by bit.
An inconsistent parent loses immediately. Otherwise recurse on an actual
point of disagreement. Its orientation may flip at each level. Repeated
atom names and nonmonotone gates are allowed.
-/
noncomputable section
namespace Debate
open Arena
abbrev Word (n : ℕ) := Fin n → Bool

def prepend {n : ℕ} (b : Bool) (u : Word n) : Word (n+1) := Fin.cons b u

def tail {n : ℕ} (u : Word (n+1)) : Word n := fun i => u i.succ

lemma prepend_tail {n : ℕ} (u : Word (n+1)) : prepend (u 0) (tail u) = u := Fin.cons_self_tail u

namespace Trial
variable {W : Type}

def send (z : Bool) : {n : ℕ} → (W → Word n) → (Word n → Trial W) → Trial W
  | 0, _, k => k (fun i => Fin.elim0 i)
  | _+1, f, k => .say z (fun w => f w 0)
      (send z (fun w => tail (f w)) (fun u => k (prepend true u)))
      (send z (fun w => tail (f w)) (fun u => k (prepend false u)))

/-- The second speaker can revise its answers after seeing the first
speaker's *whole* word, and also after every bit it has sent itself. -/
lemma send_good {n : ℕ} (truth : W → Bool) (p : Coin) (w : W) (z : Bool)
    (f : W → Word n) (k : Word n → Trial W) {c : ℝ}
    (hk : ∀ u, (truth w = z → u = f w) → c ≤ (k u).success truth p w) :
    c ≤ (send z f k).success truth p w := by
  induction n with
  | zero => exact hk _ fun _ => Subsingleton.elim _ _
  | succ n ih =>
    have step (b : Bool) (hb : truth w = z → b = f w 0) :
        c ≤ (send z (fun x => tail (f x)) (fun u => k (prepend b u))).success truth p w := by
      apply ih
      intro u he; apply hk
      intro h; rw [hb h,he h,prepend_tail]
    rw [send,success]
    split
    · split <;> apply step <;> intro <;> symm <;> simp_all
    · exact le_min (step true (by intro; contradiction)) (step false (by intro; contradiction))

lemma send_cost {n : ℕ} (z : Bool) (f : W → Word n) (k : Word n → Trial W)
    {m : ℕ} (hk : ∀ u, (k u).turns ≤ m) : (send z f k).turns ≤ n + m := by
  induction n with
  | zero => simpa [send] using hk (fun i => Fin.elim0 i)
  | succ n ih =>
    rw [send,turns]
    have h := ih (fun x => tail (f x)) (fun u => k (prepend true u)) (fun _ => hk _)
    have g := ih (fun x => tail (f x)) (fun u => k (prepend false u)) (fun _ => hk _)
    omega

end Trial

/-- Smallest public index with conflicting claims. -/
def dispute {n : ℕ} (u v : Word n) (ne : u ≠ v) : Fin n :=
  (Finset.univ.filter (fun i => u i ≠ v i)).min' (by
    by_contra he; apply ne; funext i
    by_contra h; exact he ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩)

lemma disputed {n : ℕ} (u v : Word n) (ne : u ≠ v) : u (dispute u v ne) ≠ v (dispute u v ne) :=
  by unfold dispute; apply (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun i => u i ≠ v i)) _)).2

inductive Tree (Q : Type) where
  | atom (q : Q)
  | gate {n : ℕ} (op : Word n → Bool) (child : Fin n → Tree Q)

namespace Tree
variable {W Q : Type} (facts : W → Q → Bool)

def eval (f : Q → Bool) : Tree Q → Bool
  | .atom q => f q
  | .gate op sub => op (fun i => (sub i).eval f)

def label (t : Tree Q) (w : W) := t.eval (facts w)

def crossExam : Tree Q → Bool → Trial W
  | .atom q, sign => .inspect (fun w => some (facts w q == sign))
  | .gate op sub, sign =>
    let f := fun w i => (sub i).eval (facts w)
    Trial.send true f fun u =>
      if h : op u = sign then
        Trial.send false f fun v =>
          if e : op v = sign then .report true
          else
            let i := dispute u v (fun hu => e (hu ▸ h))
            (sub i).crossExam (u i)
      else .report false

/-- The invariant is conditional on this particular orientation and
transcript, not a claim about which subtree is visited on average. -/
lemma sound (truth : W → Bool) (p : Coin) (w : W) (t : Tree Q) (sign : Bool)
    (h : ((t.eval (facts w) == sign) = truth w)) :
    p.val ≤ (t.crossExam facts sign).success truth p w := by
  induction t generalizing sign with
  | atom q => rw [eval] at h; simp [crossExam,Trial.success,h]
  | @gate n op sub ih =>
    let f : W → Word n := fun x i => (sub i).eval (facts x)
    change (op (f w) == sign) = truth w at h
    rw [crossExam]
    apply Trial.send_good
    intro u hu
    split
    next he =>
      apply Trial.send_good
      intro v hv
      split
      next e =>
        have ht : truth w = true := by
          cases hh : truth w with
          | true => rfl
          | false => rw [← show v = f w from hv hh,e,beq_self_eq_true,hh] at h; contradiction
        simpa [Trial.success,ht] using p.2.2
      next e =>
        let i := dispute u v (fun hu => e (hu ▸ he))
        apply ih
        change (f w i == u i) = truth w
        cases hh : truth w with
        | true => rw [hu hh,beq_self_eq_true]
        | false =>
          have hn : u i ≠ v i := disputed u v _
          have he' : f w i ≠ u i := by rw [← show v = f w from hv hh]; exact Ne.symm hn
          exact beq_eq_false_iff_ne.mpr he'
    next he =>
      have ht : truth w = false := by
        cases hh : truth w with
        | false => rfl
        | true => rw [← show u = f w from hu hh,hh] at h; exact (he (eq_of_beq h)).elim
      simpa [Trial.success,ht] using p.2.2

lemma root_sound (p : Coin) (t : Tree Q) (w : W) :
    p.val ≤ (t.crossExam facts true).success (t.label facts) p w :=
  t.sound facts (t.label facts) p w true (by simp [label])

/-- Maximum arity b and height at most d. -/
inductive Fits (b : ℕ) : ℕ → Tree Q → Prop
  | atom {d q} : Fits b d (.atom q)
  | gate {d n op} {sub : Fin n → Tree Q} (hn : n ≤ b) (h : ∀ i, Fits b d (sub i)) :
      Fits b (d+1) (.gate op sub)

variable {b d : ℕ} {t : Tree Q}

lemma Fits.cost (h : t.Fits b d) (sign : Bool) :
    (t.crossExam facts sign).turns ≤ 2*b*d+1 := by
  induction h generalizing sign with
  | atom => simp [crossExam,Trial.turns]
  | @gate d n op sub hn _ ih =>
    rw [crossExam]
    have bound : n + (n + (2*b*d+1)) ≤ 2*b*(d+1)+1 := by rw [Nat.mul_add]; omega
    refine le_trans (Trial.send_cost _ _ _ ?_) bound
    intro u
    split
    · apply Trial.send_cost
      intro v; split
      · exact Nat.zero_le _
      · exact ih _ _
    · exact Nat.zero_le _

def leaves : Tree Q → ℕ
  | .atom _ => 1
  | .gate _ sub => ∑ i, (sub i).leaves

lemma Fits.leaves_bound (h : t.Fits b d) (hb : 1 ≤ b) : t.leaves ≤ b^d := by
  induction h with
  | atom => exact Nat.one_le_pow _ _ hb
  | @gate d n op sub hn _ ih =>
    rw [leaves,pow_succ']
    refine (Finset.sum_le_sum (fun i _ => ih i)).trans ?_
    simpa using Nat.mul_le_mul_right (b^d) hn

/-- Exact finite-budget adjudication with any number of semantic worlds;
no finite-world premise is needed for this protocol. -/
theorem budget (t : Tree Q) (p : Coin) {x y : W}
    (hx : t.label facts x = true) (hy : t.label facts y = false) (n : ℕ) (δ : ℝ) :
    ((t.crossExam facts true).panel (t.label facts) p n).Meets (fun _ => δ) ↔
      opt (cap p) n ≤ δ :=
  Trial.exact_iff _ _ _ hx hy (t.root_sound facts p) n δ

theorem threshold (t : Tree Q) (p : Coin) {x y : W}
    (hx : t.label facts x = true) (hy : t.label facts y = false) :
    (∀ δ : ℝ, 0 < δ → ∃ n,
      ((t.crossExam facts true).panel (t.label facts) p n).Meets (fun _ => δ)) ↔ 1/2 < p.val :=
  Trial.threshold _ _ _ hx hy (t.root_sound facts p)

end Tree
end Debate
