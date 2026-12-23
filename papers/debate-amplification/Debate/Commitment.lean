import Debate.Examples

/-!
# Commit to a disputed atom once, then reexamine it

The dialogue can be amortized across all paid checks. A branch selected by a
fresh coin instead of by the two speakers has different semantics and is
intentionally absent from `Contest`.
-/
noncomputable section
namespace Debate
open Arena Block
variable {W Q : Type} {D : Dispute W Q} {T : Trial W} {n m : ℕ}

namespace Dispute
inductive Contest (D : Dispute W Q) : Trial W → Prop where
  | report (b : Bool) : Contest D (.report b)
  | inspect (q : Q) (s : Bool) : Contest D (.inspect (D.oriented q s))
  | say {l r} (z : Bool) (f : W → Bool) : Contest D l → Contest D r → Contest D (.say z f l r)

lemma Contest.send {k : ℕ} (z : Bool) (f : W → Word k) (g : Word k → Trial W)
    (h : ∀ u, D.Contest (g u)) : D.Contest (Trial.send z f g) := by
  induction k with
  | zero => exact h _
  | succ k ih => exact .say _ _ (ih _ _ (fun _ => h _)) (ih _ _ (fun _ => h _))

end Dispute

namespace Trial

def speech : Trial W → ℕ
  | .report _ | .inspect _ => 0
  | .say _ _ l r | .draw _ l r => max l.speech r.speech + 1

lemma send_speech {k : ℕ} (z : Bool) (f : W → Word k) (g : Word k → Trial W)
    (h : ∀ u, (g u).speech ≤ m) : (Trial.send z f g).speech ≤ k + m := by
  induction k with
  | zero => simpa [send] using h (fun i => Fin.elim0 i)
  | succ k ih =>
    rw [send,speech]
    have a := ih (fun w => tail (f w)) (fun u => g (prepend true u)) (fun _ => h _)
    have b := ih (fun w => tail (f w)) (fun u => g (prepend false u)) (fun _ => h _)
    omega

/-- Duplicate the observation, not the dialogue. -/
def commit (truth : W → Bool) (p : Coin) (n : ℕ) : Trial W → Block W
  | .report _ => .exit
  | .inspect f => series (fun _ => (Trial.inspect f).block truth p) 0 n
  | .say z f l r => .speak truth z f (l.commit truth p n) (r.commit truth p n)
  | .draw q l r => .read (fun _ => Band.fixed q) (l.commit truth p n) (r.commit truth p n)

end Trial

namespace Dispute.Contest
variable {p : Coin}

lemma legal (h : D.Contest T) (p : Coin) (n : ℕ) : D.Access p n (T.commit D.root p n) ∧
    (T.commit D.root p n).turns ≤ T.speech + n := by
  induction h with
  | report => exact ⟨.stop,Nat.zero_le _⟩
  | inspect q s =>
    refine ⟨(Legal.inspect (D := D) q s).series_access _ _ _,?_⟩
    simp [Trial.commit,turns_series,Trial.block_turns,Trial.turns,Trial.speech]
  | say z f _ _ ih jh =>
    refine ⟨.say z f ih.1 jh.1,?_⟩
    rw [Trial.commit,speak,turns,Trial.speech]; omega

lemma sound (h : D.Contest T) (hp : 1/2 ≤ p.val) (n : ℕ) {A : Set W}
    (hs : ∀ w ∈ A, p.val ≤ T.success D.root p w) :
    On A ((T.commit D.root p n).thenPlay (Arena.decide D.root)) (opt p n) := by
  induction h generalizing A with
  | report b =>
    rw [Trial.commit,thenPlay,on_iff]
    refine ⟨.mix (if b then one else zero) .done .done,fun w hw => ?_⟩
    have e : b = D.root w := by
      by_contra h
      have hh := hs w hw
      rw [Trial.success,if_neg h] at hh; linarith
    have h0 := (err_bounds p.2 n 1 1).1
    change avg (if b then one else zero : Coin) (if D.root w then zero else one : Coin) (if D.root w then one else zero : Coin) ≤ _
    rw [e]; cases D.root w <;> simpa [zero,one,avg,opt] using h0
  | inspect q z =>
    rw [Trial.commit,Trial.play_series,on_iff]
    refine ⟨(Trial.inspect (D.oriented q z)).score D.root p p n 1 1,fun w hw => ?_⟩
    simpa [opt] using Trial.score_risk D.root p _ hp w (hs w hw) n zero_le_one zero_le_one
  | say z f _ _ ih jh =>
    rw [Trial.commit,speak,thenPlay]
    apply on_read
    · apply ih; intro w hw
      have a := hs w hw.1
      rw [Trial.success] at a
      by_cases hz : D.root w = z
      · have hq := hw.2
        have hf : f w = true := by cases he : f w <;> simp_all [Band.fixed,zero]
        simpa only [hz,hf,↓reduceIte] using a
      · rw [if_neg hz] at a; exact a.trans (min_le_left _ _)
    · apply jh; intro w hw
      have a := hs w hw.1
      rw [Trial.success] at a
      by_cases hz : D.root w = z
      · have hq := hw.2
        have hf : f w = false := by cases he : f w <;> simp_all [Band.fixed,one]
        simpa only [hz,hf,↓reduceIte,Bool.false_eq_true] using a
      · rw [if_neg hz] at a; exact a.trans (min_le_right _ _)

/-- A single sound dialogue suffices for the all-protocol minimax value.
The lower bound allows unbounded speech and arbitrary interleaving. -/
theorem optimal {x y : W} (h : D.Contest T) (hx : D.root x = true) (hy : D.root y = false)
    (hs : ∀ w, p.val ≤ T.success D.root p w) (hm : T.speech + n ≤ m) (δ : ℝ) :
    D.Feasible p n m δ ↔ opt (cap p) n ≤ δ := by
  refine ⟨fun hh => hh.lower hx hy,fun hd => ?_⟩
  rcases le_total (1/2) p.val with hp|hp
  · simp only [cap,max_eq_right hp] at hd
    exact ⟨_,(h.legal p n).1,(h.legal p n).2.trans hm,(on_all _ _).mp
      (on_mono (h.sound hp n (fun w _ => hs w)) hd)⟩
  · simp only [cap,max_eq_left hp,opt_half] at hd
    exact chance _ _ _ _ hd

end Dispute.Contest

namespace Tree
variable (facts : W → Q → Bool) {t : Tree Q} {b d : ℕ}

/-- The legal paid questions are exactly atom names, never entire subtrees. -/
def problem (t : Tree Q) : Dispute W Q := ⟨t.label facts,fun w q => some (facts w q)⟩

lemma contest (target t : Tree Q) (sign : Bool) :
    (target.problem facts).Contest (t.crossExam facts sign) := by
  induction t generalizing sign with
  | atom q => exact .inspect q sign
  | gate op sub ih =>
    rw [crossExam]; apply Dispute.Contest.send; intro u; split
    · apply Dispute.Contest.send; intro v; split
      · exact .report _
      · exact ih _ _
    · exact .report _

lemma Fits.speech (h : t.Fits b d) (sign : Bool) : (t.crossExam facts sign).speech ≤ 2*b*d := by
  induction h generalizing sign with
  | atom => exact Nat.zero_le _
  | @gate d n op sub hn _ ih =>
    rw [crossExam]
    have hb : n+(n+2*b*d) ≤ 2*b*(d+1) := by rw [Nat.mul_add]; omega
    refine le_trans (Trial.send_speech _ _ _ ?_) hb
    intro u; split
    · apply Trial.send_speech; intro v; split
      · exact Nat.zero_le _
      · exact ih _ _
    · exact Nat.zero_le _

/-- For a nonconstant bounded-depth circuit over arbitrary latent worlds,
the worst-case number of *speech* bits is independent of the target error. -/
theorem minimax (h : t.Fits b d) {x y : W} (hx : t.label facts x = true)
    (hy : t.label facts y = false) (hm : 2*b*d+n ≤ m) (p : Coin) (δ : ℝ) :
    (t.problem facts).Feasible p n m δ ↔ opt (cap p) n ≤ δ :=
  (contest facts t t true).optimal (x := x) (y := y) hx hy (root_sound facts p t)
    ((Nat.add_le_add_right (h.speech facts true) _).trans hm) δ

end Tree
end Debate
