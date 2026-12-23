import Debate.Gate

/-!
# Access-constrained protocols

A controller may branch and stop at any time. Each charged check must name
a real question and an orientation, common to *all* latent worlds. Free
speech loses its guarantee on the side arguing the false answer. Random
public draws have the same law in every world. The syntax has no other reads.
-/
noncomputable section
namespace Debate
open Arena Block

structure Dispute (W Q : Type) where
  root : W → Bool
  answer : W → Q → Option Bool

namespace Dispute
variable {W Q : Type} (D : Dispute W Q)

def oriented (q : Q) (sign : Bool) (w : W) := (D.answer w q).map (· == sign)

def law (p : Coin) (q : Q) (sign : Bool) (w : W) := observed p (D.oriented q sign w)

def Apart (x y : W) := ∃ q, Probe.differs (D.answer x q) (D.answer y q) = true

def Separated := ∀ x y, D.root x = true → D.root y = false → D.Apart x y

/-- Every `k` is a worst-path upper bound on paid checks. Repeated questions,
adaptive challenges and arbitrary changes of speaker are admissible. -/
inductive Access (p : Coin) : ℕ → Block W → Prop where
  | stop {k} : Access p k .exit
  | pick {k l r} : Access p k l → Access p k r → Access p k (.choose l r)
  | say {k l r} (z : Bool) (f : W → Bool) :
      Access p k l → Access p k r → Access p k (speak D.root z f l r)
  | draw {k l r} (c : Coin) : Access p k l → Access p k r → Access p k (.read (fun _ => Band.fixed c) l r)
  | inspect {k l r} (q : Q) (sign : Bool) :
      Access p k l → Access p k r → Access p (k+1) (.read (D.law p q sign) l r)

variable {D} {p : Coin} {x y : W} {n : ℕ} {T : Block W}

lemma Access.limited (h : D.Access p n T) (hx : D.root x = true) (hy : D.root y = false) :
    Limited x y (cap p) n (T.thenPlay (Arena.decide D.root)) := by
  induction h with
  | stop => exact Limited.decision hx hy
  | pick _ _ ih jh => exact .coin ih jh
  | say z f _ _ ih jh => exact Limited.speech hx hy z f ih jh
  | draw c _ _ ih jh => exact .publicBit ⟨_,(Band.fixed c).low,(Band.fixed c).low⟩ ih jh
  | inspect q s _ _ ih jh => exact .check (Simulates.observation p _ _) ih jh

lemma no_signal (p : Coin) (a b : Option Bool) (hp : p.val ≤ 1/2) :
    Common (observed p a) (observed p b) := by
  have ha (c : Option Bool) : (1/2:ℝ) ∈ (observed p c).allows := by
    rcases c with _ | (_|_)
    · exact ⟨by change (0:ℝ) ≤ 1/2; norm_num,by change (1/2:ℝ) ≤ 1; norm_num⟩
    · exact ⟨by change (0:ℝ) ≤ 1/2; norm_num,by change 1/2 ≤ 1-p.val; linarith⟩
    · exact ⟨hp,by change (1/2:ℝ) ≤ 1; norm_num⟩
  exact ⟨_,ha a,ha b⟩

lemma oriented_differs (D : Dispute W Q) (x y : W) (q : Q) (s : Bool) :
    Probe.differs (D.oriented q s x) (D.oriented q s y) = Probe.differs (D.answer x q) (D.answer y q) := by
  unfold oriented
  rcases D.answer x q with _|(_|_) <;> rcases D.answer y q with _|(_|_) <;> cases s <;> rfl

/-- If two opposing explanations cannot be distinguished jointly reliably,
every legal public game, regardless of length, admits a transcript collision. -/
theorem Access.collision (h : D.Access p n T) (hx : D.root x = true) (hy : D.root y = false)
    (bad : p.val ≤ 1/2 ∨ ¬ D.Apart x y) : T.fog x y = 1 := by
  induction h with
  | stop => rfl
  | pick _ _ ih jh => rw [fog,ih,jh,min_self]
  | say z f _ _ ih jh =>
    rw [speak,fog,ih,jh,hx,hy]
    cases z <;> simp [Probe.free_left,Probe.free_right]
  | draw c _ _ ih jh => rw [fog,ih,jh,Probe.self]
  | inspect q s _ _ ih jh =>
    have hc : Common (D.law p q s x) (D.law p q s y) := by
      rcases bad with hp|he
      · exact no_signal p _ _ hp
      · apply common_observed
        rw [oriented_differs]; exact fun hh => he ⟨q,hh⟩
    obtain ⟨u,hu,hv⟩ := hc
    rw [fog,ih,jh,Band.overlap_common hu hv]

/-- Full binary service frontier, with an actual deceptive opponent witness. -/
theorem Access.strict (h : D.Access p n T) (hx : D.root x = true) (hy : D.root y = false)
    (bad : p.val ≤ 1/2 ∨ ¬ D.Apart x y) {α : ℝ} (ha : α < 1/2)
    (s : Plan (T.thenPlay (Arena.decide D.root))) (hs : ∀ u : Play x _, loss x s u ≤ α) :
    ∃ v : Play y _, 1/2 < loss y s v ∧ 1-α ≤ loss y s v :=
  T.strict_defeat hx hy (h.collision hx hy bad) s ha hs

/-- At fixed budget arbitrary layouts, questions and public strategies are
quantified over. The `turns` constraint is simultaneous with the check cap. -/
def Feasible (D : Dispute W Q) (p : Coin) (n m : ℕ) (δ : ℝ) : Prop :=
  ∃ T : Block W, D.Access p n T ∧ T.turns ≤ m ∧
    (T.thenPlay (Arena.decide D.root)).Meets (fun _ => δ)

lemma Feasible.lower {m : ℕ} {δ : ℝ} (h : D.Feasible p n m δ) (hx : D.root x = true)
    (hy : D.root y = false) : opt (cap p) n ≤ δ := by
  obtain ⟨T,ha,_,hs⟩ := h
  exact (ha.limited hx hy).minimax (cap p).2 hs

lemma Feasible.separated {m : ℕ} {δ : ℝ} (h : D.Feasible p n m δ) (hd : δ < 1/2)
    (hx : D.root x = true) (hy : D.root y = false) : 1/2 < p.val ∧ D.Apart x y := by
  obtain ⟨T,ha,_,hs⟩ := h
  by_contra! he
  have bad : p.val ≤ 1/2 ∨ ¬ D.Apart x y := or_iff_not_imp_left.mpr fun hp => he (not_le.mp hp)
  obtain ⟨s,hs⟩ := hs
  obtain ⟨v,hv,_⟩ := ha.strict hx hy bad hd s (hs x)
  exact (not_lt.mpr (hs y v)) (hd.trans hv)

/-- A one-check tree can be checked for access independently of its soundness. -/
inductive Legal (D : Dispute W Q) : Trial W → Prop where
  | report (b : Bool) : Legal D (.report b)
  | inspect (q : Q) (s : Bool) : Legal D (.inspect (D.oriented q s))
  | say {l r} (z : Bool) (f : W → Bool) : Legal D l → Legal D r → Legal D (.say z f l r)
  | draw {l r} (c : Coin) : Legal D l → Legal D r → Legal D (.draw c l r)

lemma Legal.send {k : ℕ} (z : Bool) (f : W → Word k) (g : Word k → Trial W)
    (h : ∀ u, D.Legal (g u)) : D.Legal (Trial.send z f g) := by
  induction k with
  | zero => exact h _
  | succ k ih => exact .say _ _ (ih _ _ (fun _ => h _)) (ih _ _ (fun _ => h _))

end Dispute

namespace Trial
variable {W Q : Type} (truth : W → Bool) (p : Coin)

def block : Trial W → Block W
  | .report _ => .exit
  | .inspect f => .query (fun w => observed p (f w))
  | .say z f l r => .speak truth z f l.block r.block
  | .draw c l r => .read (fun _ => Band.fixed c) l.block r.block

lemma block_turns (t : Trial W) : (t.block truth p).turns = t.turns := by
  induction t <;> simp_all [block,Block.speak,Block.query,Block.turns,turns]

lemma block_play (t : Trial W) (g : Arena W) : (t.block truth p).thenPlay g = t.run truth p g g := by
  induction t <;> simp_all [block,Block.query,Block.speak_eq,Block.thenPlay,run]

lemma play_series (t : Trial W) (n i : ℕ) :
    (series (fun _ => t.block truth p) i n).thenPlay (Arena.decide truth) = t.panel truth p n := by
  induction n generalizing i with
  | zero => rfl
  | succ _ ih => rw [series,play_link,ih,block_play,panel]

end Trial

namespace Dispute
variable {W Q : Type} {D : Dispute W Q} {p : Coin} {t : Trial W} {n : ℕ}

lemma Legal.link (h : D.Legal t) {B : Block W} (hb : D.Access p n B) :
    D.Access p (n+1) ((t.block D.root p).link B) := by
  have pad {k T} (ht : D.Access p k T) : D.Access p (k+1) T := by
    induction ht with
    | stop => exact .stop
    | pick _ _ ih jh => exact .pick ih jh
    | say z f _ _ ih jh => exact .say z f ih jh
    | draw c _ _ ih jh => exact .draw c ih jh
    | inspect q s _ _ ih jh => exact .inspect q s ih jh
  induction h with
  | report => exact pad hb
  | inspect q s => exact .inspect q s hb hb
  | say z f _ _ ih jh => exact .say z f ih jh
  | draw c _ _ ih jh => exact .draw c ih jh

lemma Legal.series_access (h : D.Legal t) (p : Coin) (n i : ℕ) :
    D.Access p n (series (fun _ => t.block D.root p) i n) := by
  induction n generalizing i with
  | zero => exact .stop
  | succ _ ih => exact h.link (ih _)

lemma Legal.realize (h : D.Legal t) {δ : ℝ} {m : ℕ} (hm : n*t.turns ≤ m)
    (hs : (t.panel D.root p n).Meets (fun _ => δ)) : D.Feasible p n m δ := by
  refine ⟨_,h.series_access p n 0,?_,?_⟩
  · simpa [turns_series,Trial.block_turns] using hm
  · rwa [Trial.play_series]

end Dispute
end Debate
