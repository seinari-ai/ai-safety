import Pure.ControlledBandit

/-! Reverse comparison: simulate any finite randomized coin test on one
trajectory by randomizing the next bit at each step. The continuation may
depend on the entire observed transcript, not just the extracted bits. -/
namespace Controlled
open Coin
noncomputable section
variable {A B C D S U : Type} [Fintype S] [Fintype U] {k j : ℕ}

namespace Experiment

def bind (e : Experiment A B k) (f : Test A B k → Experiment C D j) : Experiment C D j where
  avg := e.avg.comp (LinearMap.pi fun t => (f t).avg)
  pos _ h := e.pos _ fun t => (f t).pos _ h
  total := by
    change e.avg (fun t => (f t).avg 1) = 1
    simp only [Experiment.total]; exact e.total

def randomize {x : ℝ} (l : 0 ≤ x) (r : x ≤ 1) (a b : Experiment A B k) : Experiment A B k where
  avg := x • a.avg + (1-x) • b.avg
  pos f h := add_nonneg (mul_nonneg l (a.pos f h)) (mul_nonneg (sub_nonneg.mpr r) (b.pos f h))
  total := by simp [Experiment.total]

def observe (a : A) (l r : Experiment A Bool k) : Experiment A Bool (k+1) :=
  l.bind fun t => r.bind fun f => (Test.ask a fun b => if b then t else f).pure

theorem avg_const (e : Experiment A B k) (x : ℝ) : e.avg (fun _ => x) = x := by
  rw [show (fun _ : Test A B k => x) = x • (1 : Test A B k → ℝ) by ext; simp]
  simp [Experiment.total]

end Experiment

namespace Machine
open Experiment
variable (P : Machine A Bool S) (Q : Machine A Bool U)

def mass (e : Experiment A Bool k) (u : List (A × Bool)) := e.avg (fun t => P.accept t u)

theorem mass_observe (a : A) (l r : Experiment A Bool k) (u) :
    P.mass (observe a l r) u = P.mass l (u++[(a,true)]) + P.mass r (u++[(a,false)]) := by
  change l.avg (fun t => r.avg (fun f => P.accept (.ask a (fun b => if b then t else f)) u)) = _
  simp only [accept,Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
  have add {E : Experiment A Bool k} (f g : Test A Bool k → ℝ) :
      E.avg (fun t => f t + g t) = E.avg f + E.avg g := map_add _ _ _
  simp_rw [add,avg_const]; rfl

theorem mass_randomize {p : ℝ} (l : 0 ≤ p) (r : p ≤ 1) (e f : Experiment A Bool k) (u) :
    P.mass (randomize l r e f) u = mix p (P.mass e u) (P.mass f u) := rfl

/-- Probability of the event reported by a test of iid Bernoulli draws. -/
abbrev coined (p : ℝ) {k : ℕ} : Test Unit Bool k → ℝ := Bandit.win (fun _ => p)
abbrev tosses (p : ℝ) {k : ℕ} : Test Unit Bool k → ℝ := Bandit.time (fun _ => p)

def elapsed (e : Experiment A Bool k) (u : List (A × Bool)) := e.avg (fun t => P.duration t u)

theorem elapsed_observe (a : A) (l r : Experiment A Bool k) (u) :
    P.elapsed (observe a l r) u = 1 + mix (P.chance u a)
      (P.elapsed l (u++[(a,true)])) (P.elapsed r (u++[(a,false)])) := by
  change l.avg (fun t => r.avg (fun f => P.duration (.ask a (fun b => if b then t else f)) u)) = _
  have add {E : Experiment A Bool k} (f g : Test A Bool k → ℝ) :
      E.avg (fun t => f t + g t) = E.avg f + E.avg g := map_add _ _ _
  have mul {E : Experiment A Bool k} (x : ℝ) (f : Test A Bool k → ℝ) :
      E.avg (fun t => x * f t) = x * E.avg f := map_smul E.avg x f
  simp only [duration,if_true,Bool.false_eq_true,if_false,mix]
  simp_rw [add,mul,avg_const]; rfl

theorem elapsed_randomize {p : ℝ} (l : 0 ≤ p) (r : p ≤ 1) (e f : Experiment A Bool k) (u) :
    P.elapsed (randomize l r e f) u = mix p (P.elapsed e u) (P.elapsed f u) := rfl

def Extracts (u : List (A × Bool)) (p q : ℝ) := ∀ v, u <+: v →
  ∃ (a : A) (x y : ℝ), 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
    mix (P.chance v a) x y = p ∧ mix (Q.chance v a) x y = q

private theorem combine (a : A) (u) {p x y : ℝ} (h : mix (P.chance u a) x y = p)
    {l r i j : ℝ} (hl : l = P.law (u++[(a,true)]) * mix x i j)
    (hr : r = P.law (u++[(a,false)]) * mix y i j) : l+r = P.law u * mix p i j := by
  have e := P.law_step u a; rw [Fintype.sum_bool] at e
  have s : P.law u * P.chance u a = P.law (u++[(a,true)]) := by
    by_cases he : P.law u = 0
    · rw [he,zero_mul]; exact le_antisymm (P.law_nonneg _) ((P.law_le _ _).trans_eq he)
    · unfold chance; field_simp
  rw [hl,hr,← h]; unfold mix; rw [show P.law (u++[(a,false)]) = P.law u - P.law (u++[(a,true)]) by linarith]
  rw [← s]; ring

variable {P Q} {u : List (A × Bool)} {p q : ℝ}

/-- The chosen action must keep both successor histories inside the good
set. Histories created by actions outside the policy need no certificate. -/
def CanExtract (P : Machine A Bool S) (Q : Machine A Bool U) (G : List (A × Bool) → Prop) (p q : ℝ) :=
  ∀ v, G v → ∃ (a : A) (x y : ℝ), 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
    mix (P.chance v a) x y = p ∧ mix (Q.chance v a) x y = q ∧ ∀ b, G (v++[(a,b)])

theorem CanExtract.timed {G : List (A × Bool) → Prop} (g : P.CanExtract Q G p q)
    (hu : G u) (t : Test Unit Bool k) :
    ∃ e : Experiment A Bool k, P.mass e u = P.law u * coined p t ∧ Q.mass e u = Q.law u * coined q t ∧
      P.elapsed e u = tosses p t ∧ Q.elapsed e u = tosses q t := by
  induction t generalizing u with
  | stop y =>
    refine ⟨(Test.stop y).pure,?_⟩
    change P.accept (.stop y) u = _ ∧ Q.accept (.stop y) u = _ ∧ (0:ℝ) = _ ∧ (0:ℝ) = _
    cases y <;> simp [accept,coined,tosses,Bandit.win,Bandit.time]
  | @ask k _ f ih =>
    obtain ⟨a,x,y,l,r,l',r',hp,hq,ext⟩ := g u hu
    choose L hL using fun b => ih true (ext b)
    choose R hR using fun b => ih false (ext b)
    refine ⟨observe a (randomize l r (L true) (R true)) (randomize l' r' (L false) (R false)),?_,?_,?_,?_⟩
    · rw [mass_observe,coined,Bandit.win]; apply P.combine a u hp
      · rw [mass_randomize,(hL true).1,(hR true).1]; unfold mix; ring
      · rw [mass_randomize,(hL false).1,(hR false).1]; unfold mix; ring
    · rw [mass_observe,coined,Bandit.win]; apply Q.combine a u hq
      · rw [mass_randomize,(hL true).2.1,(hR true).2.1]; unfold mix; ring
      · rw [mass_randomize,(hL false).2.1,(hR false).2.1]; unfold mix; ring
    · rw [elapsed_observe,elapsed_randomize,elapsed_randomize,(hL true).2.2.1,(hR true).2.2.1,
        (hL false).2.2.1,(hR false).2.2.1]
      unfold tosses; rw [Bandit.time,← hp]
      unfold mix; ring
    · rw [elapsed_observe,elapsed_randomize,elapsed_randomize,(hL true).2.2.2,(hR true).2.2.2,
        (hL false).2.2.2,(hR false).2.2.2]
      unfold tosses; rw [Bandit.time,← hq]
      unfold mix; ring

theorem Extracts.timed (g : P.Extracts Q u p q) (t : Test Unit Bool k) :
    ∃ e : Experiment A Bool k, P.mass e u = P.law u * coined p t ∧ Q.mass e u = Q.law u * coined q t ∧
      P.elapsed e u = tosses p t ∧ Q.elapsed e u = tosses q t := by
  apply CanExtract.timed (G := fun v => u <+: v) _ (List.prefix_refl _)
  intro v hv
  obtain ⟨a,x,y,l,r,l',r',hp,hq⟩ := g v hv
  exact ⟨a,x,y,l,r,l',r',hp,hq,fun _ => hv.trans (List.prefix_append _ _)⟩

theorem Extracts.pure (g : P.Extracts Q u p q) (t : Test Unit Bool k) :
    ∃ e : Experiment A Bool k, P.mass e u = P.law u * coined p t ∧ Q.mass e u = Q.law u * coined q t := by
  obtain ⟨e,h,i,_⟩ := g.timed t
  exact ⟨e,h,i⟩

theorem Extracts.randomized (g : P.Extracts Q u p q) (e : Experiment Unit Bool k) :
    ∃ f : Experiment A Bool k,
      P.mass f u = P.law u * e.avg (coined p) ∧ Q.mass f u = Q.law u * e.avg (coined q) := by
  choose f hf using fun t : Test Unit Bool k => g.pure t
  refine ⟨e.bind f,?_,?_⟩
  · change e.avg (fun t => P.mass (f t) u) = _
    simp_rw [fun t => (hf t).1]; exact map_smul e.avg (P.law u) (coined p)
  · change e.avg (fun t => Q.mass (f t) u) = _
    simp_rw [fun t => (hf t).2]; exact map_smul e.avg (Q.law u) (coined q)

#print axioms Extracts.randomized
end Machine
end
end Controlled
