import Pure.UniversalPrior.LowerArithmetic
import Pure.UniversalPrior.HiddenSignal
import Pure.UniversalPrior.HiddenLadderGraph

/-! Uniform hardness already for rational entries, a fixed initial state
and upward nearest-neighbor transitions with a positive zero loop. -/
namespace UniversalPrior.Hidden
open Primrec Finset
open scoped Classical

structure NamedRational {n : ℕ} (c : ℕ → Chain (Fin (n+1))) : Prop where
  init : Lower (fun z : ℕ × Fin (n+1) => (c z.1).initial z.2)
  step : Lower (fun z : ℕ × Fin (n+1) × Bool × Fin (n+1) => (c z.1).step z.2.1 z.2.2.1 z.2.2.2)
  single : ∀ x, ∃ t, Access (c x) t ∧ ∀ s, Access (c x) s → Reach (c x) s t
  init_rat : ∀ x i, Quoted ((c x).initial i)
  step_rat : ∀ x i b j, Quoted ((c x).step i b j)

abbrev Family (n : ℕ → ℕ) := ∀ x, Chain (Fin (n x+1))

structure Tables {n : ℕ → ℕ} (c : Family n) where
  initial : ℕ × ℕ → ℝ
  step : ℕ × ℕ × Bool × ℕ → ℝ
  init_lower : Lower initial
  step_lower : Lower step
  init_eq : ∀ x i, initial (x,i.val) = (c x).initial i
  step_eq : ∀ x i b j, step (x,i.val,b,j.val) = (c x).step i b j

private theorem low_const {X : Type} [Primcodable X] {a : ℝ} (q : Quoted a) : Lower (fun _ : X => a) := by
  obtain ⟨v,rfl⟩ := q
  exact ⟨_,const v,fun _ _ => le_rfl,fun _ _ h => ⟨0,h⟩⟩

theorem variable_ladder (n : ℕ → ℕ) (P : ℕ → ℕ → Prop) (he : REPred (fun z : ℕ × ℕ => P z.1 z.2))
    (cut : ∀ x, ¬P x (2*n x+1)) : ∃ c : Family n, Nonempty (Tables c) ∧
      (∀ x i, Quoted ((c x).initial i)) ∧ (∀ x i e j, Quoted ((c x).step i e j)) ∧
      ∀ x, Ladder (P x) (c x) := by
  obtain ⟨f,hf,hu,hs⟩ := signal he
  let T := ℕ × Bool × ℕ
  let a (x i : ℕ) := f (x,2*i)
  let b (x i : ℕ) := f (x,2*i+1)
  let d (x i : ℕ) := (1/2-a x i)+(1/2-b x i)
  let init (i : ℕ) : ℝ := if 0 = i then 1 else 0
  let step (x i : ℕ) (e : Bool) (j : ℕ) :=
    (if i = j then (if e = true then a x i else d x i) else 0) +
    (if e = false ∧ j = i+1 then b x i else 0)
  have q0 : Quoted 0 := ⟨(0,0),by simp [val]⟩
  have q1 : Quoted 1 := ⟨(1,0),by simp [val]⟩
  have init_l : Lower init := by
    convert (Lower.branch (Primrec.eq.comp (const (0:ℕ)) (Primrec.id (α := ℕ)))
      (low_const q1) (low_const q0)) using 1
    funext i; by_cases e : 0 = i <;> simp [init,e]
  have em : Primrec (fun z : ℕ × T => (z.1,2*z.2.1)) := fst.pair (nat_mul.comp (const 2) (fst.comp snd))
  have om : Primrec (fun z : ℕ × T => (z.1,2*z.2.1+1)) := fst.pair (succ.comp (snd.comp em))
  have step_l : Lower (fun z : ℕ × T => step z.1 z.2.1 z.2.2.1 z.2.2.2) := by
    have eq : PrimrecPred (fun z : ℕ × T => z.2.1 = z.2.2.2) := Primrec.eq.comp (fst.comp snd) (snd.comp (snd.comp snd))
    have bit : PrimrecPred (fun z : ℕ × T => z.2.2.1 = true) := Primrec.eq.comp (fst.comp (snd.comp snd)) (const true)
    have jump : PrimrecPred (fun z : ℕ × T => z.2.2.1 = false ∧ z.2.2.2 = z.2.1+1) :=
      (Primrec.eq.comp (fst.comp (snd.comp snd)) (const false)).and
        (Primrec.eq.comp (snd.comp (snd.comp snd)) (succ.comp (fst.comp snd)))
    convert (Lower.branch eq (Lower.branch bit (hf.pull em) ((hu.pull em).add (hu.pull om))) (low_const q0)).add
      (Lower.branch jump (hf.pull om) (low_const q0)) using 1
    funext z; simp [step,d,a,b]
  have last (x) : b x (n x) = 0 := by
    obtain ⟨q,hq⟩ := (hs (x,2*n x+1)).2.2.1
    exact le_antisymm (le_of_not_gt fun e => cut x ((hs _).1.mp e)) (by unfold b; rw [hq]; exact val_nonneg _)
  have mass (x) (i : Fin (n x+1)) : (∑ e, ∑ j : Fin (n x+1), step x i.val e j.val) = 1 := by
    have next : (∑ j : Fin (n x+1), if j.val = i.val+1 then b x i.val else 0) = b x i.val := by
      by_cases hl : i.val = n x
      · simp [hl,last]
      let r : Fin (n x+1) := ⟨i.val+1,by omega⟩
      have eq (j : Fin (n x+1)) : j.val = i.val+1 ↔ j = r := ⟨fun e => Fin.ext e,fun e => congrArg Fin.val e⟩
      simp [eq]
    simp [step,sum_add_distrib,next,d,Fin.val_inj]; ring
  let c : Family n := fun x => {
    initial := fun i => init i.val, step := fun i e j => step x i.val e j.val,
    init_comp := init_l.pull (dom_finite Fin.val),
    step_comp := step_l.pull ((const x).pair (dom_finite (fun t : Fin (n x+1) × Bool × Fin (n x+1) => (t.1.val,t.2.1,t.2.2.val)))),
    init_sum := by simp [init,show ∀ i : Fin (n x+1), 0 = i.val ↔ 0 = i from fun i => ⟨fun h => Fin.ext h,by rintro rfl; rfl⟩],
    sum := mass x }
  have dp (x i) : 0 < d x i := by unfold d a b; linarith [(hs (x,2*i)).2.1,(hs (x,2*i+1)).2.1]
  refine ⟨c,⟨⟨_,_,init_l.pull snd,step_l,fun _ _ => rfl,fun _ _ _ _ => rfl⟩⟩,?_,?_,?_⟩
  · intro x i; change Quoted (init i.val); unfold init; split; exact q1; exact q0
  · intro x i e j; change Quoted (step x i.val e j.val)
    unfold step; apply Quoted.add
    · split
      · split
        · exact (hs (x,2*i.val)).2.2.1
        · exact ((hs (x,2*i.val)).2.2.2).add ((hs (x,2*i.val+1)).2.2.2)
      · exact q0
    · split; exact (hs (x,2*i.val+1)).2.2.1; exact q0
  intro x; refine ⟨?_,?_,?_⟩
  · intro i; change 0 < init i.val ↔ _; by_cases e : i = 0 <;> simp [init,eq_comm,e]
  · intro i j; by_cases e : i = j <;> simp [c,step,Fin.val_inj,e,a,(hs _).1]
  · intro i j; by_cases e : i = j
    · subst j; simp [c,step,dp]
    · by_cases l : j.val = i.val+1 <;> simp [c,step,Fin.val_inj,e,l,b,(hs _).1]

theorem ladder (n : ℕ) (P : ℕ → ℕ → Prop) (he : REPred (fun z : ℕ × ℕ => P z.1 z.2))
    (cut : ∀ x, ¬P x (2*n+1)) :
    ∃ c : ℕ → Chain (Fin (n+1)), NamedRational c ∧ ∀ x, Ladder (P x) (c x) := by
  obtain ⟨c,⟨t⟩,hi,hj,h⟩ := variable_ladder (fun _ => n) P he cut
  refine ⟨c,⟨?_,?_,fun x => (h x).single,hi,hj⟩,h⟩
  · simp_rw [← t.init_eq]; exact t.init_lower.pull (fst.pair ((dom_finite Fin.val).comp snd))
  · simp_rw [← t.step_eq]; exact t.step_lower.pull (fst.pair ((dom_finite
      (fun t : Fin (n+1) × Bool × Fin (n+1) => (t.1.val,t.2.1,t.2.2.val))).comp snd))

theorem realize {n : ℕ} {A : ℕ → Prop} (h : Level (2*n+1) A) :
    ∃ c : ℕ → Chain (Fin (n+1)), NamedRational c ∧ ∀ x, Branch (c x) ↔ A x := by
  obtain ⟨P,he,hm,hc,eq⟩ := h
  obtain ⟨c,hn,hl⟩ := ladder n P he hc
  exact ⟨c,hn,fun x => ((hl x).branch (hm x) (hc x)).trans (eq x).symm⟩

theorem sharp (n : ℕ) : ∃ c : ℕ → Chain (Fin (n+1)), NamedRational c ∧
    ¬Level (2*n) (fun x => Branch (c x)) := by
  obtain ⟨A,h,hn⟩ := strict_level (2*n)
  obtain ⟨c,hc,e⟩ := realize h
  exact ⟨c,hc,by rwa [show (fun x => Branch (c x)) = A by exact funext fun x => propext (e x)]⟩

#print axioms realize
#print axioms sharp
end UniversalPrior.Hidden
