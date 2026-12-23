import Capacity.Game

/-!
# Finite attacks suffice, even for infinite view alphabets

Within a deadline, risk depends on a finite set of Red decisions. It is
separately affine in each of them: the index records time, so a decision
cannot be queried again later on the same path. Purify one entire
information set at a time, including every hidden branch sharing it.
-/
noncomputable section
namespace Capacity

open scoped Classical
open Function Finset

namespace AuditTree
variable {I A : Type} {clock : I → ℕ} {n : ℕ}

abbrev Tape (I A : Type) := I → Law A
abbrev Book (I A : Type) := List (I × A)

def read (z : A) : Book I A → I → A
  | [], _ => z
  | (j,a) :: b, i => if i = j then a else read z b i

/-- Affinity belongs to the attacker. Repeated defender rows may have high degree. -/
structure Form (clock : I → ℕ) (n : ℕ) (F : Tape I A → ℝ) : Prop where
  finite : ∃ s : Finset I, (∀ i ∈ s, clock i < n) ∧
    ∀ f g : Tape I A, (∀ i ∈ s, f i = g i) → F f = F g
  split : ∀ (i : I) (f : Tape I A) (p : Coin) (l r : Law A),
    F (update f i (.split p l r)) = p.avg (F (update f i l)) (F (update f i r))

namespace Form
variable {F H : Tape I A → ℝ}

theorem const (x : ℝ) : Form clock n (fun _ : Tape I A => x) :=
  ⟨⟨∅,by simp⟩,by simp⟩

theorem combine (h : Form clock n F) (h' : Form clock n H) (a b : ℝ) :
    Form clock n (fun f => a*F f + b*H f) := by
  obtain ⟨s,hs,es⟩ := h.finite; obtain ⟨t,ht,et⟩ := h'.finite
  refine ⟨⟨s ∪ t,?_,?_⟩,?_⟩
  · intro i hi; exact (mem_union.mp hi).elim (hs i) (ht i)
  · intro f g e
    rw [es f g (fun i hi => e i (mem_union_left _ hi)),et f g (fun i hi => e i (mem_union_right _ hi))]
  · intro i f p l r; rw [h.split,h'.split]; unfold Coin.avg; ring

theorem sum {B : Type} (s : Finset B) (w : B → ℝ) (k : B → Tape I A → ℝ)
    (h : ∀ b, Form clock n (k b)) : Form clock n (fun f => ∑ b ∈ s, w b * k b f) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact const _
  | @insert b s hb ih =>
    simp only [sum_insert hb]; simpa only [one_mul] using (h b).combine ih (w b) 1

theorem mean {B : Type} (l : Law B) (k : B → Tape I A → ℝ) (h : ∀ b, Form clock n (k b)) :
    Form clock n (fun f => l.mean fun b => k b f) := by
  induction l with
  | atom b => exact h b
  | split p l r hl hr => exact hl.combine hr p.val (1-p.val)

theorem step (h : Form clock n F) (i : I) (hi : clock i = n) (f : Tape I A) (a : Law A) :
    F (update f i a) = F f := by
  obtain ⟨s,hs,es⟩ := h.finite
  apply es; intro j hj; exact update_of_ne (by have := hs j hj; grind) _ _

theorem ask [Fintype A] (i : I) (hi : clock i = n) (k : A → Tape I A → ℝ)
    (h : ∀ a, Form clock n (k a)) : Form clock (n+1) (fun f => (f i).mean fun a => k a f) := by
  constructor
  · choose s hs es using fun a => (h a).finite
    refine ⟨insert i (univ.biUnion s),?_,?_⟩
    · intro j hj; rcases mem_insert.mp hj with rfl|hj
      · omega
      · obtain ⟨a,_,ha⟩ := mem_biUnion.mp hj; exact Nat.lt_succ_of_lt (hs a j ha)
    · intro f g he; rw [he i (mem_insert_self _ _)]
      congr 1; funext a; exact es a f g (fun j hj => he j (mem_insert_of_mem (mem_biUnion.mpr ⟨a,mem_univ _,hj⟩)))
  · intro j f p l r
    by_cases e : i = j
    · subst j; simp only [update_self,Law.mean,fun a => (h a).step i hi]
    · simp only [update_of_ne e]
      exact (mean (f i) k h).split j f p l r

theorem fixOne (h : Form clock n F) (f : Tape I A) (i : I) (l : Law A) :
    ∃ a : A, F (update f i l) ≤ F (update f i (.atom a)) := by
  induction l with
  | atom a => exact ⟨a,le_rfl⟩
  | split p l r hl hr =>
    obtain ⟨a,ha⟩ := hl; obtain ⟨b,hb⟩ := hr
    rw [h.split]
    rcases le_total (F (update f i (.atom a))) (F (update f i (.atom b))) with h'|h'
    · exact ⟨b,p.le (ha.trans h') hb⟩
    · exact ⟨a,p.le ha (hb.trans h')⟩

theorem purify (h : Form clock n F) (f : Tape I A) (z : A) :
    ∃ b : Book I A, F f ≤ F (fun i => .atom (read z b i)) := by
  obtain ⟨s,_,es⟩ := h.finite
  have aux (t : Finset I) : ∃ (g : Tape I A) (b : Book I A),
      F f ≤ F g ∧ ∀ i ∈ t, g i = .atom (read z b i) := by
    induction t using Finset.induction_on with
    | empty => exact ⟨f,[],le_rfl,by simp⟩
    | @insert i t hi ih =>
      obtain ⟨g,b,hg,hb⟩ := ih
      obtain ⟨a,ha⟩ := h.fixOne g i (g i)
      rw [update_eq_self] at ha
      refine ⟨update g i (.atom a),(i,a)::b,hg.trans ha,?_⟩
      intro j hj; rcases mem_insert.mp hj with rfl|hj
      · simp [read]
      · have hn : j ≠ i := by rintro rfl; contradiction
        simp [read,hn,hb j hj]
  obtain ⟨g,b,hg,hb⟩ := aux s
  exact ⟨b,hg.trans_eq (es g _ hb)⟩

end Form
end AuditTree

namespace ConcreteOversightGame
open AuditTree
variable (G : ConcreteOversightGame)

/-- Time remaining, previous views and current view, all known to a fixed-deadline attack. -/
abbrev Key := ℕ × List G.View × G.View
abbrev Orders := Tape G.Key (Option G.Method)
abbrev Docket := Book G.Key (Option G.Method)

def orders (f : G.Orders) : ℕ → List G.Rule
  | 0 => []
  | n+1 => (fun h v => f (n,h,v)) :: orders f n

def instructions (b : G.Docket) (n : ℕ) := G.orders (fun i => .atom (read none b i)) n

variable {G} (π : G.Protocol)

theorem encode (rs : List G.Rule) : ∃ f : G.Orders, G.orders f rs.length = rs := by
  refine ⟨fun i => rs.reverse.getD i.1 (fun _ _ => .atom none) i.2.1 i.2.2,?_⟩
  have aux (f : G.Orders) (n : ℕ) : G.orders f n =
      ((List.range n).map fun i h v => f (i,h,v)).reverse := by
    induction n with
    | zero => rfl
    | succ n ih => simp [orders,ih,List.range_succ]
  rw [aux,← List.reverse_inj,List.reverse_reverse]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂; simp [List.getD,List.getElem?_eq_getElem h₂]

theorem risk_form (n : ℕ) (h : G.Hist) (m : G.M) :
    Form Prod.fst n (fun f : G.Orders => risk π (G.orders f n) h m) := by
  induction n generalizing h m with
  | zero => exact Form.const 0
  | succ n ih =>
    simp only [orders,risk_cons]
    apply Form.mean (G.signal h); intro o
    apply Form.sum univ (fun a => π.prob ((o,m),a)); rintro ⟨d,j⟩
    apply Form.mean (G.leak h o d); intro z
    apply Form.ask (n,G.observed h,G.watch h o d z) rfl
    rintro (_|u)
    · exact (ih ((o,d,z,true)::h) j).combine (ih ((o,d,z,false)::h) j) _ _
    · exact Form.const _

theorem derandomize (rs : List G.Rule) : ∃ b : G.Docket,
    risk π rs [] G.start ≤ risk π (G.instructions b rs.length) [] G.start := by
  obtain ⟨f,hf⟩ := encode rs
  obtain ⟨b,hb⟩ := (risk_form π rs.length [] G.start).purify f none
  rw [hf] at hb; exact ⟨b,hb⟩

theorem finite_iff (δ : ℝ) : Safe π δ ↔ ∀ n b, risk π (G.instructions b n) [] G.start ≤ δ := by
  rw [safe_iff]; refine ⟨fun h _ _ => h _,fun h rs => ?_⟩
  obtain ⟨b,hb⟩ := derandomize π rs
  exact hb.trans (h _ _)

end ConcreteOversightGame
end Capacity
