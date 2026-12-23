import Reflection.Bridge
import Reflection.Feedback

/-! A strict two-trial comparison. Change just the child's reserve to make
every proof pass, or relax just the mandatory half of the payout program. -/
noncomputable section
namespace Reflection.Delegation.Bridge.Example
open Market
open Switch.Frontier (quarter three)
inductive Name | root | child | bad | good deriving DecidableEq
open Name

def records (b : ℕ) : Delegation.Table Name 7
  | root => ⟨1,1,fun _ => child,fun _ => [child]⟩
  | child => ⟨1,b,fun j => if j then good else bad,fun j => if j then [good] else [bad]⟩
  | bad => ⟨1,1,fun _ => bad,fun _ => [bad]⟩
  | good => ⟨3,3,fun _ => good,fun _ => [good]⟩

theorem selection : check (records 2) (child,false) = false ∧
    check (records 2) (child,true) = true ∧ (∀ e, check (records 1) e = true) ∧
    run (records 2) (check (records 2)) root [true,true] = good ∧
    run (records 2) (fun _ => true) root [true,true] = bad := by
  refine ⟨by decide,by decide,?_,by decide,by decide⟩
  rintro ⟨s,j⟩; cases s <;> cases j <;> decide

abbrev Edge := Name × Bool
abbrev Payoffs := Code Name Edge Empty
abbrev rates : Oracle Edge := fun _ => three
abbrev world : Oracle (Edge ⊕ Empty) := fun _ => three
def env : Background Name Edge Empty := fun _ b => nomatch b

def probe : Name → Edge
  | root => (root,true)
  | child => (root,false)
  | bad => (child,false)
  | good => (child,true)

def bias : Name → Prob
  | root => 1
  | child => half
  | bad => quarter
  | good => three

abbrev fixed : Payoffs := source probe bias

/-- Keep the same residual funding rule; allow any first branch instead of
compulsory negation. In particular the original family is included. -/
def Flexible (P : Payoffs) := ∃ (c : Name → Prob) (f : Payoffs),
  (∀ s, 2 * (pay (records 2) s : ℝ) ≤ c s) ∧ P = fun s => .toss half (f s) (.coin (c s))

def flat : Payoffs := fun s =>
  .toss half (.coin (match s with | good => 0 | bad => 1 | _ => three)) (.coin (bias s))

lemma funded (b : ℕ) (s : Name) : 2 * (pay (records b) s : ℝ) ≤ bias s := by
  cases s <;> norm_num [pay,records,bias,quarter,half,three]

lemma fits (b : ℕ) : (market (records b)).Fits env rates fixed world ∧
    (market (records b)).Fits env rates flat world := by
  constructor <;> refine ⟨fun _ => rfl,?_,fun b => nomatch b⟩ <;>
    rintro ⟨s,j⟩ <;> rw [honest_iff] <;> cases s <;> cases j <;>
    norm_num [loss,market,dest,records,debit,credit,margin,fixed,value,world,
      flat,val,Program.run,source,Program.run_liar,mix,bias,half,quarter,three]

def results (b : ℕ) (R : Payoffs → Prop) : Set ℝ :=
  {z | ∃ P x, R P ∧ (market (records b)).Fits env rates P x ∧
    (execute (records b) root 2).regret P x = z}

variable {b : ℕ} {P : Payoffs} {x : Oracle (Edge ⊕ Empty)}

lemma trials (h : (market (records b)).Fits env rates P x) (hb : b = 2 ∨ b = 1) :
    (execute (records b) root 2).regret P x =
      3/8 * loss P x root child + 9/16 * loss P x root (if b = 2 then good else bad) := by
  rw [Plan.regret_eq _ h]
  have eq (s) : mix three (mix three (loss P x root s) (loss P x root child))
      (mix three (loss P x root child) (loss P x root root)) =
      3/8 * loss P x root child + 9/16 * loss P x root s := by
    simp only [mix,three,loss]; ring
  rcases hb with rfl|rfl
  · exact eq good
  · exact eq bad

lemma arc (h : (market (records b)).Fits env rates P x) (s : Name) (j : Bool) :
    loss P x s (dest (records b) (s,j)) ≤ 1/4 := by
  have a := h.potential (.yes (s,j) (by norm_num [rates,three,Subtype.ext_iff]))
  norm_num [market,debit,margin,half] at a
  exact sub_le_iff_le_add.mpr a

theorem constrained (b : ℕ) (hb : b = 2 ∨ b = 1) :
    IsGreatest (results b (Family (records b) probe)) (if b = 2 then 21/128 else 39/128) := by
  refine ⟨⟨fixed,world,⟨bias,funded b,rfl⟩,(fits b).1,?_⟩,?_⟩
  · rw [trials (fits b).1 hb]
    rcases hb with rfl|rfl <;> norm_num [loss,fixed,value,world,three,bias,quarter,half]
  · rintro z ⟨P,x,hp,h,rfl⟩
    rw [trials h hb]
    have a : loss P x root child ≤ 1/4 := arc h root false
    have u := (hp.bounds h.profile root).2
    have v := (hp.bounds h.profile good).1
    have w := (hp.bounds h.profile bad).1
    norm_num [lo,hi,rates,three,pay,records] at u v w
    unfold loss at *; split <;> linarith

theorem relaxed : IsGreatest (results 2 Flexible) (48/128) := by
  refine ⟨⟨flat,world,⟨bias,(fun s => .coin (match s with | good => 0 | bad => 1 | _ => three)),
    funded 2,rfl⟩,(fits 2).2,?_⟩,?_⟩
  · rw [trials (fits 2).2 (.inl rfl)]
    norm_num [loss,val,flat,Program.run,mix,bias,half,three]
  · rintro z ⟨P,x,_,h,rfl⟩
    rw [trials h (.inl rfl),if_pos rfl]
    have a : loss P x root child ≤ 1/4 := arc h root false
    have b : loss P x child good ≤ 1/4 := arc h child true
    unfold loss at *; linarith

/-- The proof filter and program shape alone allow more loss. Lowering the
child's residual to its funding minimum breaks the root comparison. -/
theorem without_evidence : ∃ P, Family (records 2) probe P ∧
    (execute (records 2) root 2).regret P world = 27/128 ∧
    ¬(market (records 2)).Fits env rates P world := by
  let c := fun s => match s with | child => quarter | s => bias s
  let P : Payoffs := source probe c
  refine ⟨P,⟨c,?_,rfl⟩,?_,?_⟩
  · intro s; cases s <;> norm_num [c,pay,records,bias,quarter,three]
  · change val P world root - mix three (mix three (val P world good) (val P world child))
      (mix three (val P world child) (val P world root)) = _
    norm_num [P,value,world,mix,c,bias,quarter,three]
  · intro h
    have a : loss P world root child ≤ 1/4 := arc h root false
    norm_num [loss,P,value,world,c,bias,quarter,three] at a

end Reflection.Delegation.Bridge.Example
