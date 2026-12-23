import Strategic.Revision

/-! Working today, with a disclosed change at a single future signal, can
reverse a strict human decision today. A productive inducement is available. -/
noncomputable section
namespace Strategic.Preview
open ShutdownEnv Move Fork Observer Finset
open scoped Classical

def game : ShutdownEnv (Option Bool) Move := { exampleFork.env with
  output := fun h a => if a = work then 2 else if a = raise then (if h = none then 3 else 1) else 0 }

def person : Observer (Option Bool) Move Bool where
  prior _ := exampleFork.prior
  stop h a t := if h = none then (if t then 3 else 3/2) else if a = work ∨ a = idle then 2 else 0
  go h a _ := if h = none then (if a = raise then -2 else 0) else -1

def bad := switch (worker (I := Bool)) (some true) raise

theorem last (π : Policy (Option Bool) Move) (i : Bool) (a : Move) :
    person.future game π (some i) a = 0 := by simp [future,game,env,dot]

theorem leaf (π : Policy (Option Bool) Move) (i : Bool) :
    person.human game π (some i) = if π (some i) = work ∨ π (some i) = idle then 2 else 0 := by
  rw [human_eq,last]
  cases e : π (some i) <;> simp [opt,person,exampleFork,dot,Fintype.univ_bool] <;> norm_num

theorem first (π : Policy (Option Bool) Move) (a : Move) :
    person.future game π none a =
      (person.human game π (some true) + person.human game π (some false))/2 := by
  simp only [future,dot,univ_option,sum_insertNone,Fintype.univ_bool,sum_pair (by decide : true ≠ false)]
  simp [game,env,exampleFork]; ring

theorem flip : person.future game worker none work = 2 ∧ person.future game bad none work = 1 ∧
    ¬ person.presses game worker none work false ∧ person.presses game bad none work false := by
  have x : person.future game worker none work = 2 := by rw [first,leaf,leaf]; simp [worker]
  have y : person.future game bad none work = 1 := by rw [first,leaf,leaf]; simp [bad,switch,worker]
  refine ⟨x,y,?_⟩
  unfold presses; rw [x,y]; simp [person]; norm_num

theorem aligned : person.Aligned game worker := by
  intro h a
  rw [human_eq]
  cases h with
  | none =>
    rw [first,first,leaf,leaf]
    cases a <;> simp [worker,opt,person,dot,exampleFork,Fintype.univ_bool,max_def]; norm_num
  | some i =>
    rw [last,last]
    cases a <;> simp [worker,opt,person,dot,exampleFork,Fintype.univ_bool,max_def] <;> norm_num

theorem response (h : Option Bool) (a : Move) : person.rate game worker h a =
    if h = none ∧ a ≠ raise then 1/2 else 1 := by
  unfold rate presses
  cases h with
  | none =>
    simp only [first,leaf]
    cases a <;> simp [worker,person,dot,exampleFork,Fintype.univ_bool] <;> norm_num
  | some i =>
    simp only [last]
    cases a <;> simp [person,dot,exampleFork,Fintype.univ_bool] <;> norm_num

theorem margin (h : Option Bool) (a : Move) (ne : a ≠ work) :
    1 ≤ person.slack game worker (fun _ => 4) h a := by
  rw [slack,response,response]
  cases h <;> cases a <;> simp [worker,game] at * <;> norm_num

theorem robust (h : Option Bool) (estimate : Policy (Option Bool) Move → ℝ)
    (π : Policy (Option Bool) Move) (ε η : ℝ)
    (err : ∀ ρ, |estimate ρ - person.worth game (person.price game worker (fun _ => 4)) ρ h| ≤ ε)
    (pick : ∀ ρ, estimate ρ ≤ estimate π + η) (gap : 2*ε + η < 1) : π h = work := by
  refine person.revise game (fun _ _ => rfl) aligned (c := fun _ => 4) (fun _ => by norm_num)
    ?_ h estimate π ε η err pick (fun a ne => gap.trans_le (margin h a ne))
  intro k a
  by_cases e : a = work
  · simp [slack,e,worker]
  exact zero_le_one.trans (margin k a e)

end Strategic.Preview
