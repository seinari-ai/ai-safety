import Pure.ObjectiveRejection

/-! Repeated Helly conflicts. At each step the policy sees one closed convex
set per row. It adds one block to each row of an infeasible subfamily and
keeps all other prefixes. A feasible state is absorbing. -/
namespace TransportGame.Conflict
open Finset ObjectiveTransport
open scoped Classical
noncomputable section
variable {X G : Type} [Fintype X] [Fintype G]

structure Region (G : Type) where
  carrier : Set (G → ℝ)
  convex : Convex ℝ carrier
  closed : IsClosed carrier

def ok (S : X → Region G) := ∃ p ∈ stdSimplex ℝ G, ∀ x, p ∈ (S x).carrier

def conflict (S : X → Region G) (I : Finset X) :=
  ¬ ∃ p ∈ stdSimplex ℝ G, ∀ x ∈ I, p ∈ (S x).carrier

omit [Fintype X] in
theorem witness {S : X → Region G} (h : ¬ok S) : ∃ I, I.card ≤ Fintype.card G ∧ conflict S I := by
  unfold ok at h
  rw [compact_fit _ (fun x => (S x).convex) (fun x => (S x).closed)] at h
  obtain ⟨I,no⟩ := not_forall.mp h; exact ⟨I,Classical.not_imp.mp no⟩

def choose (S : X → Region G) : Finset X := if h : ok S then ∅ else (witness h).choose

omit [Fintype X] in
theorem small (S : X → Region G) : (choose S).card ≤ Fintype.card G := by
  unfold choose; split
  · simp
  · rename_i h; exact (witness h).choose_spec.1

omit [Fintype X] in
theorem failed {S : X → Region G} (h : ¬ok S) : conflict S (choose S) := by
  rw [choose,dif_neg h]; exact (witness h).choose_spec.2

variable (F : X → ℕ → Region G)

def current (t : X → ℕ) (x : X) := F x (t x)

def bump (t : X → ℕ) (I : Finset X) (x : X) := t x + if x ∈ I then 1 else 0

def state : ℕ → X → ℕ
  | 0 => fun _ => 0
  | n+1 => bump (state n) (choose (current F (state n)))

def accept (n : ℕ) := ok (current F (state F n))

omit [Fintype X] in
theorem index_le (n : ℕ) (x : X) : state F n x ≤ n := by
  induction n with
  | zero => simp [state]
  | succ n ih => rw [state,bump]; split <;> omega

omit [Fintype X] in
theorem absorbed {n : ℕ} (h : accept F n) : accept F (n+1) := by
  have e : choose (current F (state F n)) = ∅ := dif_pos h
  have s : state F (n+1) = state F n := by funext x; rw [state,e,bump]; simp
  unfold accept; rw [s]; exact h

/-- Prefix j costs j+1 blocks. Summing final prefix lengths counts every
block once, since old observations are kept. -/
theorem budget (n : ℕ) : ∑ x, (state F n x + 1) ≤ Fintype.card X + n * Fintype.card G := by
  induction n with
  | zero => simp [state]
  | succ n ih =>
    let I := choose (current F (state F n))
    have eq : ∑ x, (state F (n+1) x + 1) = ∑ x, (state F n x + 1) + I.card := by
      have e (x) : state F (n+1) x + 1 = (state F n x + 1) + if x ∈ I then 1 else 0 := by
        rw [state,bump]; unfold I; omega
      simp only [e,sum_add_distrib,sum_boole]; simp
    rw [eq,Nat.succ_mul]; have h : I.card ≤ Fintype.card G := small _; omega

def rounds (X G : Type) [Fintype X] [Fintype G] := Fintype.card X / Fintype.card G

theorem twice : ∑ x, (state F (rounds X G) x + 1) ≤ 2 * Fintype.card X := by
  refine (budget F _).trans ?_
  rw [rounds,Nat.mul_comm (_ / _)]
  have := Nat.mul_div_le (Fintype.card X) (Fintype.card G); omega

variable (bad : X → ℕ → Prop)

def errors (I : Finset X) (t : X → ℕ) : ℕ :=
  ∑ x ∈ I, ∑ j ∈ range (t x), if bad x j then 1 else 0

omit [Fintype X] [Fintype G] in
theorem errors_mono {s t : X → ℕ} (h : ∀ x, s x ≤ t x) (I : Finset X) :
    errors bad I s ≤ errors bad I t := by
  exact sum_le_sum fun x _ => sum_le_sum_of_subset (range_mono (h x))

omit [Fintype X] [Fintype G] in
theorem charged {s t : X → ℕ} {I : Finset X} {x : X} (hx : x ∈ I)
    (h : ∀ i, s i ≤ t i) (step : s x < t x) (fail : bad x (s x)) :
    errors bad I s < errors bad I t := by
  refine sum_lt_sum (fun i _ => sum_le_sum_of_subset (range_mono (h i))) ⟨x,hx,?_⟩
  refine lt_of_lt_of_le ?_ (sum_le_sum_of_subset (range_mono step))
  rw [sum_range_succ,if_pos fail]; omega

/-- If a common point survives every clean prefix, n refreshes followed by
rejection require n+1 distinct failed row-prefixes, including the last. -/
theorem reject_cost {p : G → ℝ} (hp : p ∈ stdSimplex ℝ G)
    (good : ∀ x j, ¬bad x j → p ∈ (F x j).carrier) {n : ℕ} (h : ¬accept F n) :
    n+1 ≤ errors bad univ (fun _ => n+1) := by
  have spent (k : ℕ) (no : ¬accept F k) : k + 1 ≤ errors bad univ (state F (k+1)) := by
    have inc (j : ℕ) (a : ¬accept F j) : errors bad univ (state F j) < errors bad univ (state F (j+1)) := by
      let I := choose (current F (state F j))
      obtain ⟨x,hx,b⟩ : ∃ x ∈ I, bad x (state F j x) := by
        by_contra! yes; exact failed a ⟨p,hp,fun x hx => good x _ (yes x hx)⟩
      rw [state]; refine charged bad (mem_univ x) (fun i => Nat.le_add_right _ _) ?_ b
      change state F j x < bump (state F j) I x; simp [bump,hx]
    induction k with
    | zero => exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (inc 0 no))
    | succ k ih => exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (fun a => no (absorbed F a))) (inc (k+1) no))
  exact (spent n h).trans (errors_mono bad (index_le F _) _)

/- A fixed witness, chosen before sampling, suffices for far-side control. -/
omit [Fintype X] in
theorem accept_cost {S : X → Region G} {I : Finset X} (hI : conflict S I)
    (good : ∀ x j, ¬bad x j → (F x j).carrier ⊆ (S x).carrier) {n : ℕ} (h : accept F n) :
    1 ≤ errors bad I (fun _ => n+1) := by
  obtain ⟨p,hp,fit⟩ := h
  obtain ⟨x,hx,b⟩ : ∃ x ∈ I, bad x (state F n x) := by
    by_contra! no; exact hI ⟨p,hp,fun x hx => good x _ (no x hx) (fit x)⟩
  exact Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (charged bad hx (s := state F n) (t := fun _ => n+1) (fun i => (index_le F n i).trans (Nat.le_succ _)) (Nat.lt_succ_of_le (index_le F n x)) b))

end
end TransportGame.Conflict
