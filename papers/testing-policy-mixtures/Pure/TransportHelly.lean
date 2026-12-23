import Pure.TransportVote

/-! Adaptive search from weak simultaneous row oracles. Prefix tails are
unconditional: charging all possible indices avoids optional-stopping bias. -/
namespace TransportGame.Conflict
open Finset
open scoped Classical
noncomputable section
variable {Ω X G : Type} [Fintype Ω] [Fintype X] [Fintype G]

omit [Fintype X] [Fintype G] in
theorem charge_risk {w : Ω → ℝ} (hw : ∀ o, 0 ≤ w o) (bad : Ω → X → ℕ → Prop)
    {L : ℕ} {ρ : ℝ} (hp : 0 ≤ ρ) (hq : ρ ≤ 1/2)
    (tail : ∀ x j, j < L → prob w (fun o => bad o x j) ≤ ρ^(j+1))
    {I : Finset X} {t : ℕ} {event : Ω → Prop}
    (cost : ∀ o, event o → t ≤ errors (bad o) I (fun _ => L)) :
    t * prob w event ≤ I.card * (2*ρ) := by
  have series (n : ℕ) : ∑ j ∈ range n, ρ^(j+1) ≤ 2*ρ := by
    induction n with
    | zero => simp; positivity
    | succ n ih =>
      rw [sum_range_succ']
      simp only [pow_succ _ (_+1),← sum_mul,Nat.zero_add,pow_one]
      nlinarith [mul_le_mul_of_nonneg_right ih hp]
  have bound (x : X) : ∑ j ∈ range L, prob w (fun o => bad o x j) ≤ 2*ρ :=
    (sum_le_sum (fun j hj => tail x j (mem_range.mp hj))).trans (series L)
  calc
    _ ≤ ∑ o, w o * (errors (bad o) I (fun _ => L) : ℝ) := by
      unfold prob; rw [mul_sum]; refine sum_le_sum fun o _ => ?_
      rw [mul_left_comm]; apply mul_le_mul_of_nonneg_left _ (hw o)
      split
      · rename_i h; rw [mul_one]; exact_mod_cast cost o h
      · simp
    _ = ∑ x ∈ I, ∑ j ∈ range L, prob w (fun o => bad o x j) := by
      simp only [prob,errors,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]
      rw [sum_comm]; refine sum_congr rfl fun x _ => ?_; rw [sum_comm]
    _ ≤ ∑ _x ∈ I, 2*ρ := sum_le_sum fun x _ => bound x
    _ = _ := by simp

def table (U : Ω → X → ℕ → Set (G → ℝ)) (b : ℕ) (o : Ω) (x : X) (j : ℕ) :=
  region (U o x) (b*(j+1))

def test (U : Ω → X → ℕ → Set (G → ℝ)) (b : ℕ) (o : Ω) :=
  accept (table U b o) (rounds X G)

/-- A row oracle supplies a random set U simultaneously containing the exact
set A and contained in a closed convex relaxation S on every good draw.
The search uses U, never A, S or the failure flags. Rows may be correlated. -/
theorem resample [Nonempty G] (w : Ω → ℝ) (hw : w ∈ stdSimplex ℝ Ω)
    (U : Ω → X → ℕ → Set (G → ℝ)) (A : X → Set (G → ℝ)) (S : X → Region G)
    (e : Ω → X → ℕ → Prop) (oracle : ∀ o x j, ¬e o x j →
      A x ⊆ U o x j ∧ U o x j ⊆ (S x).carrier)
    {b : ℕ} {δ : ℝ} (d : δ ≤ 1) (size : Fintype.card G * (2*(1/2:ℝ)^b) ≤ δ)
    (risk : ∀ x, weak w (fun o => e o x) (b*(rounds X G+1))) :
    (∀ o, ∑ x, b * (state (table U b o) (rounds X G) x + 1) ≤ b * (2*Fintype.card X)) ∧
    ((∃ p ∈ stdSimplex ℝ G, ∀ x, p ∈ A x) → prob w (fun o => ¬test U b o) ≤ δ) ∧
    (¬ok S → prob w (test U b) ≤ δ) := by
  let n := rounds X G
  let ρ := (1/2:ℝ)^b
  let bad := fun o x j => missed (e o x) (b*(j+1))
  have hp : 0 ≤ ρ := by unfold ρ; positivity
  have kg : (1:ℝ) ≤ Fintype.card G := by exact_mod_cast (show 1 ≤ Fintype.card G from Fintype.card_pos)
  have hq : ρ ≤ 1/2 := by change Fintype.card G * (2*ρ) ≤ δ at size; nlinarith
  have tail (x j) (hj : j < n+1) : prob w (fun o => bad o x j) ≤ ρ^(j+1) := by
    unfold ρ; rw [← pow_mul]; exact vote_bound hw.1 (risk x) (Nat.mul_le_mul_left b hj)
  refine ⟨fun o => ?_,?_,?_⟩
  · rw [← mul_sum]; exact Nat.mul_le_mul_left _ (twice _)
  · rintro ⟨p,hp',ha⟩
    have spent (o) (h : ¬test U b o) : n+1 ≤ errors (bad o) univ (fun _ => n+1) :=
      reject_cost (table U b o) (bad o) hp' (fun x _ a => votes_in a (fun j hj =>
        (oracle o x j hj).1 (ha x))) h
    have r := charge_risk hw.1 bad hp hq tail spent
    have m : (Fintype.card X : ℝ) ≤ (Fintype.card G:ℝ) * ((n+1:ℕ):ℝ) := by
      exact_mod_cast (Nat.lt_mul_div_succ (Fintype.card X) (Fintype.card_pos (α := G))).le
    rw [card_univ] at r
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < ((n+1:ℕ):ℝ) by positivity)
    refine r.trans ((mul_le_mul_of_nonneg_right m (by positivity)).trans ?_)
    rw [mul_comm (Fintype.card G : ℝ),mul_assoc]; exact mul_le_mul_of_nonneg_left size (by positivity)
  · intro no
    obtain ⟨I,hi,hn⟩ := witness no
    have spent (o) (h : test U b o) : 1 ≤ errors (bad o) I (fun _ => n+1) :=
      accept_cost (table U b o) (bad o) hn (fun x _ a => votes_out a (fun j hj =>
        (oracle o x j hj).2)) h
    have r := charge_risk hw.1 bad hp hq tail spent
    rw [Nat.cast_one,one_mul] at r
    exact r.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (by positivity)).trans size)

#print axioms resample
end
end TransportGame.Conflict
