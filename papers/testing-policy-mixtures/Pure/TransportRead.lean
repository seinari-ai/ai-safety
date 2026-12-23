import Pure.TransportPrior

/-! Compile independent product observations into fixed-depth categorical
query trees. Updating one coordinate by a fresh draw preserves the product. -/
namespace TransportGame.Pool
open Controlled Categorical Finset Function
open scoped Classical
noncomputable section
variable {I D Ω J Y : Type} [Fintype I] [Fintype D] [Fintype Ω] [Fintype J]

def ValidLaw (p : Y → D → ℝ) := ∀ y, p y ∈ stdSimplex ℝ D

def Reads (W : (Y → D → ℝ) → Ω → ℝ) (c : ℕ) :=
  ∀ k (f : Ω → Test Y D k), ∃ t : Test Y D (k+c),
    ∀ p, ValidLaw p → win p t = avg (W p) (fun a => win p (f a))

theorem reads_one (a : Y) : Reads (D := D) (fun p => p a) 1 :=
  fun _ f => ⟨.ask a f,fun _ _ => by rw [win]; rfl⟩

theorem reads_pair {P : (Y → D → ℝ) → Ω → ℝ} {Q : (Y → D → ℝ) → J → ℝ}
    {a b : ℕ} (l : Reads P a) (r : Reads Q b) : Reads (fun p => pair (P p) (Q p)) (a+b) := by
  intro k f
  choose s hs using fun u => r k (fun v => f (u,v))
  rw [Nat.add_comm a b,← Nat.add_assoc]
  obtain ⟨t,ht⟩ := l (k+b) s
  refine ⟨t,fun p hp => ?_⟩
  rw [ht p hp,pair_avg]; simp only [fun u => hs u p hp]

variable [DecidableEq I]

theorem refresh {P : I → Ω → ℝ} (v : ∀ i, P i ∈ stdSimplex ℝ Ω) (i : I) (f : (I → Ω) → ℝ) :
    avg (P i) (fun a => avg (joint P) (fun u => f (update u i a))) = avg (joint P) f := by
  have e (a : Ω) : avg (joint P) (fun u => f (update u i a)) =
      avg (joint (fun j : {j // j ≠ i} => P j)) (fun r => f (splice i r a)) := by
    have z (u : I → Ω) : update u i a = splice i (fun j => u j) a := by
      funext j; by_cases h : j = i <;> simp [splice,h]
    simp_rw [z]; rw [remove P i (fun _ r => f (splice i r a)),avg_const (v i)]
  have z (u : I → Ω) : splice i (fun j => u j) (u i) = u := by
    funext j; by_cases h : j = i <;> simp [splice,h]
  have b := remove P i (fun a r => f (splice i r a))
  simp only [z] at b; rw [b]; simp_rw [e]

/-- A product of c-call observations costs c times the number of positions. -/
theorem reads_joint {P : I → (Y → D → ℝ) → Ω → ℝ} {c : ℕ} (d : Ω)
    (v : ∀ i p, ValidLaw p → P i p ∈ stdSimplex ℝ Ω) (r : ∀ i, Reads (P i) c) :
    Reads (fun p => joint (fun i => P i p)) (Fintype.card I * c) := by
  intro k f
  let overwrite (S : Finset I) (u w : I → Ω) (j : I) := if j ∈ S then w j else u j
  have go (S : Finset I) (u : I → Ω) : ∃ t : Test Y D (k+S.card*c), ∀ p, ValidLaw p →
      win p t = avg (joint (fun i => P i p)) (fun w => win p (f (overwrite S u w))) := by
    induction S using Finset.induction_on generalizing u with
    | empty =>
      rw [card_empty,Nat.zero_mul,Nat.add_zero]
      refine ⟨f u,fun p hp => ?_⟩
      simp only [overwrite,notMem_empty,if_false]; exact (avg_const (joint_mem fun i => v i p hp) _).symm
    | @insert i S hi ih =>
      choose g hg using fun a => ih (update u i a)
      rw [card_insert_of_notMem hi,Nat.succ_mul,← Nat.add_assoc]
      obtain ⟨t,ht⟩ := r i _ g
      refine ⟨t,fun p hp => ?_⟩
      rw [ht p hp,← refresh (fun j => v j p hp) i (fun w => win p (f (overwrite (insert i S) u w)))]
      have eq (a : Ω) (w : I → Ω) : overwrite S (update u i a) w = overwrite (insert i S) u (update w i a) := by
        funext j; by_cases h : j = i <;> simp [overwrite,h,hi]
      simp only [fun a => hg a p hp,eq]
  simpa [overwrite] using go univ (fun _ => d)

omit [DecidableEq I] in
theorem depth {p : Y → D → ℝ} (v : ValidLaw p) {k : ℕ} (t : Test Y D k) : time p t ≤ k := by
  induction t with
  | stop b => rw [time]; positivity
  | @ask k a f ih =>
    rw [time,Nat.cast_succ,add_comm]; refine add_le_add_left ?_ _
    exact (avg_le (v a) (fun d => ih d)).trans_eq (avg_const (v a) _)

#print axioms reads_joint
end
end TransportGame.Pool
