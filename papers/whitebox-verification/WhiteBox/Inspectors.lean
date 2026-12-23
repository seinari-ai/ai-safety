import WhiteBox.Geometry

/-! A patch returns a whole vector. A weight reading returns one exact real.
Neither the order nor the choice of either query is fixed in advance. -/

namespace WhiteBox
open Module
noncomputable section

variable {E A Y C I T : Type} [AddCommGroup E] [Module ℝ E]
  [AddCommGroup Y] [Module ℝ Y] {p q f b : ℕ}

/-- `true` certifies the clean model. Any leaf can stop early. The indexes are
worst-case caps on patches and scalar queries, respectively. -/
inductive Tree (E A Y : Type) [AddCommGroup E] [Module ℝ E] : ℕ → ℕ → Type where
  | done {p q : ℕ} (clean : Bool) : Tree E A Y p q
  | patch {p q : ℕ} (key : A) (next : Y → Tree E A Y p q) : Tree E A Y (p+1) q
  | read {p q : ℕ} (row : Row E) (next : ℝ → Tree E A Y p q) : Tree E A Y p (q+1)

variable (P : A → E →ₗ[ℝ] Y)

def Tree.run (x : E) : {p q : ℕ} → Tree E A Y p q → Bool
  | _, _, .done v => v
  | _, _, .patch a k => (k (P a x)).run x
  | _, _, .read l k => (k (l x)).run x

/-- Freeze the path at the clean parameter. Repeating a patch is free to
eliminate; unused scalar slots can be filled by the zero functional. -/
theorem Tree.trace (d : Tree E A Y p q) :
    ∃ (s : Finset A) (a : Fin q → Row E), s.card ≤ p ∧ ∀ x,
      (∀ j ∈ s, P j x = 0) → (∀ j, a j x = 0) → d.run P x = d.run P 0 := by
  classical
  induction d with
  | done v => exact ⟨∅, 0, by simp, by intros; rfl⟩
  | patch j k ih =>
    obtain ⟨s,a,hs,he⟩ := ih 0
    refine ⟨insert j s, a, (Finset.card_insert_le ..).trans (Nat.succ_le_succ hs), ?_⟩
    intro x hx hz
    simp only [run, map_zero, hx j (Finset.mem_insert_self ..)]
    exact he x (fun i hi => hx i (Finset.mem_insert_of_mem hi)) hz
  | read r k ih =>
    obtain ⟨s,a,hs,he⟩ := ih 0
    refine ⟨s, Fin.cons r a, hs, ?_⟩
    intro x hx hz
    rw [Fin.forall_fin_succ] at hz
    simp only [Fin.cons_zero, Fin.cons_succ] at hz
    simp only [run, map_zero, hz.1]
    exact he x hx hz.2

/-- Executable decision-tree structure for a fixed list of scalar comparisons. -/
private theorem Tree.readAll (p : ℕ) (a : Fin q → Row E) :
    ∃ d : Tree E A Y p q, ∀ x, d.run P x = true ↔ ∀ j, a j x = 0 := by
  classical
  induction q with
  | zero => exact ⟨.done true, by simp [run]⟩
  | succ q ih =>
    obtain ⟨d,hd⟩ := ih fun j => a j.succ
    refine ⟨.read (a 0) (fun y => if y = 0 then d else .done false), fun x => ?_⟩
    by_cases h : a 0 x = 0 <;> simp [run, h, hd, Fin.forall_fin_succ]

/-- Compile a slate of patches and scalar readings into a legal inspector. -/
theorem Tree.compile (s : Finset A) (hs : s.card ≤ p) (a : Fin q → Row E) :
    ∃ d : Tree E A Y p q, ∀ x, d.run P x = true ↔ (∀ i ∈ s, P i x = 0) ∧ ∀ j, a j x = 0 := by
  classical
  induction s using Finset.induction_on generalizing p with
  | empty => simpa using readAll P p a
  | @insert i s h ih =>
    rw [Finset.card_insert_of_notMem h] at hs
    cases p with
    | zero => omega
    | succ p =>
      obtain ⟨d,hd⟩ := ih (Nat.le_of_succ_le_succ hs)
      refine ⟨.patch i (fun y => if y = 0 then d else .done false), fun x => ?_⟩
      by_cases hi : P i x = 0 <;> simp [run, hi, hd]

variable [Fintype I] (obs : E → C) (bad : E → Prop)

/-- Each seed gets the entire feature report before the first paid query. -/
def votes (D : I → C → Tree E A Y p q) (x : E) : Finset I :=
  Finset.univ.filter fun i => (D i (obs x)).run P x = true

@[simp] theorem mem_votes (D : I → C → Tree E A Y p q) (x : E) (i : I) :
    i ∈ votes P obs D x ↔ (D i (obs x)).run P x = true := by simp [votes]

/-- On the clean reference, at most `b` seeds raise an alarm. On **each** bad
parameter, at most `f` seeds certify. Uniform randomization divides both counts
by `card I`. The adversary picks a parameter before seeing the seed. -/
def CanAudit (I : Type) [Fintype I] (p q b f : ℕ) : Prop :=
  ∃ D : I → C → Tree E A Y p q,
    Fintype.card I ≤ (votes P obs D 0).card + b ∧ ∀ x, bad x → (votes P obs D x).card ≤ f

/-- A joint null test for all the seeds in `J`. -/
def Silent (S : I → Finset A) (a : I → Fin q → Row E) (J : Finset I) (x : E) : Prop :=
  (∀ i ∈ J, ∀ j ∈ S i, P j x = 0) ∧ (∀ i ∈ J, ∀ j, a i j x = 0)

/-- Exact normal form, valid even for nonlinear free reports and arbitrary bad
sets. All scalar rows, patches and clean-accepting seeds are fixed simultaneously. -/
theorem normal_form : CanAudit P obs bad I p q b f ↔
    ∃ (L : Finset I) (S : I → Finset A) (a : I → Fin q → Row E),
      Fintype.card I ≤ L.card + b ∧ (∀ i, (S i).card ≤ p) ∧
      ∀ J ⊆ L, f < J.card → ∀ x, bad x → obs x = obs 0 → ¬Silent P S a J x := by
  classical
  constructor
  · rintro ⟨D,hc,hb⟩
    choose S a hs he using fun i => Tree.trace P (D i (obs 0))
    refine ⟨votes P obs D 0, S, a, hc, hs, ?_⟩
    intro J hJ hsize x hx ho hz
    apply Nat.not_lt_of_ge (hb x hx) (hsize.trans_le (Finset.card_le_card ?_))
    intro i hi
    rw [mem_votes, ho, he i x (hz.1 i hi) (hz.2 i hi)]
    exact (mem_votes ..).mp (hJ hi)
  · rintro ⟨L,S,a,hL,hs,he⟩
    choose d hd using fun i => Tree.compile P (S i) (hs i) (a i)
    let D := fun (i : I) (c : C) => if i ∈ L ∧ c = obs 0 then d i else Tree.done false
    have hm (i : I) (x : E) : i ∈ votes P obs D x ↔
        (i ∈ L ∧ obs x = obs 0) ∧ (∀ j ∈ S i, P j x = 0) ∧ ∀ j, a i j x = 0 := by
      by_cases h : i ∈ L ∧ obs x = obs 0
      · rw [mem_votes, show D i (obs x) = d i from if_pos h, hd]
        exact (and_iff_right h).symm
      · rw [mem_votes, show D i (obs x) = .done false from if_neg h, Tree.run]
        simp only [Bool.false_eq_true, false_iff, not_and, not_forall]
        exact fun hh => (h hh).elim
    refine ⟨D, hL.trans (Nat.add_le_add_right (Finset.card_le_card ?_) _), ?_⟩
    · intro i hi
      exact (hm i 0).mpr ⟨⟨hi,rfl⟩, fun j _ => map_zero _, fun j => map_zero _⟩
    · intro x hx
      by_contra! hlarge
      let J := votes P obs D x
      have hh (i) (hi : i ∈ J) := (hm i x).mp hi
      obtain ⟨i,hi⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hlarge)
      exact he J (fun j hj => (hh j hj).1.1) hlarge x hx (hh i hi).1.2
        ⟨fun j hj => (hh j hj).2.1, fun j hj => (hh j hj).2.2⟩

end
end WhiteBox
