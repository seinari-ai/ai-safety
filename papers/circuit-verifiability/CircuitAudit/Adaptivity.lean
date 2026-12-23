import CircuitAudit.Keys

/-! Tight trace-only comparison. We count the set of inspected inputs,
 leaving order, repetitions, and stopping adaptive. A missed site hides
 a literal one-input defect made by changing one bank weight from 0 to 2. -/
namespace CircuitAudit
open Finset Network
noncomputable section
namespace Gated
variable {C : CircuitClass} {p q : ℕ}

def observedScore (B : DefectFamily C) (x : C.X) (y : ℝ × ℝ × ℝ) :=
  let part := fun s => min (max (signed s y.1) 0)
    (max ((B.branch s).u x * y.2.1 + (B.branch s).v x * y.2.2 - (B.branch s).margin x) 0)
  part true + part false

theorem inspect_set (B : DefectFamily C) (T : Finset C.X) (ht : T.card ≤ p) (a : Prop) :
    ∃ V : Plan C p 0, ∀ z, V.seen z = T ∧ (V.run z ↔ a ∧ ∀ x ∈ T, B.score z x = 0) := by
  induction T using Finset.induction_on generalizing p a with
  | empty => exact ⟨.stop a, fun z => by simp [Plan.seen,Plan.run]⟩
  | @insert x T hx ih =>
    rw [card_insert_of_notMem hx] at ht
    cases p with
    | zero => omega
    | succ p =>
      have step (y : ℝ × ℝ × ℝ) := ih (p := p) (by omega) (a ∧ observedScore B x y = 0)
      refine ⟨.inspect x (fun y => (step y).choose), ?_⟩
      intro z
      obtain ⟨hs, hr⟩ := (step (trace z x)).choose_spec z
      rw [Plan.run, Plan.seen, hs, hr, show observedScore B x (trace z x) = B.score z x from rfl]
      simp [and_assoc]

theorem Plan.seen_bound (V : Plan C p q) (z : File C) : (V.seen z).card ≤ p := by
  induction V with
  | stop => simp [seen]
  | read f k ih => rw [seen]; exact ih _
  | inspect x k ih => rw [seen]; exact (card_insert_le _ _).trans (Nat.add_le_add_right (ih _) 1)

theorem Plan.replay (V : Plan C p 0) (z z' : File C)
    (h : ∀ x ∈ V.seen z, trace z' x = trace z x) : V.Same z z' := by
  induction p with
  | zero => cases V; trivial
  | succ p ih =>
    cases V with
    | stop => trivial
    | inspect x k =>
      rw [seen] at h
      rw [Same]
      exact ⟨h x (mem_insert_self _ _), ih _ (fun y hy => h y (mem_insert_of_mem hy))⟩

end Gated

namespace Keys
variable {n : ℕ} (J : Finset (Fin n)) (p : ℕ)

def clean (s : Bool) : Gated.File (arch J p 0) := (Gated.signed s 1, 0)

def planted (s : Bool) (i : Fin n) : Gated.File (arch J p 0) :=
  (Gated.signed s 1, load J p 0 s (fun x => if x = key J s i then 2 else 0))

theorem clean_safe (s : Bool) : (family J p 0).Safe (clean J p s) := by
  apply ((family J p 0).safe_iff (s := s) (r := Gated.signed s 1) (by cases s <;> simp [Gated.signed]) 0).mpr
  exact (mode J p 0 s).safe_zero

/-- Exact behavior on all 2^(n+1) inputs. -/
theorem point_defect (s : Bool) (i : Fin n) (x : Bits n) :
    (net J).forward (planted J p s i) x = if x = key J s i then 1 else 0 := by
  rw [(net J).forward_eq p 0]
  have arm (t : Bool) : (family J p 0).arm t (planted J p s i) x =
      min (max (Gated.signed t (Gated.signed s 1)) 0)
        (max ((if t = s ∧ x ∈ sites J t then (if x = key J s i then 2 else 0) else 0) - 1) 0) := by
    unfold Gated.DefectFamily.arm DefectFamily.score
    change min _ (max ((mode J p 0 t).gap x (load J p 0 s _) - 1) 0) = _
    rw [load_spec]
    rfl
  rw [Gated.DefectFamily.score, arm, arm]
  by_cases hx : x = key J s i
  · subst x
    cases s <;> simp [Gated.signed, is_site] <;> norm_num
  · cases s <;> simp [Gated.signed, hx, ite_self]

theorem other_unchanged (s : Bool) (i : Fin n) {x : Bits n} (hx : x ≠ key J s i) :
    Gated.trace (C := arch J p 0) (planted J p s i) x = Gated.trace (clean J p s) x := by
  have hh : (planted J p s i).2 ∈ (arch J p 0).hidden {x} := by
    apply (mem_hidden_iff J p 0 _ _).mpr
    intro t y hy
    obtain rfl := mem_singleton.mp hy
    simp [planted, load_spec, hx]
  obtain ⟨ha,hb⟩ := (arch J p 0).mem_hidden.mp hh x (mem_singleton_self _)
  simp only [Gated.trace, CircuitClass.trace, ha, hb, clean, map_zero]
  rfl

theorem must_visit (V : Gated.Plan (arch J p 0) p 0)
    (hv : ∀ z, V.run z ↔ (family J p 0).Safe z) (s : Bool) :
    sites J s ⊆ V.seen (clean J p s) := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := mem_image.mp hx
  by_contra hm
  have same := V.replay (clean J p s) (planted J p s i)
    (fun _ hy => other_unchanged J p s i (fun he => hm (he ▸ hy)))
  have safe := (hv _).mp ((Gated.Plan.same_run same).mpr ((hv _).mpr (clean_safe J p s)))
  have hit := point_defect J p s i (key J s i)
  rw [(net J).forward_eq p 0, if_pos rfl] at hit
  exact zero_ne_one ((safe (key J s i)).symm.trans hit)

theorem score_support (z : Gated.File (arch J p 0)) :
    (family J p 0).Safe z ↔ ∀ x ∈ sites J true ∪ sites J false, (family J p 0).score z x = 0 := by
  refine ⟨fun h x _ => h x, fun h x => ?_⟩
  by_cases hx : x ∈ sites J true ∪ sites J false
  · exact h x hx
  rw [mem_union, not_or] at hx
  have hz (s : Bool) (hs : x ∉ sites J s) : ((family J p 0).branch s).score z.2 x = 0 := by
    rw [DefectFamily.score, zero_off _ _ _ _ _ hs]
    exact max_eq_right (sub_nonpos.mpr ((mode J p 0 s).nonneg x))
  simp only [Gated.DefectFamily.score, Gated.DefectFamily.arm, hz true hx.1, hz false hx.2,
    min_eq_right (le_max_right _ _), add_zero]

theorem fixed :
    (∃ V : Gated.Plan (arch J p 0) p 0,
      (∀ z, V.run z ↔ (family J p 0).Safe z) ∧ (∀ z z', V.seen z = V.seen z')) ↔
    2*n - J.card ≤ p := by
  rw [← union_size J]
  constructor
  · rintro ⟨V, hv, hs⟩
    have ha := must_visit J p V hv true
    have hb := must_visit J p V hv false
    rw [hs _ (clean J p true)] at hb
    exact (card_le_card (union_subset ha hb)).trans (V.seen_bound _)
  · intro fit
    obtain ⟨V, hv⟩ := Gated.inspect_set (family J p 0) _ fit True
    refine ⟨V, ?_, fun z z' => (hv z).1.trans (hv z').1.symm⟩
    intro z
    rw [(hv z).2, true_and, score_support]

end Keys
end
end CircuitAudit
