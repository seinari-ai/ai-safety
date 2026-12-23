import CircuitAudit.Adaptivity

/-! Two clean paths suffice. A score oracle, in contrast, sees a common zero path. -/
namespace CircuitAudit
open Finset Network
noncomputable section
namespace Gated
variable {C : CircuitClass} {p : ℕ} (B : DefectFamily C)

def DefectFamily.Fixed (p : ℕ) := ∃ V : Plan C p 0, (∀ z, V.run z ↔ B.Safe z) ∧ ∀ z z', V.seen z = V.seen z'

theorem clean_cover (V : Plan C p 0) (ok : ∀ z, V.run z ↔ B.Safe z) (s : Bool) :
    C.hidden (V.seen (signed s 1,0)) ≤ (B.branch s).K := by
  have live : 0 < signed s (signed s 1) := by cases s <;> simp [signed]
  have clean := (ok _).mpr ((B.safe_iff live 0).mpr (B.branch s).safe_zero)
  intro v hv
  apply B.safe_line live 0 v
  intro t
  apply (ok _).mp
  refine (Plan.same_run (V.replay _ _ ?_)).mpr clean
  intro x hx
  obtain ⟨a,b⟩ := C.mem_hidden.mp hv x hx
  simp [trace, CircuitClass.trace, a,b]

private theorem record (T : Finset C.X) (ht : T.card ≤ p) (P : File C → Prop) :
    ∃ V : Plan C p 0, ∀ z, V.seen z = T ∧ (V.run z ↔
      ∀ u, P u → (∀ x ∈ T, trace u x = trace z x) → B.Safe u) := by
  induction T using Finset.induction_on generalizing p P with
  | empty => exact ⟨.stop (∀ u, P u → B.Safe u), fun z => by simp [Plan.run,Plan.seen]⟩
  | @insert x T hx ih =>
    rw [card_insert_of_notMem hx] at ht
    cases p with
    | zero => omega
    | succ p =>
      have step y := ih (p := p) (by omega) (fun u => P u ∧ trace u x = y)
      refine ⟨.inspect x (fun y => (step y).choose), fun z => ?_⟩
      obtain ⟨e,h⟩ := (step (trace z x)).choose_spec z
      rw [Plan.run,Plan.seen,e,h]; simp [and_imp]

theorem fixed_of_cover (T : Finset C.X) (ht : T.card ≤ p) (h : ∀ s, C.hidden T ≤ (B.branch s).K) :
    B.Fixed p := by
  by_cases empty : T = ∅
  · subst T
    simp only [C.hidden_empty] at h
    exact ⟨.stop True, fun z => iff_of_true trivial (trivial_safe B (fun s => loss_zero.mpr (h s)) z),
      fun _ _ => rfl⟩
  obtain ⟨V,hv⟩ := record B T ht (fun _ => True)
  refine ⟨V, fun z => ?_, fun z u => (hv z).1.trans (hv u).1.symm⟩
  rw [(hv z).2]
  refine ⟨fun good => good z trivial (fun _ _ => rfl), fun good u _ eq => ?_⟩
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr empty
  have er : u.1 = z.1 := (Prod.mk.inj (eq x hx)).1
  have hd : u.2 - z.2 ∈ C.hidden T := by
    apply C.mem_hidden.mpr
    intro y hy
    have he := congrArg Prod.snd (eq y hy)
    simpa [trace,CircuitClass.trace,map_sub,sub_eq_zero] using he
  intro y
  have same (s : Bool) : (B.branch s).gap y u.2 = (B.branch s).gap y z.2 := by
    rw [← sub_eq_zero, ← map_sub]; exact (B.branch s).mem_K.mp (h s hd) y
  simpa only [DefectFamily.score,DefectFamily.arm,CircuitAudit.DefectFamily.score,er,same] using good y

theorem two_paths (V : Plan C p 0) (ok : ∀ z, V.run z ↔ B.Safe z) : B.Fixed (2*p-1) := by
  let T := fun s => V.seen (signed s 1,0)
  apply fixed_of_cover B (T true ∪ T false)
  · have a : (T true).card ≤ p := V.seen_bound _
    have b : (T false).card ≤ p := V.seen_bound _
    have e := card_union_add_card_inter (T true) (T false)
    have alt : T true = ∅ ∨ (T true ∩ T false).Nonempty := by
      unfold T
      cases V with
      | stop => exact Or.inl rfl
      | inspect x k => exact Or.inr ⟨x, mem_inter.mpr ⟨mem_insert_self .., mem_insert_self ..⟩⟩
    rcases alt with h | h
    · rw [h,empty_union]; omega
    · have := card_pos.mpr h; omega
  · intro s
    exact (C.hidden_anti (show T s ⊆ T true ∪ T false by cases s <;> simp)).trans (clean_cover B V ok s)

/-- Queries see the output score and nothing upstream. -/
inductive Scores (X : Type) : ℕ → Type where
  | stop {p : ℕ} (a : Prop) : Scores X p
  | ask {p : ℕ} (x : X) (k : ℝ → Scores X p) : Scores X (p+1)

namespace Scores
variable {X : Type} [DecidableEq X]
def run {p : ℕ} (V : Scores X p) (f : X → ℝ) : Prop := match V with
  | .stop a => a
  | .ask x k => (k (f x)).run f

theorem zero_path (V : Scores X p) : ∃ T : Finset X, T.card ≤ p ∧
    ∀ f : X → ℝ, (∀ x ∈ T, f x = 0) → (V.run f ↔ V.run 0) := by
  induction V with
  | stop => exact ⟨∅,by simp,fun _ _ => Iff.rfl⟩
  | ask x k ih =>
    obtain ⟨T,ht,h⟩ := ih 0
    refine ⟨insert x T, (card_insert_le ..).trans (Nat.add_le_add_right ht 1), fun f hf => ?_⟩
    rw [run,run,hf x (mem_insert_self ..)]
    exact h f (fun _ hx => hf _ (mem_insert_of_mem hx))

theorem scan (T : Finset X) (ht : T.card ≤ p) :
    ∃ V : Scores X p, ∀ f : X → ℝ, V.run f ↔ ∀ x ∈ T, f x = 0 := by
  induction T using Finset.induction_on generalizing p with
  | empty => exact ⟨.stop True, fun f => by simp [run]⟩
  | @insert x T hx ih =>
    rw [card_insert_of_notMem hx] at ht
    cases p with
    | zero => omega
    | succ p =>
      obtain ⟨V,h⟩ := ih (p := p) (by omega)
      refine ⟨.ask x (fun y => if y = 0 then V else .stop False), fun f => ?_⟩
      by_cases e : f x = 0 <;> simp [run,e,h]
end Scores
end Gated

namespace Keys
variable {n : ℕ} (J : Finset (Fin n)) (p : ℕ)
theorem score_oracle : (∃ V : Gated.Scores (Bits n) p,
    ∀ z, V.run ((family J p 0).score z) ↔ (family J p 0).Safe z) ↔ 2*n-J.card ≤ p := by
  rw [← union_size]
  constructor
  · rintro ⟨V,ok⟩
    obtain ⟨T,ht,h⟩ := V.zero_path
    have clean := clean_safe J p true
    have good := (h _ (fun x _ => clean x)).mp ((ok _).mpr clean)
    have cover (s : Bool) : sites J s ⊆ T := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      by_contra hm
      have e (y : Bits n) := point_defect J p s i y
      simp only [(net J).forward_eq p 0] at e
      have hs := (ok (planted J p s i)).mp ((h _ (fun y hy => (e y).trans
        (if_neg (fun he : y = key J s i => hm (he ▸ hy))))).mpr good)
      exact zero_ne_one ((hs _).symm.trans ((e _).trans (if_pos rfl)))
    exact (card_le_card (union_subset (cover true) (cover false))).trans ht
  · intro fit
    obtain ⟨V,h⟩ := Gated.Scores.scan _ fit
    exact ⟨V,fun z => (h _).trans (score_support J p z).symm⟩

theorem singleton_tight (i : Fin n) :
    ((∃ V : Gated.Plan (arch {i} p 0) p 0, ∀ z, V.run z ↔ (family {i} p 0).Safe z) ↔ n ≤ p) ∧
    ((family {i} p 0).Fixed p ↔ 2*n-1 ≤ p) := by
  have hn : 0 < n := Nat.zero_lt_of_lt i.isLt
  constructor
  · change (∃ V, Gated.CertifiesZeroDefect _ (family {i} p 0) V) ↔ _
    rw [adaptive _ _ _ hn]; simp; omega
  · simpa only [Gated.DefectFamily.Fixed,card_singleton] using fixed {i} p
end Keys
end
end CircuitAudit
