import Pure.UniversalPrior.HiddenThreshold

/-! Exact classes of decision problems induced by hidden presentations.
The same ladder realizes every strict rational threshold below one. -/
namespace UniversalPrior.Hidden
open Atomless Primrec
open scoped Classical

section Exact
variable {S : Type} [Fintype S] [Primcodable S] (c : ℕ → Chain S)

theorem branch_computable (hi : ComputablePred (fun z : ℕ × S => 0 < (c z.1).initial z.2))
    (he : ComputablePred (fun z : ℕ × S × Bool × S => 0 < (c z.1).step z.2.1 z.2.2.1 z.2.2.2)) :
    ComputablePred (fun x => Branch (c x)) := by
  obtain ⟨F,hF⟩ := reps c
  let P := fun x (d : F) => ∀ i, diagram d.val i ↔ diagram (c x) i
  have pr (d : F) : REPred (fun x => P x d) := by
    apply nested; intro i
    have h : ComputablePred (fun x => diagram (c x) i) := by
      rcases i with t | ⟨s,b,t⟩
      · exact (hi.decide.comp (Computable.id.pair (Computable.const t))).computablePred
      · exact (he.decide.comp (Computable.id.pair (Computable.const (s,b,t)))).computablePred
    by_cases e : diagram d.val i
    · exact h.to_re.of_eq fun _ => by simp [e]
    · exact h.not.to_re.of_eq fun _ => by simp [e]
  have lift (B : Prop → Prop) : REPred (fun x => B (Branch (c x))) := by
    have a (d : F) : REPred (fun x => B (Branch d.val) ∧ P x d) := by
      by_cases h : B (Branch d.val)
      · exact (pr d).of_eq fun _ => by simp [h]
      · exact (re_prim (Primrec.eq.comp (const true) (const false))).of_eq fun _ => by simp [h]
    refine (someOf (P := fun x (d : F) => B (Branch d.val) ∧ P x d) a).of_eq fun x => ?_
    have e (d : F) (h : P x d) : Branch d.val = Branch (c x) :=
      propext (same_branch _ _ (fun t => h (.inl t)) (fun s b t => h (.inr (s,b,t))))
    constructor
    · rintro ⟨d,h,p⟩; rwa [← e d p]
    · intro h; obtain ⟨d,hd,eq⟩ := hF x
      have p : P x ⟨d,hd⟩ := fun i => iff_of_eq (congrFun eq i)
      exact ⟨_,(e _ p).symm ▸ h,p⟩
  exact ComputablePred.computable_iff_re_compl_re.mpr ⟨lift id,lift Not⟩

theorem rational_computable {p : ℕ × S → Q} {q : ℕ × S × Bool × S → Q}
    (hp : Computable p) (hq : Computable q)
    (hi : ∀ x t, (c x).initial t = val (p (x,t)))
    (he : ∀ x s b t, (c x).step s b t = val (q (x,s,b,t))) :
    ComputablePred (fun x => Branch (c x)) := by
  have pos : ComputablePred (fun u : Q => 0 < val u) := by
    refine ((nat_lt.comp (const 0) fst).of_eq fun z => ?_).computablePred
    rw [val,lt_div_iff₀ (by positivity),zero_mul]; norm_cast
  exact branch_computable c ((pos.decide.comp hp).computablePred.of_eq fun z => by rw [hi])
    ((pos.decide.comp hq).computablePred.of_eq fun z => by rw [he])
end Exact

variable {A : ℕ → Prop} (n : ℕ)

theorem branch_class : Level (2*n+1) A ↔
    ∃ c : ℕ → Chain (Fin (n+1)), NamedRational c ∧ ∀ x, Branch (c x) ↔ A x := by
  refine ⟨realize,?_⟩
  rintro ⟨c,hc,h⟩
  have h' := branch_level c hc.init hc.step
  rw [Fintype.card_fin,show 2*(n+1)-1 = 2*n+1 by omega,show (fun x => Branch (c x)) = A from funext fun x => propext (h x)] at h'
  exact h'

theorem diffuse_class (q : Q) (hq : val q < 1) : Level (2*n+1) A ↔
    ∃ c : ℕ → Chain (Fin (n+1)), NamedRational c ∧ ∀ x, val q < diffuse (c x) ↔ A x := by
  constructor
  · intro h; obtain ⟨c,hc,eq⟩ := realize h
    refine ⟨c,hc,fun x => ?_⟩
    rw [single_diffuse _ (hc.single x),← eq x]; split <;> rename_i hh <;> simp [hh,hq,(val_nonneg q).not_gt]
  · rintro ⟨c,hc,h⟩
    have h' := diffuse_level c hc.init hc.step q
    rw [Fintype.card_fin,show 2*(n+1)-1 = 2*n+1 by omega,
      show (fun x => val q < diffuse (c x)) = A from funext fun x => propext (h x)] at h'
    exact h'

#print axioms branch_computable
#print axioms rational_computable
#print axioms branch_class
#print axioms diffuse_class
end UniversalPrior.Hidden
