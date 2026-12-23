import Pure.UniversalPrior.WeakEnum
import Pure.UniversalPrior.WeakSurvivors

/-! Fusion through positive traces on an arbitrary closed set H. At stage i
avoid the ith effective null intersection, then force the ith event. The
trace need not be effectively closed; its ambient condition always is. -/
namespace UniversalPrior.Weak
open MeasureTheory Primrec Atomless

theorem coded_inter {P Q} (hp : ClosedCode P) (hq : ClosedCode Q) :
    ClosedCode (P ∩ Q) := by
  obtain ⟨U,hu,rfl⟩ := hp
  obtain ⟨V,hv,rfl⟩ := hq
  refine ⟨_,re_or hu hv,?_⟩
  rw [← Set.compl_union]
  congr 1
  ext α
  simp [opens,or_and_right,exists_or]

theorem coded_cyl (x : Word) : ClosedCode (cyl x) := by
  refine ⟨fun w => w.length = x.length ∧ w ≠ x,
    re_prim ((Primrec.eq.comp list_length (const x.length)).and
      (Primrec.eq.comp Primrec.id (const x)).not),?_⟩
  ext α
  change pref α x.length = x ↔ ¬ ∃ w : Word, (w.length = x.length ∧ w ≠ x) ∧ pref α w.length = w
  constructor
  · rintro he ⟨w,⟨hl,hn⟩,hw⟩
    rw [hl,he] at hw
    exact hn hw.symm
  · intro h
    by_contra hn
    have hl : (pref α x.length).length = x.length := List.length_ofFn
    exact h ⟨_,⟨hl,hn⟩,by rw [hl]⟩

theorem coded_univ : ClosedCode Set.univ := by
  refine ⟨fun w => w ≠ w, re_prim (Primrec.eq.comp Primrec.id Primrec.id).not,?_⟩
  ext; simp [opens]

namespace Relative
variable (ν : Measure Path) [IsProbabilityMeasure ν]

def WeakTwo (α : Path) : Prop := ∀ U : ℕ → Word → Prop,
  REPred (fun z : ℕ × Word => U z.1 z.2) → ν.real (⋂ n, opens (U n)) = 0 →
  ∃ n, α ∉ opens (U n)

private abbrev Condition (C : Set Path → Prop) (H : Set Path) := {Q : Set Path // C Q ∧ 0 < ν.real (Q ∩ H)}

private theorem avoid {C : Set Path → Prop} (cap : ∀ {P Q}, C P → C Q → C (P ∩ Q)) {H : Set Path} (Q : Condition ν C H) (U : ℕ → Set Path)
    (he : ∀ n, C (U n)ᶜ) : ∃ R : Condition ν C H, R.val ⊆ Q.val ∧
      (ν.real (⋂ n, U n) = 0 → ∀ α ∈ R.val, ∃ n, α ∉ U n) := by
  by_cases hz : ν.real (⋂ n, U n) = 0
  · let A := fun n => (Q.val ∩ (U n)ᶜ) ∩ H
    have ex : ∃ n, 0 < ν.real (A n) := by
      by_contra! hn
      have h0 : ν (⋃ n, A n) = 0 := measure_iUnion_null_iff.mpr fun n =>
        (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (le_antisymm (hn n) measureReal_nonneg)
      have sub : Q.val ∩ H ⊆ (⋂ n, U n) ∪ ⋃ n, A n := by
        rintro α ⟨hq,hh⟩
        refine or_iff_not_imp_left.mpr fun h => ?_
        simp only [Set.mem_iInter,not_forall] at h
        obtain ⟨n,hn⟩ := h
        exact Set.mem_iUnion.mpr ⟨n,⟨hq,hn⟩,hh⟩
      have hl := Q.property.2.trans_le ((measureReal_mono sub).trans (measureReal_union_le _ _))
      rw [hz,Measure.real,h0] at hl
      simp at hl
    obtain ⟨n,hn⟩ := ex
    exact ⟨⟨_,cap Q.property.1 (he n),hn⟩,Set.inter_subset_left,
      fun _ _ h => ⟨n,h.2⟩⟩
  · exact ⟨Q,Set.Subset.rfl,fun h => (hz h).elim⟩

/-- Force countably many events and avoid each null test by positive closed refinements. -/
theorem force_family {C : Set Path → Prop} (closed : ∀ {Q}, C Q → IsClosed Q)
    (base : C Set.univ) (cap : ∀ {P Q}, C P → C Q → C (P ∩ Q))
    (U : ℕ → ℕ → Set Path) (hs : ∀ i n, C (U i n)ᶜ) {H : Set Path} (hc : IsClosed H) (hm : 0 < ν.real H)
    (E : ℕ → Path → Prop) (hj : ∀ Q, C Q → 0 < ν.real (Q ∩ H) →
      ∀ i, ∃ R, C R ∧ R ⊆ Q ∧ 0 < ν.real (R ∩ H) ∧ ∀ α ∈ R ∩ H, E i α) :
    ∃ α ∈ H, (∀ i, ν.real (⋂ n, U i n) = 0 → ∃ n, α ∉ U i n) ∧ ∀ i, E i α := by
  have step (i : ℕ) (Q : Condition ν C H) : ∃ R : Condition ν C H, R.val ⊆ Q.val ∧
      (ν.real (⋂ n, U i n) = 0 → ∀ α ∈ R.val, ∃ n, α ∉ U i n) ∧
      ∀ α ∈ R.val ∩ H, E i α := by
    obtain ⟨T,ht,ha⟩ := avoid ν cap Q (U i) (hs i)
    obtain ⟨R,hr,sub,pos,hj'⟩ := hj T.val T.property.1 T.property.2 i
    exact ⟨⟨R,hr,pos⟩,sub.trans ht,fun h α hα => ha h α (sub hα),hj'⟩
  choose advance hn using step
  let initial : Condition ν C H := ⟨Set.univ,base,by simpa using hm⟩
  let Q : ℕ → Condition ν C H := Nat.rec initial advance
  let T := fun i => (Q i).val ∩ H
  have hd (i) : T (i+1) ⊆ T i := fun _ h => ⟨(hn i (Q i)).1 h.1,h.2⟩
  have hp (i) : (T i).Nonempty := by
    have h : 0 < ν.real (T i) := (Q i).property.2
    rw [Set.nonempty_iff_ne_empty]; intro eq; simp [eq,Measure.real] at h
  have ht (i) : IsClosed (T i) := (closed (Q i).property.1).inter hc
  obtain ⟨α,hα⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed T hd hp
    (ht 0).isCompact ht
  have h := Set.mem_iInter.mp hα
  refine ⟨α,(h 0).2,?_,fun i => (hn i (Q i)).2.2 α (h (i+1))⟩
  exact fun i hz => (hn i (Q i)).2.1 hz α (h (i+1)).1

/-- Extra tests may have different codes from the uniformly effectively open
weak-2 tests. Both must allow component complements among the refinements. -/
theorem force_refinements {C : Set Path → Prop} (closed : ∀ {Q}, C Q → IsClosed Q)
    (base : C Set.univ) (cap : ∀ {P Q}, C P → C Q → C (P ∩ Q))
    (emb : ∀ {Q}, ClosedCode Q → C Q) {S : Set (ℕ → Set Path)} (hs : S.Countable)
    (comp : ∀ U ∈ S, ∀ n, C (U n)ᶜ) {H : Set Path} (hc : IsClosed H) (hm : 0 < ν.real H)
    (E : ℕ → Path → Prop) (hj : ∀ Q, C Q → 0 < ν.real (Q ∩ H) →
      ∀ i, ∃ R, C R ∧ R ⊆ Q ∧ 0 < ν.real (R ∩ H) ∧ ∀ α ∈ R ∩ H, E i α) :
    ∃ α ∈ H, WeakTwo ν α ∧ (∀ U ∈ S, ν.real (⋂ n, U n) = 0 → ∃ n, α ∉ U n) ∧ ∀ i, E i α := by
  obtain ⟨V,he,all⟩ := enumerate (ℕ × Word)
  let U := fun i n w => V i (n,w)
  have hre (i n) : REPred (U i n) := re_pull (P := fun z : ℕ × ℕ × Word => V z.1 z.2)
    (f := fun w : Word => (i,n,w)) he ((const i).pair ((const n).pair .id))
  let F := fun i n => opens (U i n)
  obtain ⟨G,hG⟩ := ((Set.countable_range F).union hs).exists_eq_range
    ⟨F 0,Or.inl (Set.mem_range_self 0)⟩
  have cg (i n) : C (G i n)ᶜ := by
    have hi : G i ∈ Set.range F ∪ S := hG.symm ▸ Set.mem_range_self i
    rcases hi with ⟨j,hj'⟩|hi
    · rw [← hj']; exact emb ⟨_,hre j n,rfl⟩
    · exact comp _ hi n
  obtain ⟨α,hα,hg,he⟩ := force_family ν closed base cap G cg hc hm E hj
  have avoid' (A) (ha : A ∈ Set.range F ∪ S) : ν.real (⋂ n, A n) = 0 → ∃ n, α ∉ A n := by
    rw [hG] at ha; obtain ⟨i,rfl⟩ := ha; exact hg i
  refine ⟨α,hα,?_,fun A ha => avoid' A (.inr ha),he⟩
  intro W hw hz
  obtain ⟨i,_,eq⟩ := all (fun z => W z.1 z.2) hw 0
  have heq : U i = W := by funext n w; exact congrFun eq (n,w)
  rw [← heq] at hz ⊢
  exact avoid' (F i) (.inl (Set.mem_range_self i)) hz

/-- Cylinder witnesses give positive closed refinements by restriction. -/
theorem force_extra {C : Set Path → Prop} (closed : ∀ {Q}, C Q → IsClosed Q)
    (base : C Set.univ) (cap : ∀ {P Q}, C P → C Q → C (P ∩ Q)) (cy : ∀ x, C (cyl x))
    (emb : ∀ {Q}, ClosedCode Q → C Q) {S : Set (ℕ → Set Path)} (hs : S.Countable)
    (comp : ∀ U ∈ S, ∀ n, C (U n)ᶜ) {H : Set Path} (hc : IsClosed H) (hm : 0 < ν.real H)
    (E : ℕ → Path → Prop) (hj : ∀ Q, C Q → 0 < ν.real (Q ∩ H) →
      ∀ i, ∃ x, 0 < ν.real ((Q ∩ H) ∩ cyl x) ∧ ∀ α ∈ H ∩ cyl x, E i α) :
    ∃ α ∈ H, WeakTwo ν α ∧ (∀ U ∈ S, ν.real (⋂ n, U n) = 0 → ∃ n, α ∉ U n) ∧ ∀ i, E i α := by
  apply force_refinements ν closed base cap emb hs comp hc hm E
  intro Q hq hp i
  obtain ⟨x,hx,he⟩ := hj Q hq hp i
  exact ⟨_,cap hq (cy x),Set.inter_subset_left,by rwa [Set.inter_right_comm],
    fun α hα => he α ⟨hα.2,hα.1.2⟩⟩

end Relative

/-- Force countably many events while meeting every weak 2-randomness requirement. -/
theorem force_events {H : Set Path} (hc : IsClosed H) (hm : 0 < mass H)
    (E : ℕ → Path → Prop) (hj : ∀ Q, ClosedCode Q → 0 < mass (Q ∩ H) →
      ∀ i, ∃ x, 0 < mass ((Q ∩ H) ∩ cyl x) ∧ ∀ α ∈ H ∩ cyl x, E i α) :
    ∃ α ∈ H, WeakTwo α ∧ ∀ i, E i α := by
  obtain ⟨α,hα,hw,_,he⟩ := Relative.force_extra coin code_closed coded_univ coded_inter coded_cyl
    (fun h => h) Set.countable_empty (by simp) hc hm E hj
  exact ⟨α,hα,hw,he⟩

/-- Recurring uniform events on positive subcylinders admit a weakly 2-random witness. -/
theorem fusion {H : Set Path} (J : Path → ℕ → Prop) (hc : IsClosed H) (hm : 0 < mass H)
    (hj : ∀ Q, ClosedCode Q → 0 < mass (Q ∩ H) → ∀ N : ℕ, ∃ x : Word,
      0 < mass ((Q ∩ H) ∩ cyl x) ∧ ∃ n ≥ N, ∀ α ∈ H ∩ cyl x, J α n) :
    ∃ α, WeakTwo α ∧ ∀ N : ℕ, ∃ n ≥ N, J α n := by
  let E := fun (i : ℕ) (α : Path) => ∃ n ≥ i, J α n
  have h (Q) (hq : ClosedCode Q) (hp : 0 < mass (Q ∩ H)) (i) :
      ∃ x, 0 < mass ((Q ∩ H) ∩ cyl x) ∧ ∀ α ∈ H ∩ cyl x, E i α := by
    obtain ⟨x,hx,n,hn,ha⟩ := hj Q hq hp i
    exact ⟨x,hx,fun α hα => ⟨n,hn,ha α hα⟩⟩
  obtain ⟨α,_,hw,ha⟩ := force_events hc hm E h
  exact ⟨α,hw,ha⟩

theorem forcing {H : Set Path} {r : Word → ℝ} (hc : IsClosed H) (hm : 0 < mass H)
    (hj : Recurrent H r) : ∃ α, WeakTwo α ∧ Jumps r α :=
  fusion (fun α n => r (pref α n) = 1/2 ∧ r (pref α (n+1)) = 1) hc hm hj

#print axioms fusion
#print axioms forcing
end UniversalPrior.Weak
