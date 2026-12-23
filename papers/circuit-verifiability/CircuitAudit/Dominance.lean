import CircuitAudit.Comparison

namespace CircuitAudit
open Finset Network
noncomputable section
namespace Gated
variable {C : CircuitClass} (B : DefectFamily C) {p q : ℕ}

theorem condition_iff : (∃ V : Plan C p q, ∀ z, V.run z ↔ B.Safe z) ↔ Condition B p q := by
  refine ⟨?_,construct B⟩
  rintro ⟨V,ok⟩
  by_contra bad
  obtain ⟨z,u,x,h,e,_,_,hit⟩ := indistinguishable B bad V
  exact hit.ne' (((ok u).mp ((Plan.same_run e).mpr ((ok z).mpr h))) x)

/-- Fixed trace locations, with residual rows allowed to depend on polarity. -/
def Common (p q : ℕ) := ∃ T : Finset C.X, T.card ≤ p ∧
    ∀ s, (B.branch s).risk (C.hidden T) ≤ q

theorem common_suffices (hp : 0 < p) (h : Common B p q) : Condition B p q := by
  obtain ⟨T,ht,h⟩ := h
  by_cases hx : Nonempty C.X
  · obtain ⟨x⟩ := hx
    obtain ⟨y,hy⟩ : ∃ y, (T.erase y).card ≤ p-1 := by
      rcases T.eq_empty_or_nonempty with e|⟨y,hy⟩
      · exact ⟨x,by simp [e]⟩
      exact ⟨y,by rw [card_erase_of_mem hy]; omega⟩
    refine Or.inr (Or.inr ⟨hp,y,fun s => ((B.branch s).cuts_iff _ _ _).mpr ⟨_,hy,?_⟩⟩)
    exact (loss_mono (C.hidden_anti (show T ⊆ {y} ∪ T.erase y by intro z hz; simp; grind)) _).trans (h s)
  · exact Or.inl (fun s => loss_zero.mpr (fun _ _ => (B.branch s).mem_K.mpr fun x => (hx ⟨x⟩).elim))

theorem branch_necessary (h : Condition B p q) (s : Bool) : (B.branch s).CutCondition p q := by
  apply ((B.branch s).cut_iff _ _).mpr
  rcases h with h|⟨_,h⟩|⟨hp,x,h⟩
  · exact ⟨∅,by simp,by rw [C.hidden_empty,h]; simp⟩
  · obtain ⟨T,ht,hr⟩ := ((B.branch s).cuts_iff _ _ _).mp (h s)
    rw [empty_union] at hr
    exact ⟨T,ht,by omega⟩
  · obtain ⟨T,ht,hr⟩ := ((B.branch s).cuts_iff _ _ _).mp (h s)
    exact ⟨{x} ∪ T,by rw [singleton_union]; have := card_insert_le x T; omega,hr⟩
end Gated

namespace Network.Net
variable {n l m : ℕ} (N : Net n l m) (p q : ℕ)

def Dominates (s t : Bool) := (N.mixA s = 0 → N.mixA t = 0) ∧ (N.mixB s = 0 → N.mixB t = 0)

/-- Transfer a whole assignment, not just one witness, by rescaling the two banks. -/
theorem support_risk {s t : Bool} (h : N.Dominates s t) (T : Finset (Bits n)) :
    ((N.defects p q).branch t).risk ((N.circuit p q).hidden T) ≤
    ((N.defects p q).branch s).risk ((N.circuit p q).hidden T) := by
  let C := N.circuit p q
  obtain ⟨S,he,span⟩ := ((N.defects p q).branch t).coordinates (C.hidden T) _ le_rfl
  rw [← he]
  apply ((N.defects p q).branch s).spans_size
  intro z
  obtain ⟨w,hw,hz⟩ := span z
  let a := N.mixA t / N.mixA s
  let b := N.mixB t / N.mixB s
  have ea : N.mixA s * a = N.mixA t := by
    by_cases e : N.mixA s = 0
    · rw [e,h.1 e,zero_mul]
    exact mul_div_cancel₀ _ e
  have eb : N.mixB s * b = N.mixB t := by
    by_cases e : N.mixB s = 0
    · rw [e,h.2 e,zero_mul]
    exact mul_div_cancel₀ _ e
  refine ⟨(a • w.1,b • w.2),C.mem_hidden.mpr ?_,?_⟩
  · intro x hx
    obtain ⟨u,v⟩ := C.mem_hidden.mp hw x hx
    change C.left x w.1 = 0 at u
    change C.right x w.2 = 0 at v
    change C.left x (a • w.1) = 0 ∧ C.right x (b • w.2) = 0
    simp [u,v]
  · intro x hx
    rw [← hz x hx]
    change N.mixA s * (C.left x (a • w.1)) + N.mixB s * (C.right x (b • w.2)) =
      N.mixA t * C.left x w.1 + N.mixB t * C.right x w.2
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← mul_assoc,ea,eb]

theorem support_dominance (s : Bool) (h : ∀ t, N.Dominates s t) (hp : 0 < p) :
    (∃ V : Gated.Plan (N.circuit p q) p q, ∀ z, V.run z ↔ (N.defects p q).Safe z) ↔
      Gated.Common (N.defects p q) p q := by
  rw [Gated.condition_iff]
  refine ⟨fun ok => ?_,Gated.common_suffices _ hp⟩
  obtain ⟨T,ht,r⟩ := (((N.defects p q).branch s).cut_iff _ _).mp (Gated.branch_necessary _ ok s)
  exact ⟨T,ht,fun t => (N.support_risk p q (h t) T).trans r⟩

theorem trace_collapse (s : Bool) (h : ∀ t, N.Dominates s t) :
    (∃ V : Gated.Plan (N.circuit p 0) p 0, ∀ z, V.run z ↔ (N.defects p 0).Safe z) ↔
      (N.defects p 0).Fixed p := by
  refine ⟨?_,fun ⟨V,hv,_⟩ => ⟨V,hv⟩⟩
  rintro ⟨V,hv⟩
  have hc := Gated.clean_cover _ V hv s
  apply Gated.fixed_of_cover _ _ (V.seen_bound (Gated.signed s 1,0))
  intro t
  exact loss_zero.mp (Nat.eq_zero_of_le_zero ((N.support_risk p 0 (h t) _).trans (loss_zero.mpr hc).le))
/-- The reverse seed (1,1) on the two signed readouts returns the following
 linear functional on perturbations of the post-feature activations. -/
def pullback (z : Gated.File (N.circuit p q)) (a : Fin l → ℝ) (b : Fin m → ℝ) :=
  (∑ i, a i * z.2.1 i) + ∑ j, b j * z.2.2 j

theorem reverse_disclosure (x : Bits n) (z u : Gated.File (N.circuit p q))
    (h : Gated.trace z x = Gated.trace u x)
    (g : ∀ a b, N.pullback p q z a b = N.pullback p q u a b) : z = u := by
  refine Prod.ext (Prod.mk.inj h).1 (Prod.ext (funext fun i => ?_) (funext fun j => ?_))
  · simpa [pullback,Pi.single_apply,ite_mul] using g (Pi.single i 1) 0
  · simpa [pullback,Pi.single_apply,ite_mul] using g 0 (Pi.single j 1)
end Network.Net

namespace Keys
variable {n : ℕ} (J : Finset (Fin n)) (p : ℕ) (ε : ℝ)
def cross : Net n n n := {net J with mixB := fun s => if s then ε else 1}

theorem epsilon_collapse (he : 0 < ε) :
    ((∃ V : Gated.Plan ((cross J ε).circuit p 0) p 0, ∀ z, V.run z ↔ ((cross J ε).defects p 0).Safe z) ↔
      2*n-J.card ≤ p) ∧ (((cross J ε).defects p 0).Fixed p ↔ 2*n-J.card ≤ p) := by
  have dom (t : Bool) : (cross J ε).Dominates true t := by simp [Net.Dominates,cross,net,he.ne']
  rw [← (cross J ε).trace_collapse p true dom, and_self, ← union_size]
  constructor
  · rintro ⟨V,hv⟩
    let T := V.seen (Gated.signed true 1,0)
    have hc := Gated.clean_cover _ V hv true
    have cover (s : Bool) : sites J s ⊆ T := by
      intro x hx
      by_contra miss
      let w := load J p 0 s (fun y => if y = x then 1 else 0)
      have hw : w ∈ (arch J p 0).hidden T := by
        apply (mem_hidden_iff _ _ _ _ _).mpr
        intro t y hy
        simp [w,load_spec,show y ≠ x from fun e => miss (e ▸ hy)]
      have hz := (((cross J ε).defects p 0).branch true).mem_K.mp (hc hw) x
      have e : (mode J p 0 true).gap x w + ε * (mode J p 0 false).gap x w = 0 := by
        change 1 * (arch J p 0).a x w + ε * (arch J p 0).b x w = 0 at hz
        change 1 * (arch J p 0).a x w + 0 * (arch J p 0).b x w + ε *
          (0 * (arch J p 0).a x w + 1 * (arch J p 0).b x w) = 0
        simpa using hz
      cases s <;> simp [w,load_spec,hx,he.ne'] at e
    exact (card_le_card (union_subset (cover true) (cover false))).trans (V.seen_bound _)
  · intro fit
    suffices h : ((cross J ε).defects p 0).Fixed p from h.imp fun _ hv => hv.1
    apply Gated.fixed_of_cover _ _ fit
    intro s w hw
    apply (((cross J ε).defects p 0).branch s).mem_K.mpr
    intro x
    have z (t : Bool) : (mode J p 0 t).gap x w = 0 := by
      by_cases ht : x ∈ sites J t
      · exact (mode J p 0 t).gap_hidden hw (by cases t <;> simp [ht])
      exact zero_off _ _ _ _ _ ht
    have a := z true
    have b := z false
    change 1 * (arch J p 0).a x w + 0 * (arch J p 0).b x w = 0 at a
    change 0 * (arch J p 0).a x w + 1 * (arch J p 0).b x w = 0 at b
    simp only [one_mul,zero_mul,add_zero,zero_add] at a b
    change (cross J ε).mixA s * (arch J p 0).a x w + (cross J ε).mixB s * (arch J p 0).b x w = 0
    simp [a,b]
end Keys
end
end CircuitAudit
