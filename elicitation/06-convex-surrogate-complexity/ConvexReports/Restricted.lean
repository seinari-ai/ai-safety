import ConvexReports.Domain

/-!
# Lower bounds allow all nonempty convex report domains

The upper and lower classes can differ. Upper constructions use everywhere
finite convex losses. A lower bound excludes even losses restricted to a
lower-dimensional, unbounded, open or partially open convex set.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports

variable {Y I A E F U V : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : I → Vector Y} {Γ : I → Set A}

/-- Transport both notions of correctness along a surjection on reports. -/
theorem pullback {L : Loss Y U} {ψ : U → A} (f : V → U) (hf : Function.Surjective f)
    (h : Indirect P Γ L ψ ∨ Calibrated P Γ L ψ) :
    Indirect P Γ (fun y => L y ∘ f) (ψ ∘ f) ∨ Calibrated P Γ (fun y => L y ∘ f) (ψ ∘ f) := by
  rcases h with he|hc
  · left
    intro i
    obtain ⟨⟨x,hx⟩,hi⟩ := he i
    obtain ⟨v,rfl⟩ := hf x
    refine ⟨⟨v,fun u => hx (f u)⟩,fun u hu => hi (f u) (fun w => ?_)⟩
    obtain ⟨r,rfl⟩ := hf w
    exact hu r
  · right
    intro i
    obtain ⟨⟨b,hb⟩,x,ε,hε,hi⟩ := hc i
    obtain ⟨v,rfl⟩ := hf x
    refine ⟨⟨b,?_⟩,v,ε,hε,fun u => hi (f u)⟩
    rintro _ ⟨u,rfl⟩
    exact hb (mem_range_self (f u))

open Domain in
/-- Feasibility by either criterion on any convex subset of `E`. -/
def Via (P : I → Vector Y) (Γ : I → Set A) (E : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E] : Prop :=
  ∃ (S : Set E) (L : Loss Y E) (ψ : S → A), Sections S L ∧
    (Indirect P Γ (within S L) ψ ∨ Calibrated P Γ (within S L) ψ)

namespace Via

theorem full (h : ElicitsVia P Γ E ∨ CalibratesVia P Γ E) : Via P Γ E := by
  have hs : Function.Surjective (Subtype.val : ↥(univ : Set E) → E) :=
    fun x => ⟨⟨x,mem_univ _⟩,rfl⟩
  rcases h with ⟨L,ψ,hL,he⟩|⟨L,ψ,hL,hc⟩
  · exact ⟨univ,L,ψ ∘ Subtype.val,⟨univ_nonempty,convex_univ,hL⟩,
      pullback _ hs (.inl he)⟩
  · exact ⟨univ,L,ψ ∘ Subtype.val,⟨univ_nonempty,convex_univ,hL⟩,
      pullback _ hs (.inr hc)⟩

theorem restrict {J : Type*} (h : Via P Γ E) (f : J → I) :
    Via (fun j => P (f j)) (fun j => Γ (f j)) E := by
  obtain ⟨S,L,ψ,hL,hh⟩ := h
  exact ⟨S,L,ψ,hL,hh.imp (fun he j => he (f j)) (fun hc j => hc (f j))⟩

theorem rebase (h : Via P Γ E) (e : E ≃ₗ[ℝ] F) : Via P Γ F := by
  obtain ⟨S,L,ψ,hL,hh⟩ := h
  let T : Set F := e.symm ⁻¹' S
  let f (x : T) : S := ⟨e.symm x,x.property⟩
  have hs : Function.Surjective f := fun x =>
    ⟨⟨e x.val,by simp [T]⟩,Subtype.ext (e.symm_apply_apply x.val)⟩
  have ht : Convex ℝ T := hL.convex.linear_preimage e.symm.toLinearMap
  refine ⟨T,fun y => L y ∘ e.symm,ψ ∘ f,⟨?_,ht,?_⟩,pullback f hs hh⟩
  · obtain ⟨x,hx⟩ := hL.inhabited
    exact ⟨e x,by simpa [T]⟩
  intro y
  refine ⟨ht,fun u hu v hv a b ha hb hab => ?_⟩
  simp only [Function.comp_apply,map_add,map_smul]
  exact (hL.section_convex y).2 (show e.symm u ∈ S from hu)
    (show e.symm v ∈ S from hv) ha hb hab

end Via
end ConvexReports
