import Pure.UniversalPrior.Weak
namespace UniversalPrior.Weak
open Primrec Atomless Nat.Partrec.Code
open scoped Classical

theorem enumerate (X : Type) [Primcodable X] : ∃ U : ℕ → X → Prop,
    REPred (fun z : ℕ × X => U z.1 z.2) ∧ ∀ V : X → Prop, REPred V →
      ∀ N : ℕ, ∃ i ≥ N, U i = V := by
  let U := fun (i : ℕ) (x : X) => (eval (Denumerable.ofNat Nat.Partrec.Code i.unpair.1) (Encodable.encode x)).Dom
  refine ⟨U,?_,?_⟩
  · refine re_iff_prim_witness.mpr ⟨_,option_isSome.comp (primrec_evaln.comp
      ((snd.pair ((Primrec.ofNat _).comp (fst.comp (unpair.comp (fst.comp fst))))).pair
        (Primrec.encode.comp (snd.comp fst)))),?_⟩
    intro z
    simp only [U,Part.dom_iff_mem,evaln_complete,Option.isSome_iff_exists,Option.mem_def]
    exact exists_comm
  · intro V hv N
    obtain ⟨c,hc⟩ := exists_code.mp hv
    refine ⟨_,Nat.right_le_pair (Encodable.encode c) N,?_⟩
    funext x
    apply propext
    simp [U,hc,Part.dom_iff_mem]

theorem complete : ∃ (P : ℕ → Set Path) (U : ℕ → Word → Prop), Complete P ∧
    REPred (fun z : ℕ × Word => U z.1 z.2) ∧ ∀ i, P i = (opens (U i))ᶜ := by
  obtain ⟨U,hu,all⟩ := enumerate Word
  refine ⟨fun i => (opens (U i))ᶜ,U,⟨fun i => ⟨U i,re_pull (P := fun z : ℕ × Word => U z.1 z.2) (f := fun x : Word => (i,x)) hu ((const i).pair .id),rfl⟩,?_⟩,hu,fun _ => rfl⟩
  rintro _ ⟨V,hv,rfl⟩ N
  obtain ⟨i,hi,eq⟩ := all V hv N
  exact ⟨i,hi,by simp only [eq]⟩

end UniversalPrior.Weak
