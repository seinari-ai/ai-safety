import Pure.UniversalPrior.SchnorrReplay

/-! Divergent requests can oscillate forever. The final batch records a
nonempty slot exactly if it is eventually fixed, not at its first appearance. -/
namespace UniversalPrior.Weak
open Filter
open scoped Classical

noncomputable def permanent (r : SRecord) : SBatches := fun i v j =>
  if h : ∃ l : List Mask, ∀ᶠ t in atTop, sslots (r i v t).2 j = l then h.choose else []

variable {r : SRecord} {i : ℕ} {v : Round} {j : ℕ} {h : Mask}

theorem permanent_eq {l : List Mask} (he : ∀ᶠ t in atTop, sslots (r i v t).2 j = l) :
    permanent r i v j = l := by
  have ex : ∃ l : List Mask, ∀ᶠ t in atTop, sslots (r i v t).2 j = l := ⟨l,he⟩
  rw [permanent,dif_pos ex]
  obtain ⟨_,hg,hf⟩ := (ex.choose_spec.and he).exists
  exact hg.symm.trans hf

theorem permanent_mem (hh : h ∈ permanent r i v j) :
    ∀ᶠ t in atTop, h ∈ sslots (r i v t).2 j := by
  unfold permanent at hh
  split at hh
  next he => exact he.choose_spec.mono (fun _ ht => ht.symm ▸ hh)
  next => simp at hh

end UniversalPrior.Weak
