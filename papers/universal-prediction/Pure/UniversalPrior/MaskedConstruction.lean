import Pure.UniversalPrior.MaskedPrior
import Pure.UniversalPrior.MaskedMenu
import Pure.UniversalPrior.MaskedCharge

/-! The certified guard enters the replay as an ordinary Boolean function.
The proof of coverage, rather than the algorithm, uses true oracle stages. -/
namespace UniversalPrior.Masked
open Weak Filter
open scoped Classical

theorem assembled {W : System} {G : Check} (hG : Guard W G) {M : Word → ℝ} {a : Program} {b : PayCheck}
    (hs : Sound a) (hb : ∀ z : ℕ × Round × Word, charge W M z.1 z.2.1 z.2.2 ↔ ∃ k, b (z,k) = true) :
    SReady W M a (strials W (sreplay W G a b)) (scuts (sreplay W G a b)) (permanent (sreplay W G a b)) := by
  refine ⟨slegal W G a b,?_,?_,?_,?_,?_,fun _ _ _ _ hh => smask hG hh,fun _ _ _ _ hh _ he => permanent_high hG hh he,
    fun _ _ _ _ hh => sprior hG hh,fun _ _ _ _ he _ hx _ hp hd => permanent_found hG hs he hx hp hd,
    spermanent_survived hb⟩
  · intro i v y hy
    obtain ⟨_,_,_,_,_,⟨k,_,hk⟩,_⟩ := scut_witness hy
    exact (hb (i,v,y)).mpr ⟨k,hk⟩
  · intro i v j
    unfold permanent
    split
    next he =>
      obtain ⟨t,ht⟩ := he.choose_spec.exists
      rw [← ht]; exact sslot_one _ _ _ _ _ _ _ _
    next => simp
  all_goals
    intro i v j h hh
    obtain ⟨_,ht⟩ := (permanent_mem hh).exists
    obtain ⟨s,_,he,hi⟩ := sslot_origin ht
  · exact sslot_shape ht
  · exact he.symm ▸ stamp_dvd W i s
  · exact (install_fit hG hi).1

#print axioms assembled
end UniversalPrior.Masked
