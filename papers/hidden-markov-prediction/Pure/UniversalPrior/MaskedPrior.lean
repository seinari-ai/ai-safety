import Pure.UniversalPrior.MaskedStable
import Pure.UniversalPrior.MaskedGeometry

namespace UniversalPrior.Masked
open Weak
open MeasureTheory Filter
open scoped Classical
variable {W : System} {G : Check} {a : Program} {b : PayCheck} {i : ℕ} {v : Round} {j : ℕ} {h : Mask}

private theorem prior_loss {q c : List Word} {l : List Mask} {x : Word} (hf : fit W (i,v,q,c,l,x) 8) :
    mass W (Weak.cyl x \ sclear W i l) ≤ W.slack i/8 * mass W (Weak.cyl x) := by
  have ha : mass W (Weak.cyl x \ sclear W i l) + mass W (Weak.cyl x ∩ sclear W i l) = mass W (Weak.cyl x) :=
    measureReal_sdiff_add_inter (closed_sclear W i l).measurableSet
  have ht : (1-W.slack i/8)*mass W (Weak.cyl x) ≤ mass W (Weak.cyl x ∩ sclear W i l) :=
    hf.2.trans (measureReal_mono (fun _ h => ⟨h.2,h.1.2⟩))
  linarith only [ha,ht]

theorem smask_of_pos (hh : h ∈ permanent (sreplay W G a b) i v j) (hp : 0 < W.μ h.1) :
    mass W (masked h) ≤ W.slack i/16 * mass W (Weak.cyl h.1) := by
  obtain ⟨t,ht⟩ := (permanent_mem hh).exists
  obtain ⟨s,_,_,hi⟩ := sslot_origin ht
  let A := fun k => {α | ∃ g ∈ sslots (sreplay W G a b i v s).2 k, α ∈ Weak.cyl g.1}
  have hA (k : ℕ) : mass W (A k) ≤ 1/(2:ℝ)^exponent W i v k := by
    by_cases he : ∃ g, g ∈ sslots (sreplay W G a b i v s).2 k
    · obtain ⟨g,hg⟩ := he
      refine le_trans ?_ (chunk_bound W (sslot_shape hg).1)
      refine measureReal_mono ?_
      rintro α ⟨f,hf,hα⟩
      rw [batch_one (sslot_one _ _ _ _ _ _ _ _) hg] at hf
      rwa [List.mem_singleton.mp hf] at hα
    · have h0 : A k = ∅ := Set.eq_empty_of_forall_notMem fun _ ⟨g,hg,_⟩ => he ⟨g,hg⟩
      rw [h0]; simp [mass]
  have sub : masked h ⊆ ⋃ n : ℕ, A (j+1+n) := by
    rintro α ⟨x,hx,hα⟩
    rw [(install_shape hi).2.2.2] at hx
    obtain ⟨k,hk,g,hg,rfl⟩ := mem_lowerChunks.mp hx
    exact Set.mem_iUnion.mpr ⟨k-(j+1),by rw [Nat.add_sub_of_le hk]; exact ⟨g,mem_sslots.mpr hg,hα⟩⟩
  exact (measureReal_mono sub).trans (geometric_budget W i v (j+1) (sslot_shape ht).1 hp A hA)

theorem smask (hG : Guard W G) (hh : h ∈ permanent (sreplay W G a b) i v j) :
    mass W (masked h) ≤ W.slack i/16 * mass W (Weak.cyl h.1) := by
  obtain ⟨_,ht⟩ := (permanent_mem hh).exists
  obtain ⟨_,_,_,hi⟩ := sslot_origin ht
  exact smask_of_pos hh (install_fit hG hi).1

theorem sprior (hG : Guard W G) (hh : h ∈ permanent (sreplay W G a b) i v j) :
    mass W (sprevious W (permanent (sreplay W G a b)) i v j ∩ domain h) ≤ W.slack i/8 * mass W (Weak.cyl h.1) := by
  obtain ⟨t,ht⟩ := (permanent_mem hh).exists
  obtain ⟨s,_,he,hi⟩ := sslot_origin ht
  refine le_trans (measureReal_mono ?_) (prior_loss (install_fit hG hi))
  rintro α ⟨⟨k,hk,hbad⟩,hα⟩
  refine ⟨hα.1,fun hc => hbad (fun g hg hb => ?_)⟩
  obtain ⟨u,⟨hu,gu⟩,hsu⟩ := (((permanent_mem hh).and (permanent_mem hg)).and (eventually_ge_atTop s)).exists
  rcases (sslot_distinct gu hu hk.ne).lt_or_gt with hlt|hlt
  · have hgs := sslot_trace hsu gu (hlt.trans_eq he)
    exact hc g (mem_higher.mpr ⟨k,hk,mem_sslots.mp hgs⟩) hb
  · exact hb.2 ⟨h.1,sslot_mask gu hu hk hlt,hα.1⟩

#print axioms smask
#print axioms sprior

end UniversalPrior.Masked
