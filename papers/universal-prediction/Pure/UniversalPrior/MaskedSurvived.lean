import Pure.UniversalPrior.MaskedLegal

namespace UniversalPrior.Masked
open Weak
open Filter
variable {W : System} {G : Check} {a : Program} {b : PayCheck} {i : ℕ} {v : Round} {j : ℕ} {h : Mask}

theorem earlier_permanent (W : System) (G : Check) (a : Program) (b : PayCheck) (i : ℕ) (v : Round) (d : ℕ) :
    ∀ᶠ t in atTop, ∀ z ∈ (sreplay W G a b i v t).2, z.2.2.1 < d → z.2 ∈ permanent (sreplay W G a b) i v z.1 := by
  let r := sreplay W G a b
  have bound : d ≤ stampAt W i d := stamp_ge W i d
  have point (z : ℕ × Mask) : ∀ᶠ t in atTop, z ∈ (r i v t).2 → z.2.2.1 < d →
      z.2 ∈ permanent r i v z.1 := by
    by_cases always : ∀ s ≥ d, z.2 ∈ sslots (r i v s).2 z.1
    · have eq : ∀ᶠ t in atTop, sslots (r i v t).2 z.1 = [z.2] :=
        (eventually_ge_atTop d).mono fun t ht => batch_one (sslot_one _ _ _ _ _ _ _ _) (always t ht)
      exact Eventually.of_forall fun _ _ _ => by rw [permanent_eq eq]; simp
    · push Not at always
      obtain ⟨s,hs,miss⟩ := always
      exact (eventually_ge_atTop s).mono fun t ht hz hd =>
        (miss (sslot_trace ht (mem_sslots.mpr hz) (hd.trans_le (hs.trans (stamp_ge W i s))))).elim
  have all := (eventually_all_finite (r i v d).2.finite_toSet).mpr (fun z _ => point z)
  filter_upwards [all,eventually_ge_atTop d] with t ht htd
  intro z hz hd
  exact ht z (mem_sslots.mp (sslot_trace htd (mem_sslots.mpr hz) (hd.trans_le bound))) hz hd

private theorem eventual_eligibility (hh : h ∈ permanent (sreplay W G a b) i v j)
    {α : Path} (ha : α ∈ sremnant W (scuts (sreplay W G a b)) (permanent (sreplay W G a b)) i v ∩ domain h) :
    ∀ᶠ t in atTop, h ∈ sslots (sreplay W G a b i v t).2 j ∧ seligible W i v (sreplay W G a b i v t).1
      ((sreplay W G a b i v t).2.map Prod.snd) h (pref α h.2.1) := by
  filter_upwards [permanent_mem hh,earlier_permanent W G a b i v h.2.1] with t ht hp
  have sh := sslot_shape ht
  have hlen : h.1.length ≤ h.2.1 := by omega
  have hv : v.1.length ≤ h.2.1 := le_trans (by rw [sh.1]; exact depth_root W i v j) hlen
  let L := (sreplay W G a b i v t).2.map Prod.snd
  let old := L.filter (fun g => decide (g.2.1 < h.2.1))
  have zone : α ∈ localZone v (sreplay W G a b i v t).1 := ⟨ha.1.1.1,fun x hx => ha.1.1.2 x ⟨t,hx⟩⟩
  have active (g) (hg : g ∈ old) : ∃ k, g ∈ sslots (sreplay W G a b i v t).2 k ∧
      g ∈ permanent (sreplay W G a b) i v k := by
    obtain ⟨hm,hl⟩ := List.mem_filter.mp hg
    obtain ⟨⟨k,y⟩,hy,rfl⟩ := List.mem_map.mp hm
    exact ⟨k,mem_sslots.mpr hy,hp _ hy (of_decide_eq_true hl)⟩
  have he : seligible W i v (sreplay W G a b i v t).1 old h (pref α h.2.1) := by
    refine seligible_of_mem hlen hv ?_ ?_ ⟨zone,?_⟩ ha.2.1 ha.2.2 ?_
    · intro g hg; obtain ⟨_,hm,_⟩ := active g hg; exact sslot_order ht hm
    · intro g hg; obtain ⟨_,hm,_⟩ := active g hg; exact sslot_mask_bound hm
    · intro g hg; obtain ⟨k,_,hm⟩ := active g hg; exact ha.1.2 k g hm
    · by_contra bad
      exact ha.1.2 j h hh ⟨⟨ha.2.1,fun hb => bad hb.1⟩,ha.2.2⟩
  obtain ⟨len,chunk,root,cut,mask,valid,keep⟩ := he
  exact ⟨ht,len,chunk,root,cut,mask,valid,fun g hg hl => keep g (List.mem_filter.mpr ⟨hg,decide_eq_true hl⟩) hl⟩

theorem spermanent_survived {M : Word → ℝ}
    (hb : ∀ z : ℕ × Round × Word, charge W M z.1 z.2.1 z.2.2 ↔ ∃ k, b (z,k) = true)
    (i : ℕ) (v : Round) (j : ℕ) (h : Mask) (hh : h ∈ permanent (sreplay W G a b) i v j)
    (α : Path) (ha : α ∈ sremnant W (scuts (sreplay W G a b)) (permanent (sreplay W G a b)) i v ∩ domain h) :
    strials W (sreplay W G a b) i v (pref α h.2.1) ∧ ¬ charge W M i v (pref α h.2.1) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (eventual_eligibility hh ha)
  refine ⟨⟨N,j,h,mem_sslots.mp (hN N le_rfl).1,(hN N le_rfl).2⟩,fun hc => ?_⟩
  obtain ⟨k,hk⟩ := (hb (i,v,pref α h.2.1)).mp hc
  let t := Nat.pair j (max N k)
  obtain ⟨ht,hk'⟩ := max_le_iff.mp (Nat.right_le_pair j (max N k))
  obtain ⟨hs,he⟩ := hN t ht
  apply ha.1.1.2 (pref α h.2.1) _ (by simp [Weak.cyl,pref])
  refine ⟨t+1,List.mem_append_left _ (List.mem_flatMap.mpr ⟨h,?_,mem_spayList.mpr ⟨he,k,hk',hk⟩⟩)⟩
  rwa [show t.unpair.1 = j by simp [t]]


end UniversalPrior.Masked
