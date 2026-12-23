import Pure.UniversalPrior.MaskedLimit
import Pure.UniversalPrior.MaskedSurvived
import Pure.UniversalPrior.SchnorrStable

namespace UniversalPrior.Masked
open Weak
open Filter MeasureTheory Oracle
open scoped Classical
variable {W : System} {G : Check} {a : Program} {b : PayCheck} {i : ℕ} {v : Round} {t j : ℕ} {h : Mask} {q : List Word}

private theorem late_response (he : answer W a i v j q) :
    ∀ᶠ t in atTop, response W a i v t j = some q := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  refine eventually_atTop.mpr ⟨n^2,fun t ht => hn _ ?_⟩
  have hlt : t < (epoch t + 1)^2 := by simpa only [Nat.pair_unpair,epoch] using Nat.pair_lt_max_add_one_sq t.unpair.1 t.unpair.2
  exact Nat.le_of_lt_succ (lt_of_not_ge fun hle => (ht.trans_lt hlt).not_ge (Nat.pow_le_pow_left hle _))

private theorem active_response (hh : h ∈ sslots (sreplay W G a b i v t).2 j) :
    (response W a i v t j).isSome = true := by
  cases t with
  | zero => simp [sreplay,sslots] at hh
  | succ t =>
    rw [mem_sslots,sreplay,sadvance] at hh
    exact (List.mem_filter.mp hh).2

private theorem retained (hh : h ∈ sslots (sreplay W G a b i v t).2 j)
    (hn : response W a i v (t+1) j = some q) (he : response W a i v t j = some q)
    (hg : G (false,i,v,q,(sreplay W G a b i v t).1,[],h.1) = true) :
    h ∈ sslots (sreplay W G a b i v (t+1)).2 j := by
  rw [mem_sslots,sreplay,sadvance]
  refine List.mem_filter.mpr ⟨?_,by simp [hn]⟩
  have hm := mem_sslots.mp hh
  split
  · rw [renew]; split
    · exact List.mem_append_right _ hm
    · refine List.mem_filter.mpr ⟨hm,decide_eq_true ?_⟩
      by_cases eq : j = t.unpair.1
      · right; rw [← eq,he]; exact hg
      · exact .inl eq
  · exact hm

theorem install_fit (hg : Guard W G) {s : SLedger} (hh : (j,h) ∈ install W G i v s j t q) :
    fit W (i,v,q,s.1,higher s.2 j,h.1) 8 := by
  unfold install at hh
  split at hh
  · obtain ⟨x,hx,eq⟩ := List.mem_map.mp hh
    rw [← show x = h.1 from congrArg (fun z : ℕ × Mask => z.2.1) eq]
    exact hg.sound _ (List.mem_filter.mp (List.mem_of_mem_take hx)).2
  · simp at hh

private theorem bare_fit (hg : Guard W G) {s : SLedger} (hh : (j,h) ∈ install W G i v s j t q) :
    fit W (i,v,q,s.1,[],h.1) 8 := by
  refine ⟨(install_fit hg hh).1, le_trans (install_fit hg hh).2 (measureReal_mono ?_)⟩
  exact fun α hα => ⟨⟨hα.1.1,by simp [sclear]⟩,hα.2⟩

private theorem after_poll (hg : Guard W G) (hj : t.unpair.1 = j) (he : response W a i v t j = some q)
    (hh : h ∈ sslots (sreplay W G a b i v (t+1)).2 j) : fit W (i,v,q,(sreplay W G a b i v t).1,[],h.1) 4 := by
  apply hg.high
  rw [mem_sslots,sreplay,sadvance] at hh
  have hm := (List.mem_filter.mp hh).1
  simp only [hj,he,Option.isSome_some,if_true,Option.getD_some,renew] at hm
  split at hm
  next hz =>
    rcases List.mem_append.mp hm with hi | ho
    · exact hg.retain _ (bare_fit hg hi)
    · have h' := mem_sslots.mpr ho
      simp [hz] at h'
  next => exact (of_decide_eq_true (List.mem_filter.mp hm).2).resolve_left (not_not.mpr rfl)

theorem permanent_high (hg : Guard W G) (hh : h ∈ permanent (sreplay W G a b) i v j) (he : answer W a i v j q) :
    sthick W i 4 (closedList q ∩ zone (scuts (sreplay W G a b)) i v) h.1 := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((late_response he).and
    ((fit_limit W G a b i v q (depth W i v j) 4).and (permanent_mem hh)))
  have ht := Nat.right_le_pair j N
  have hmem := (hn _ (Nat.le_succ_of_le ht)).2.2
  exact (((hn _ ht).2.1 h.1 (sslot_shape hmem).1).mp
    (after_poll hg (by simp) (hn _ ht).1 hmem)).2

private theorem defined_stable (hg : Guard W G) (b : PayCheck) (he : answer W a i v j q) :
    ∀ᶠ t in atTop, sslots (sreplay W G a b i v t).2 j = permanent (sreplay W G a b) i v j := by
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((late_response he).and (fit_limit W G a b i v q (depth W i v j) 8))
  let r := sreplay W G a b i v
  by_cases appears : ∃ t ≥ N, t.unpair.1 = j ∧ ∃ h, h ∈ sslots (r (t+1)).2 j ∧
      (j,h) ∈ install W G i v (r t) j t q
  · obtain ⟨t,ht,hj,h,hh,hi⟩ := appears
    have hd := (sslot_shape hh).1
    have hf := ((hn t ht).2 h.1 hd).mp (bare_fit hg hi)
    have heq : ∀ᶠ s in atTop, sslots (r s).2 j = [h] := by
      refine eventually_atTop.mpr ⟨t+1,fun s hts => batch_one (sslot_one _ _ _ _ _ _ _ _) ?_⟩
      induction hts with
      | refl => exact hh
      | @step s hs ih =>
        have hN := (Nat.le_succ_of_le ht).trans hs
        exact retained ih (hn _ (Nat.le_succ_of_le hN)).1 (hn _ hN).1 (hg.retain _ (((hn _ hN).2 h.1 hd).mpr hf))
    rw [permanent_eq heq]; exact heq
  · have sub : ∀ t ≥ N, ∀ h ∈ sslots (r (t+1)).2 j, h ∈ sslots (r t).2 j := by
      intro t ht h hh
      rcases sslot_step hh with hold|⟨hp,hi⟩
      · exact hold
      · rw [(hn t ht).1,Option.getD_some] at hi
        exact (appears ⟨t,ht,hp,h,hh,hi⟩).elim
    by_cases empty : ∃ t ≥ N, sslots (r t).2 j = []
    · obtain ⟨t,ht,ht'⟩ := empty
      have heq : ∀ᶠ s in atTop, sslots (r s).2 j = [] := by
        refine eventually_atTop.mpr ⟨t,fun s hs => ?_⟩
        induction hs with
        | refl => exact ht'
        | @step s hs ih =>
          by_contra bad
          obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ bad
          have := sub s (ht.trans hs) h hh
          simp [ih] at this
      rw [permanent_eq heq]; exact heq
    · have heq : ∀ᶠ s in atTop, sslots (r s).2 j = sslots (r N).2 j := by
        refine eventually_atTop.mpr ⟨N,fun s hs => ?_⟩
        induction hs with
        | refl => rfl
        | @step s hs ih =>
          obtain ⟨h,hh⟩ := List.exists_mem_of_ne_nil _ (fun e => empty ⟨s+1,Nat.le_succ_of_le hs,e⟩)
          rw [← ih,batch_one (sslot_one _ _ _ _ _ _ _ _) hh,batch_one (sslot_one _ _ _ _ _ _ _ _) (sub s hs h hh)]
      rw [permanent_eq heq]; exact heq

private theorem smenu_found {x : Word} {c : List Word} {l : List Mask}
    (hx : x.length = depth W i v j) (hf : G (true,i,v,q,c,l,x) = true) : ∃ z, z ∈ smenu W G i v j q c l := by
  apply List.exists_mem_of_ne_nil
  intro bad
  rcases List.take_eq_nil_iff.mp bad with h|h
  · exact Nat.one_ne_zero h
  exact List.filter_eq_nil_iff.mp h x (in_layerWords.mpr hx) hf

private theorem higher_true (hg : Guard W G) (b : PayCheck) (hs : Sound a) (i : ℕ) (v : Round) (j : ℕ) :
    ∀ᶠ t in atTop, TrueStage (epoch t) → ∀ g ∈ higher (sreplay W G a b i v t).2 j,
      ∃ k < j, g ∈ permanent (sreplay W G a b) i v k := by
  have hu : ∀ᶠ t in atTop, ∀ k < j, TrueStage (epoch t) →
      ∀ g ∈ sslots (sreplay W G a b i v t).2 k, g ∈ permanent (sreplay W G a b) i v k := by
    apply (eventually_all_finite (Set.finite_Iio j)).mpr
    intro k _
    rcases hs k (prec W i v k) with ⟨m,he⟩|hn
    · exact (defined_stable hg (a := a) (i := i) (v := v) (j := k) b he).mono
        fun t ht _ g hg => by rw [ht] at hg; exact hg
    · exact Eventually.of_forall fun t ht g hg => by
        have ha := active_response hg
        rw [response,hn _ ht] at ha; contradiction
  filter_upwards [hu] with t ht hs' g hg
  obtain ⟨k,hk,hg⟩ := mem_higher.mp hg
  exact ⟨k,hk,ht k hk hs' g (mem_sslots.mpr hg)⟩

private theorem confirms {w : SLedger} {x : Word} (b : PayCheck) (hj : t.unpair.1 = j)
    (he : response W a i v t j = some q) (hn : response W a i v (t+1) j = some q)
    (ht : depth W i v j + W.gap ≤ stampAt W i t) (hz : sslots w.2 j = [])
    (hx : x ∈ smenu W G i v j q w.1 (higher w.2 j)) :
    (x,stampAt W i t,lowerChunks w.2 j) ∈ sslots (sadvance W G a b i v t w).2 j := by
  rw [mem_sslots,sadvance]
  refine List.mem_filter.mpr ⟨?_,by simp [hn]⟩
  simp only [hj,he,Option.isSome_some,if_true,renew,hz,Option.getD_some,install,ht]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨x,hx,rfl⟩)

theorem permanent_found (hg : Guard W G) (hs : Sound a) (he : answer W a i v j q) {x : Word}
    (hx : x.length = depth W i v j) (hp : 0 < W.μ x)
    (hd : sthick W i 16 (closedList q ∩ sremnant W (scuts (sreplay W G a b)) (permanent (sreplay W G a b)) i v) x) :
    ∃ h, h ∈ permanent (sreplay W G a b) i v j := by
  let r := sreplay W G a b
  obtain ⟨N,hn⟩ := eventually_atTop.mp ((late_response he).and
    ((defined_stable hg b he).and (higher_true hg b hs i v j)))
  obtain ⟨s,hs',hst⟩ := true_stages (max N (max j (depth W i v j + W.gap)))
  let t := Nat.pair j s
  have ht : s ≤ t := Nat.right_le_pair j s
  have hj : t.unpair.1 = j := by simp [t]
  have het : epoch t = s := by simp [epoch,t,max_eq_right (by omega : j ≤ s)]
  have hn' := hn t (by omega)
  have hn'' := hn (t+1) (by omega)
  by_cases hactive : ∃ h, h ∈ sslots (r i v t).2 j
  · rwa [hn'.2.1] at hactive
  have empty : sslots (r i v t).2 j = [] :=
    by_contra fun bad => hactive (List.exists_mem_of_ne_nil _ bad)
  have fitx : fit W (i,v,q,(r i v t).1,higher (r i v t).2 j,x) 16 := by
    refine ⟨hp, le_trans hd (measureReal_mono ?_)⟩
    rintro α ⟨⟨hq,⟨hv,hcut⟩,hc⟩,hcyl⟩
    refine ⟨⟨⟨hq,hv,fun y hy => hcut y ⟨t,hy⟩⟩,?_⟩,hcyl⟩
    intro g hg
    obtain ⟨k,_,hkg⟩ := hn'.2.2 (het.symm ▸ hst) g hg
    exact hc k g hkg
  obtain ⟨z,hz⟩ := smenu_found hx (hg.accept _ fitx)
  have hd' : depth W i v j + W.gap ≤ stampAt W i t := le_trans (by omega : depth W i v j + W.gap ≤ t)
    (stamp_ge W i t)
  rw [← hn''.2.1,sreplay]
  exact ⟨_,confirms (W := W) (G := G) b hj hn'.1 hn''.1 hd' empty hz⟩

#print axioms permanent_found

end UniversalPrior.Masked
