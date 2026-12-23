import Pure.UniversalPrior.MaskedTrial

namespace UniversalPrior.Masked
open Weak
theorem scut_witness {W : System} {G : Check} {a : Program} {b : PayCheck} {i : ℕ} {v : Round} {y : Word}
    (hy : scuts (sreplay W G a b) i v y) : ∃ t j h, h ∈ sslots (sreplay W G a b i v t).2 j ∧
      seligible W i v (sreplay W G a b i v t).1 ((sreplay W G a b i v t).2.map Prod.snd) h y ∧
      (∃ n ≤ t, b ((i,v,y),n) = true) ∧ y ∈ (sreplay W G a b i v (t+1)).1 := by
  obtain ⟨t,ht⟩ := hy
  induction t with
  | zero => simp [sreplay] at ht
  | succ t ih =>
    have hm := ht
    rw [sreplay,sadvance] at ht
    rcases List.mem_append.mp ht with hp|h
    · obtain ⟨h,hh,hp⟩ := List.mem_flatMap.mp hp
      exact ⟨t,_,h,hh,(mem_spayList.mp hp).1,(mem_spayList.mp hp).2,hm⟩
    · exact ih h

variable {W : System} {G : Check} {a : Program} {b : PayCheck} {i : ℕ} {v : Round} {s t j k : ℕ} {h g : Mask}

private theorem size_filter {l : SAgenda} {p : ℕ × Mask → Bool} :
    (sslots (l.filter p) j).length ≤ (sslots l j).length := by
  simp only [sslots,List.length_map]
  exact (List.filter_sublist.filter _).length_le

theorem sslot_one (W : System) (G : Check) (a : Program) (b : PayCheck) (i v t j) :
    (sslots (sreplay W G a b i v t).2 j).length ≤ 1 := by
  induction t with
  | zero => simp [sreplay,sslots]
  | succ t ih =>
    rw [sreplay,sadvance]
    apply size_filter.trans
    split
    · unfold renew
      split
      next he =>
        unfold install
        split
        · by_cases eq : j = t.unpair.1
          · subst j
            simp only [sslots,List.filter_append,List.map_append] at he ⊢
            rw [he]
            simp only [List.append_nil,List.length_map]
            apply List.filter_sublist.length_le.trans
            simp [smenu]
          · simpa [sslots,List.filter_append,List.filter_map,Function.comp_def,beq_eq_false_iff_ne.mpr (Ne.symm eq)] using ih
        · simpa using ih
      next => exact size_filter.trans ih
    · exact ih

theorem sslot_step (hh : h ∈ sslots (sreplay W G a b i v (t+1)).2 j) :
    h ∈ sslots (sreplay W G a b i v t).2 j ∨
      t.unpair.1 = j ∧ (j,h) ∈ install W G i v (sreplay W G a b i v t) j t ((response W a i v t j).getD []) := by
  rw [mem_sslots,sreplay,sadvance] at hh
  have ho := (List.mem_filter.mp hh).1
  rw [mem_sslots]
  split at ho
  · unfold renew at ho
    split at ho
    · rcases List.mem_append.mp ho with hn|hp
      · right
        have he := hn
        unfold install at he
        split at he
        · obtain ⟨x,_,hx⟩ := List.mem_map.mp he
          have hj : t.unpair.1 = j := congrArg Prod.fst hx
          exact ⟨hj,by subst j; exact hn⟩
        · simp at he
      · exact .inl hp
    · exact .inl (List.mem_filter.mp ho).1
  · exact .inl ho

theorem install_shape {w : SLedger} {q : List Word} (hh : (j,h) ∈ install W G i v w j t q) :
    h.2.1 = stampAt W i t ∧ h.1.length = depth W i v j ∧ h.1.length + W.gap ≤ h.2.1 ∧
    h.2.2 = lowerChunks w.2 j := by
  unfold install at hh
  split at hh
  next hd =>
    obtain ⟨x,hx,he⟩ := List.mem_map.mp hh
    have hl : x.length = depth W i v j := in_layerWords.mp (List.mem_filter.mp (List.mem_of_mem_take hx)).1
    have eq : (x,stampAt W i t,lowerChunks w.2 j) = h := congrArg Prod.snd he
    rw [← eq]
    exact ⟨rfl,hl,(Nat.add_le_add_right hl.le _).trans hd,rfl⟩
  next => simp at hh

private theorem origin_poll (hh : h ∈ sslots (sreplay W G a b i v t).2 j) :
    ∃ s < t, h.2.1 = stampAt W i s ∧ s.unpair.1 = j ∧
      (j,h) ∈ install W G i v (sreplay W G a b i v s) j s ((response W a i v s j).getD []) := by
  induction t with
  | zero => simp [sreplay,sslots] at hh
  | succ t ih =>
    rcases sslot_step hh with ho|hn
    · obtain ⟨s,hs,he⟩ := ih ho
      exact ⟨s,Nat.lt_succ_of_lt hs,he⟩
    · exact ⟨t,by omega,(install_shape hn.2).1,hn⟩

theorem sslot_origin (hh : h ∈ sslots (sreplay W G a b i v t).2 j) :
    ∃ s < t, h.2.1 = stampAt W i s ∧
      (j,h) ∈ install W G i v (sreplay W G a b i v s) j s ((response W a i v s j).getD []) := by
  obtain ⟨s,hs,he,_,hi⟩ := origin_poll hh
  exact ⟨s,hs,he,hi⟩

theorem sslot_distinct (hh : h ∈ sslots (sreplay W G a b i v t).2 j)
    (hg : g ∈ sslots (sreplay W G a b i v t).2 k) (hjk : j ≠ k) : h.2.1 ≠ g.2.1 := by
  obtain ⟨r,_,hr,hj,_⟩ := origin_poll hh
  obtain ⟨p,_,hp,hk,_⟩ := origin_poll hg
  intro he
  have eq : r = p := (stamp_mono W i).injective (hr.symm.trans (he.trans hp))
  subst p
  exact hjk (hj.symm.trans hk)

theorem sslot_shape (hh : h ∈ sslots (sreplay W G a b i v t).2 j) :
    h.1.length = depth W i v j ∧ h.1.length + W.gap ≤ h.2.1 := by
  obtain ⟨_,_,_,hi⟩ := sslot_origin hh
  exact ⟨(install_shape hi).2.1,(install_shape hi).2.2.1⟩

theorem sslot_bound (hh : h ∈ sslots (sreplay W G a b i v t).2 j) : h.2.1 + span i < stampAt W i t := by
  obtain ⟨s,hs,he,_⟩ := sslot_origin hh
  exact he.symm ▸ stamp_gap W i hs

theorem sslot_mask_bound (hh : h ∈ sslots (sreplay W G a b i v t).2 j) :
    ∀ x ∈ h.2.2, x.length ≤ h.2.1 := by
  obtain ⟨s,_,he,hi⟩ := sslot_origin hh
  rw [(install_shape hi).2.2.2,he]
  intro x hx
  obtain ⟨k,_,g,hg,rfl⟩ := mem_lowerChunks.mp hx
  have h₁ := sslot_bound (mem_sslots.mpr hg)
  have h₂ := (sslot_shape (mem_sslots.mpr hg)).2
  omega

theorem sslot_order (hh : h ∈ sslots (sreplay W G a b i v t).2 j)
    (hg : g ∈ sslots (sreplay W G a b i v t).2 k) (hlt : g.2.1 < h.2.1) : g.2.1 + span i ≤ h.2.1 := by
  obtain ⟨r,_,hr,_⟩ := sslot_origin hh
  obtain ⟨p,_,hp,_⟩ := sslot_origin hg
  rw [hr,hp] at hlt ⊢
  exact (stamp_gap W i ((stamp_mono W i).lt_iff_lt.mp hlt)).le

theorem sslot_trace (hst : s ≤ t) (hh : h ∈ sslots (sreplay W G a b i v t).2 j)
    (hlt : h.2.1 < stampAt W i s) : h ∈ sslots (sreplay W G a b i v s).2 j := by
  induction hst with
  | refl => exact hh
  | @step t hst ih =>
    rcases sslot_step hh with ho|hn
    · exact ih ho
    · have he := (install_shape hn.2).1
      exact False.elim (hlt.not_ge (((stamp_mono W i).monotone hst).trans_eq he.symm))

theorem sslot_mask (hh : h ∈ sslots (sreplay W G a b i v t).2 j)
    (hg : g ∈ sslots (sreplay W G a b i v t).2 k) (hjk : j < k) (hlt : g.2.1 < h.2.1) :
    g.1 ∈ h.2.2 := by
  obtain ⟨s,hs,he,hi⟩ := sslot_origin hh
  rw [(install_shape hi).2.2.2]
  exact mem_lowerChunks.mpr ⟨k,hjk,g,mem_sslots.mp (sslot_trace hs.le hg (hlt.trans_eq he)),rfl⟩

theorem slegal (W : System) (G : Check) (a : Program) (b : PayCheck) :
    Legal W (strials W (sreplay W G a b)) (scuts (sreplay W G a b)) := by
  constructor
  · rintro i v y ⟨_,_,_,_,he⟩; exact he.2.2.1
  · intro i v y hy
    obtain ⟨t,j,h,hh,he,_⟩ := scut_witness hy
    exact ⟨t,j,h,mem_sslots.mp hh,he⟩
  · rintro i v y z hy ⟨s,k,g,hg,eg⟩ hp ne
    obtain ⟨t,j,h,hh,eh,_,hc⟩ := scut_witness hy
    have hst : s ≤ t := le_of_not_gt fun lt => eg.2.2.2.1 y (scuts_mono W G a b i v _ s lt y hc) hp
    have len : h.2.1 < g.2.1 := by
      rw [← eh.1,← eg.1]
      exact lt_of_not_ge fun hle => ne (hp.eq_of_length_le hle)
    have hs := sslot_trace hst hh (len.trans (by have := sslot_bound (mem_sslots.mpr hg); omega))
    have hm := sslot_mask_bound hh
    have he := eg.2.2.2.2.2.2 h (List.mem_map_of_mem (mem_sslots.mp hs)) len (eh.2.1.trans hp)
      (fun x hx hpre => eh.2.2.2.2.1 x hx
        (List.prefix_of_prefix_length_le hpre hp ((hm x hx).trans_eq eh.1.symm)))
    rwa [← eh.1, ← List.prefix_iff_eq_take.mp hp] at he
  · rintro i v y ⟨_,_,_,_,he⟩; exact he.2.2.2.2.2.1

#print axioms slegal

theorem level_grows (W : System) (i : ℕ) (v : Round) (j : ℕ) :
    level W i v j + 1 ≤ level W i v (j+1) := by
  rw [level]
  have h := Nat.le_mul_of_pos_left (level W i v j + (span i+W.gap)) W.base_pos
  exact le_trans (by omega) (Nat.le_mul_of_pos_left _ W.base_pos)

theorem level_ge (W : System) (i : ℕ) (v : Round) (j : ℕ) : v.1.length+j ≤ level W i v j := by
  induction j with
  | zero => simp [level]
  | succ j ih => exact (Nat.succ_le_succ ih).trans (level_grows W i v j)

theorem depth_root (W : System) (i : ℕ) (v : Round) (j : ℕ) : v.1.length ≤ depth W i v j :=
  (Nat.le_add_right _ _).trans (level_ge W i v (j+1))
end UniversalPrior.Masked
