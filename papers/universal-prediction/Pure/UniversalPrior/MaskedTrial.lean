import Pure.UniversalPrior.MaskedReplay

namespace UniversalPrior.Masked
open Weak
open Primrec
open scoped Classical


theorem prim_seligible (W : System) : PrimrecPred (fun z : STrialArgs Word =>
    seligible W z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  have hb : PrimrecRel (fun (g : Mask) (p : ℕ × ℕ × Word) => g.2.1 < p.2.1 → g.1 <+: p.2.2 →
      (∀ x ∈ g.2.2, ¬ x <+: p.2.2) → W.cell p.1 (p.2.2.take g.2.1) <+: p.2.2) := by
    have hy : Primrec (fun z : Mask × ℕ × ℕ × Word => z.2.2.2) := snd.comp (snd.comp snd)
    have ht : Primrec (fun z : Mask × ℕ × ℕ × Word => z.1.2.1) := fst.comp (snd.comp fst)
    exact ((nat_lt.comp ht (fst.comp (snd.comp snd))).not.or ((prim_prefix.comp (fst.comp fst) hy).not.or
      ((prim_prefix.not.forall_mem_list.comp (snd.comp (snd.comp fst)) hy).not.or
      (prim_prefix.comp (W.cell_eff.comp (fst.comp snd) (list_take.comp ht hy)) hy)))).of_eq
        (by simp [imp_iff_not_or])
  have hu : Primrec (fun z : STrialArgs Word => z.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hy := snd.comp hu
  have hz := snd.comp (fst.comp hu)
  exact (Primrec.eq.comp (list_length.comp hy) (fst.comp hz)).and
    ((prim_prefix.comp (fst.comp (fst.comp hu)) hy).and ((prim_prefix.comp (fst.comp (fst.comp snd)) hy).and
    ((prim_prefix.not.forall_mem_list.comp (fst.comp (snd.comp snd)) hy).and
    ((prim_prefix.not.forall_mem_list.comp (snd.comp hz) hy).and
    (((W.row_eff.and W.support).comp hy).and (hb.forall_mem_list.comp (fst.comp (snd.comp (snd.comp snd))) (fst.pair ((fst.comp hz).pair hy))))))))

variable {W : System} {i : ℕ} {v : Round} {c : List Word} {l : List Mask} {h : Mask} {y : Word}

theorem seligible_of_mem (hs : h.1.length ≤ h.2.1) (hv : v.1.length ≤ h.2.1)
    (hl : ∀ g ∈ l, g.2.1 < h.2.1 → g.2.1 + span i ≤ h.2.1)
    (hm : ∀ g ∈ l, ∀ x ∈ g.2.2, x.length ≤ g.2.1) {α : Path}
    (ha : α ∈ localZone v c ∩ sclear W i l) (hx : α ∈ Weak.cyl h.1) (hnot : α ∉ masked h) (hlive : live W (pref α h.2.1)) :
    seligible W i v c l h (pref α h.2.1) := by
  have mem : α ∈ Weak.cyl (pref α h.2.1) := by simp [Weak.cyl,pref]
  refine ⟨List.length_ofFn,prefix_at hx hs,prefix_at ha.1.1 hv,
    fun a h₁ h₂ => ha.1.2 a h₁ (sub_cyl h₂ mem),fun x hx hp => hnot ⟨x,hx,sub_cyl hp mem⟩,hlive,?_⟩
  intro g hg ht hp hn
  have he : α ∈ block W i g.2.1 := by
    by_contra hn'
    apply ha.2 g hg
    refine ⟨⟨sub_cyl hp mem,hn'⟩,?_⟩
    rintro ⟨x,hx,hm'⟩
    exact hn x hx (prefix_at hm' ((hm g hg x hx).trans ht.le))
  have hmem : α ∈ Weak.cyl (pref α g.2.1) := by simp [Weak.cyl,pref]
  have eq := List.prefix_iff_eq_take.mp (prefix_at hmem (k := h.2.1) (by simp [pref]; omega))
  rw [show (pref α g.2.1).length = g.2.1 from List.length_ofFn] at eq
  rw [← eq]; exact prefix_at he.2 (by rw [W.len]; simpa [pref] using hl g hg ht)

variable {b : PayCheck} {k : ℕ}

theorem prim_spayList (W : System) (hb : Primrec b) : Primrec (fun z : STrialArgs ℕ =>
    spayList W b z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 z.2.2.2.2.2) := by
  have hu : Primrec (fun z : STrialArgs ℕ => z.2.2.2.2) := snd.comp (snd.comp (snd.comp snd))
  have hn := fst.comp (snd.comp (fst.comp hu))
  have hp : PrimrecRel (fun y (z : STrialArgs ℕ) =>
      seligible W z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2.1 y ∧ ∃ n ≤ z.2.2.2.2.2, b ((z.1,z.2.1,y),n) = true) := by
    have hi : Primrec (fun z : Word × STrialArgs ℕ => z.2.1) := fst.comp snd
    have hv : Primrec (fun z : Word × STrialArgs ℕ => z.2.2.1) := fst.comp (snd.comp snd)
    have hc : Primrec (fun z : Word × STrialArgs ℕ => z.2.2.2) := snd.comp (snd.comp snd)
    have ok : PrimrecRel (fun n (p : ℕ × Round × Word) => b (p,n) = true) :=
      Primrec.eq.comp (hb.comp (snd.pair fst)) (const true)
    refine ((prim_seligible W).comp (hi.pair (hv.pair ((fst.comp hc).pair
      ((fst.comp (snd.comp hc)).pair ((fst.comp (hu.comp snd)).pair fst)))))).and ?_
    exact (ok.exists_mem_list.comp (list_range.comp (succ.comp (snd.comp (hu.comp snd))))
      (hi.pair (hv.pair fst))).of_eq (by simp)
  exact hp.listFilter.comp (prim_layerWords.comp hn) .id

theorem mem_spayList : y ∈ spayList W b i v c l h k ↔ seligible W i v c l h y ∧ ∃ n ≤ k, b ((i,v,y),n) = true := by
  simp only [spayList,List.mem_filter,decide_eq_true_eq]
  refine ⟨And.right,fun hv => ⟨?_,hv⟩⟩
  exact in_layerWords.mpr hv.1.1


end UniversalPrior.Masked
