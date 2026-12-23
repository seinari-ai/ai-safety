import Pure.UniversalPrior.RawTree
import Pure.UniversalPrior.RawRace

/-! Local accounting for the raw predictor graph. A normal split conserves
mass. A diversion pays for the early cell and the opposite child from the
same stake. If the antichain charges the split node itself, children below
that split disappear from its bill. -/
namespace UniversalPrior.Atomless
open Finset Relation
open scoped Classical
variable {μ M : Word → ℝ} {P : Pick} {D : Rate} {L R : Race}

private theorem outside_budget (hμ : Source μ) {j x p} (g : Good μ j x p) :
    μ p.1 + (∑ w ∈ (p.2.2.1 :: p.2.2.2).toFinset, if p.1 <+: w then 0 else μ w) ≤ μ x := by
  let U := (p.2.2.1 :: p.2.2.2).toFinset
  let W := U.filter fun w => ¬ p.1 <+: w
  have hne : p.1 ∉ W := fun h => (mem_filter.mp h).2 List.prefix_rfl
  have anti : IsAntichain List.IsPrefix ((insert p.1 W : Finset Word) : Set Word) := by
    intro u hu v hv ne
    rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with hv|hv
    · exact (ne hv.symm).elim
    · exact (mem_filter.mp hv).2
    · subst v; exact g.align u (List.mem_toFinset.mp (mem_filter.mp hu).1)
    · exact g.free.anti (mem_filter.mp hu).1 (mem_filter.mp hv).1 ne
  have hd (w) (hw : w ∈ insert p.1 W) : x <+: w := by
    rcases mem_insert.mp hw with rfl|hw
    · exact g.ext
    · exact (g.down w (List.mem_toFinset.mp (mem_filter.mp hw).1)).1
  have hb := antichain_below hμ.nonneg hμ.semi.step anti x
  rw [sum_congr rfl (fun w hw => if_pos (hd w hw)),sum_insert hne] at hb
  simpa only [W,U,sum_filter,ite_not] using hb

private theorem afford {i : ℕ} {v : Node} {p : Plan} {T : Finset Node}
    (hmark : ∀ y, Mark μ P i v y ≠ 0 → p.1 = y ∧ Mark μ P i v y = val v.2.1 * μ y)
    (total : (∑ z ∈ T, stake μ z) ≤ stake μ v)
    (shift : val v.2.1 * μ p.1 + (∑ z ∈ T, if p.1 <+: z.1 then 0 else stake μ z) ≤ stake μ v)
    (F : Finset Word) (_ : IsAntichain List.IsPrefix (F : Set Word)) :
    (∑ y ∈ F, Mark μ P i v y) + (∑ z ∈ T, if ∃ y ∈ F, Mark μ P i v y ≠ 0 ∧ y <+: z.1 then 0
      else stake μ z) ≤ stake μ v := by
  by_cases hh : ∃ y ∈ F, Mark μ P i v y ≠ 0
  · obtain ⟨y,hy,hne⟩ := hh
    obtain ⟨rfl,hv⟩ := hmark y hne
    rw [sum_eq_single_of_mem p.1 hy (fun w _ hw => by_contra fun h => hw (hmark w h).1.symm),hv]
    refine le_trans (le_of_eq (congrArg (val v.2.1 * μ p.1 + ·) (sum_congr rfl ?_))) shift
    intro z _
    simp only [show (∃ y ∈ F, Mark μ P i v y ≠ 0 ∧ y <+: z.1) ↔ p.1 <+: z.1 from
      ⟨fun ⟨w,_,hw,hl⟩ => (hmark w hw).1.symm ▸ hl, fun h => ⟨_,hy,hne,h⟩⟩]
  · push Not at hh
    rw [sum_eq_zero hh,zero_add]
    refine le_trans (le_of_eq (sum_congr rfl ?_)) total
    intro z _
    exact if_neg (fun ⟨y,hy,h,_⟩ => h (hh y hy))

theorem local_budget (h : Rules μ M P D L R) :
    (∀ i v, ReflTransGen (Edge P D L R i) (rootNode i) v → ∀ y, Mark μ P i v y ≤ 1) ∧
      ∀ i, Demand.Budget (reachSup (Edge P D L R) rootNode (Mark μ P) i) 1 := by
  apply tree_budget (b := fun _ => stake μ) (fun _ v => mul_nonneg (val_nonneg _) (h.src.nonneg _))
    (fun i => by simp [stake,rootNode,val,h.src.root])
    (fun i v y => by unfold Mark; split <;> [exact mul_nonneg (val_nonneg _) (h.src.nonneg _); exact le_rfl])
  intro i v
  by_cases hex : ∃ p, P (2*i) v.1 p
  · obtain ⟨p,hp⟩ := hex
    have g := h.good _ _ _ hp
    have uniq (w) (hw : P (2*i) v.1 w) := (h.pick _ _ g.pos).unique hp hw
    have hm (y) (hne : Mark μ P i v y ≠ 0) : p.1 = y ∧ Mark μ P i v y = val v.2.1 * μ y := by
      unfold Mark at hne ⊢
      split at hne
      · rename_i hh
        obtain ⟨w,hw,hwy⟩ := hh
        rw [if_pos (show ∃ r, P (2*i) v.1 r ∧ r.1 = y from ⟨w,hw,hwy⟩)]
        exact ⟨(congrArg Prod.fst (uniq w hw)).trans hwy,rfl⟩
      · exact (hne rfl).elim
    have below (y) (hne : Mark μ P i v y ≠ 0) : v.1 <+: y := (hm y hne).1 ▸ g.ext
    have plain (w) (hw : w ∈ p.2.2.1 :: p.2.2.2) : v.1 <+: w ∧ v.1.length < w.length ∧
        ∀ y, Mark μ P i v y ≠ 0 → ¬ w <+: y :=
      ⟨(g.down w hw).1,(g.down w hw).2,fun y hy => (hm y hy).1 ▸ g.align w hw⟩
    let u := p.1 ++ [!p.2.1]
    by_cases div : ∃ q, R (i,v,p) ∧ D (2*i) v.1 u v.2.1 q
    · obtain ⟨q,hr,hq⟩ := div
      have rate := (h.fits _ _ _ _ _ hq).2.1
      have hs : 0 < val v.2.1 := by
        have hh := (mul_nonneg (val_nonneg q) (h.src.nonneg u)).trans_lt rate
        exact pos_of_mul_pos_left (pos_of_mul_pos_right hh (by linarith [e_le (2*i)])) g.pos.le
      let a : Node := (p.2.2.1,v.2)
      let c : Node := (u,q,v.2.2-1)
      have ha : p.1 <+: a.1 := (List.prefix_append _ _).trans g.early
      have hc : p.1 <+: c.1 := List.prefix_append _ _
      have len : p.1.length < c.1.length := by simp [c,u]
      have ne : a ≠ c := by
        intro eq
        have hy := g.early
        change p.1++[p.2.1] <+: a.1 at hy
        rw [eq] at hy
        simp [c,u,List.prefix_append_right_inj] at hy
      refine ⟨{a,c},?_,?_,afford hm ?_ ?_,below⟩
      · rintro z ⟨w,hw,he⟩
        obtain rfl := uniq w hw
        rcases he with he|⟨hl,_⟩|⟨_,hd,hz,hk⟩
        · exact mem_insert.mpr (.inl he)
        · exact ((h.race _).2.2.2 ⟨hl,hr⟩).elim
        · have heq := (h.rate _ _ _ _ g.pos g.other hs).unique hd hq
          exact mem_insert.mpr (.inr (mem_singleton.mpr (Prod.ext hz (Prod.ext heq hk))))
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact plain _ List.mem_cons_self
        · obtain rfl := mem_singleton.mp hz
          refine ⟨g.ext.trans hc,g.ext.length_le.trans_lt len,?_⟩
          intro y hy hzy
          rw [← (hm y hy).1] at hzy
          exact (not_le_of_gt len) hzy.length_le
      · rw [sum_insert (by simpa using ne : a ∉ ({c} : Finset Node)),sum_singleton]
        change val v.2.1 * μ p.2.2.1 + val q * μ u ≤ val v.2.1 * μ v.1
        linarith only [rate,mul_lt_mul_of_pos_left g.hi hs]
      · rw [sum_insert (by simpa using ne : a ∉ ({c} : Finset Node)),sum_singleton,if_pos ha,if_pos hc,add_zero,add_zero]
        exact mul_le_mul_of_nonneg_left (semi_below h.src.semi g.ext) hs.le
    · let U := (p.2.2.1 :: p.2.2.2).toFinset
      let f : Word → Node := fun w => (w,v.2)
      have hinj : Set.InjOn f (U : Set Word) := fun _ _ _ _ e => congrArg Prod.fst e
      refine ⟨U.image f,?_,?_,afford hm ?_ ?_,below⟩
      · rintro z ⟨w,hw,he⟩
        obtain rfl := uniq w hw
        rcases he with he|⟨_,hz,hz'⟩|⟨hr,hd,_⟩
        · exact mem_image.mpr ⟨_,List.mem_toFinset.mpr (List.mem_cons_self ..),he.symm⟩
        · exact mem_image.mpr ⟨z.1,List.mem_toFinset.mpr (List.mem_cons_of_mem _ hz),Prod.ext rfl hz'.symm⟩
        · exact (div ⟨_,hr,hd⟩).elim
      · intro z hz
        obtain ⟨w,hw,rfl⟩ := mem_image.mp hz
        exact plain w (List.mem_toFinset.mp hw)
      · rw [sum_image hinj]
        change (∑ w ∈ U, val v.2.1 * μ w) ≤ val v.2.1 * μ v.1
        rw [← mul_sum,show (∑ w ∈ U, μ w) = μ v.1 from (List.sum_toFinset μ g.free.nodup).trans g.total]
      · rw [sum_image hinj]
        simpa only [stake,U,f,mul_add,mul_sum,mul_ite,mul_zero] using
          mul_le_mul_of_nonneg_left (outside_budget h.src g) (val_nonneg v.2.1)
  · have hz (y) : Mark μ P i v y = 0 := if_neg fun ⟨p,hp,_⟩ => hex ⟨p,hp⟩
    refine ⟨∅,fun z ⟨p,hp,_⟩ => (hex ⟨p,hp⟩).elim,by simp,?_,fun y hy => (hy (hz y)).elim⟩
    intro F _
    simpa [hz,stake] using (mul_nonneg (val_nonneg v.2.1) (h.src.nonneg v.1))

#print axioms local_budget
end UniversalPrior.Atomless
