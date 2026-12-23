import Pure.ObjectiveCPZ
import Pure.ObjectiveSlice

namespace ObjectiveTransport.Triple.CPZProof.Slice
open Finset Real
noncomputable section

/-- A cell of width reciprocal to the wedge slope cannot meet the hole. -/
private theorem thin {S : Finset F} {δ h H : ℝ} (ne : S.Nonempty) (unit : ∀ p ∈ S, p.unit)
    (hw : Wedge S δ h) (hH : h ≤ H) (ho : 1 ≤ H) :
    ∃ T ⊆ S, T.Nonempty ∧ Isolated T δ ∧ (S.card:ℝ) ≤ T.card*(120*H)^2 := by
  classical
  let a := 1/(4*H)
  have hp : 0 < H := by linarith
  have ha : 0 < a := by unfold a; positivity
  have al : a ≤ 1 := by unfold a; rw [div_le_iff₀ (by positivity)]; linarith
  let f (q : F) (i : Fin 2) := cell a (q.x i) - cell a 0
  let B := binsVec 2 1 a
  have maps (q) (hq : q ∈ S) : f q ∈ B := Fintype.mem_piFinset.mpr fun i => bins_mem ha (by rw [sub_zero]; linarith [(unit q hq).1 i])
  let fiber (b : Fin 2 → ℤ) := S.filter (fun q => f q = b)
  obtain ⟨q,hq⟩ := ne
  obtain ⟨b,_,maxb⟩ := exists_max_image B (fun b => (fiber b).card) ⟨_,maps q hq⟩
  have cap : S.card ≤ (fiber b).card * B.card := card_le_mul_card_image_of_maps_to maps _ maxb
  have bn : ((B.card):ℝ) ≤ (120*H)^2 := by
    simp only [B,binsVec,Fintype.card_piFinset,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow]
    apply pow_le_pow_left₀ (by positivity) _ 2
    exact (bins_size ha al).trans_eq (by unfold a; field_simp; ring)
  refine ⟨fiber b,filter_subset ..,card_pos.mp (lt_of_lt_of_le ?_ (maxb _ (maps q hq))),?_,?_⟩
  · exact card_pos.mpr ⟨q,mem_filter.mpr ⟨hq,rfl⟩⟩
  · obtain ⟨g,D,prop⟩ := hw
    intro p h₁ r h₂ diff
    obtain ⟨ps,pb⟩ := mem_filter.mp h₁
    obtain ⟨rs,rb⟩ := mem_filter.mp h₂
    obtain ⟨hg,_,hd,miss⟩ := prop p ps
    have close (i) : |r.x i-p.x i| ≤ a/4 := cell_close ha (sub_left_inj.mp (congrFun (pb.trans rb.symm) i))
    have v : |r.x 0-p.x 0+g p*(r.x 1-p.x 1)| ≤ a/2 := by
      apply (abs_add_le ..).trans; rw [abs_mul]
      linarith [close 0,mul_le_mul hg (close 1) (abs_nonneg _) zero_le_one]
    have t := mul_le_mul (hd.trans (show 2*h ≤ 2*H by linarith)) v (abs_nonneg _) (by positivity)
    rw [← abs_mul,show 2*H*(a/2) = 1/4 by unfold a; field_simp] at t
    by_contra! h
    linarith [(abs_le.mp t).1,(abs_lt.mp (miss r rs diff h)).2]
  · exact le_trans (by exact_mod_cast cap : (S.card:ℝ) ≤ (fiber b).card*(B.card:ℝ)) (by gcongr)

theorem small_wedge {d : ℝ} (hd : 2 < d) : ∃ η A : ℝ, 0 < η ∧ ∀ (S : Finset (Flag 2)) (R h : ℝ), S.Nonempty → (∀ p ∈ S, p.unit) → A ≤ R → d*R ≤ log S.card → 0 < h → Wedge S (rad R 1) h → h ≤ Real.exp (η*R) → False := by
  let η := (d-2)/4
  have he : 0 < η := by unfold η; linarith
  let b := 2+η
  have hb : 2 < b := by unfold b; linarith
  have bp : 0 < b := by linarith
  by_contra! bad
  suffices Wide 2 b from no_sparse_all (by norm_num; linarith) (this.sparse bp)
  intro A
  obtain ⟨S,R,h,ne,unit,low,high,_,w,hh⟩ := bad η (max 0 (max (A/b) (2*log 120/η))) he
  obtain ⟨rp,z⟩ := max_le_iff.mp low
  obtain ⟨ab,k⟩ := max_le_iff.mp z
  obtain ⟨T,sub,nt,iso,cap⟩ := thin ne unit w hh.1 (one_le_exp (by positivity))
  have t : 0 < (T.card:ℝ) := by exact_mod_cast card_pos.mpr nt
  have v := log_le_log (by exact_mod_cast card_pos.mpr ne : 0 < (S.card:ℝ)) cap
  rw [log_mul t.ne' (by positivity),log_pow,log_mul (by norm_num) (by positivity),log_exp] at v
  push_cast at v
  have size : R*b ≤ log T.card := by
    have eq : d = b + 3*η := by unfold b η; ring
    rw [eq] at high
    linarith [(div_le_iff₀ he).mp k]
  refine ⟨T,nt,fun p h => unit p (sub h),((div_le_iff₀ bp).mp ab).trans size,?_⟩
  intro p hp q hq e
  apply le_trans _ (iso p hp q hq e)
  unfold rad; rw [exp_le_exp]; linarith [(le_div_iff₀ bp).mpr size]
end
end ObjectiveTransport.Triple.CPZProof.Slice
