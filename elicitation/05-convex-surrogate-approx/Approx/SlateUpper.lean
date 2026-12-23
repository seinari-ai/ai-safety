import Approx.Slate

/-! # Relative-height estimation for top-k

The same probes as for top-1 work for every list size. The order at an
optimum has additive inversion error at most 1/(m+1). A deviation trades
at most min(k,n−k) items.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Slate
open Targets Relative
open Signs (ListK)

variable {Y : Type*} [Fintype Y] {k m : ℕ} {ε τ : ℝ}

omit [Fintype Y] in
theorem exchange {p : Vector Y} {a : ListK Y k}
    (ha : a ∈ winners fun b : ListK Y k => ∑ i ∈ b.val, p i)
    {i j : Y} (hi : i ∈ a.val) (hj : j ∉ a.val) : p j ≤ p i := by
  have hf : j ∉ a.val.erase i := fun h => hj (mem_of_mem_erase h)
  let b : ListK Y k := ⟨insert j (a.val.erase i),by
    rw [card_insert_of_notMem hf,card_erase_of_mem hi]
    have := card_pos.mpr (show a.val.Nonempty from ⟨i,hi⟩); have := a.property; omega⟩
  have h : ∑ x ∈ insert j (a.val.erase i), p x ≤ ∑ x ∈ a.val, p x := ha b
  rw [sum_insert hf,sum_erase_eq_sub hi] at h
  linarith

theorem trade {p : Vector Y} {a : ListK Y k} (hτ : 0 ≤ τ)
    (ht : ((min k (Fintype.card Y - k) : ℕ):ℝ)*τ ≤ ε)
    (h : ∀ i ∈ a.val, ∀ j ∉ a.val, p j ≤ p i + τ) : a ∈ near (gain Y k) ε p := by
  intro b
  let U := a.val \ b.val
  let V := b.val \ a.val
  have hc : #U = #V := card_sdiff_comm (a.property.trans b.property.symm)
  have hU : #U ≤ min k (Fintype.card Y-k) := by
    refine le_min ((card_le_card sdiff_subset).trans_eq a.property) ?_
    exact (card_le_card (show U ⊆ b.valᶜ from fun _ hi => mem_compl.mpr (mem_sdiff.mp hi).2)).trans_eq
      (by rw [card_compl,b.property])
  have hm : ∑ j ∈ V, p j ≤ ∑ i ∈ U, (p i + τ) := by
    rcases U.eq_empty_or_nonempty with he|he
    · have hh : V = ∅ := card_eq_zero.mp (by rw [← hc,he,card_empty])
      simp [he,hh]
    obtain ⟨i,hi,hh⟩ := U.exists_min_image p he
    apply (sum_le_card_nsmul V _ (p i + τ) (fun j hj =>
        h i (mem_sdiff.mp hi).1 j (mem_sdiff.mp hj).2)).trans
    rw [← hc,← sum_const]
    exact sum_le_sum fun j hj => add_le_add_left (hh j hj) _
  have hu := (mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hU) hτ).trans ht
  rw [sum_add_distrib,sum_const,nsmul_eq_mul] at hm
  rw [value,value,← sum_inter_add_sum_sdiff b.val a.val,← sum_inter_add_sum_sdiff a.val b.val,
    inter_comm b.val]
  unfold U V at hm
  unfold U at hu
  linarith

variable [NeZero m]

def estimate (e : Y → ℝ) (u : Space m) (i : Y) :=
  univ.sup' univ_nonempty fun j : J m => score e u (j,i)

def readout (e : Y → ℝ) (u : Space m) (a : ListK Y k) := ∑ i ∈ a.val, estimate e u i

omit [Fintype Y] in
theorem cont (e : Y → ℝ) (a : ListK Y k) : Continuous (fun u : Space m => readout e u a) := by
  refine continuous_finsetSum _ (fun i _ => ?_)
  have h := Continuous.finset_sup' univ_nonempty (fun (j : J m) _ => continuous_score
    (e := e) (j,i))
  convert h using 1
  ext u; simp [estimate,Finset.sup'_apply]

theorem order {e : Y → ℝ} (he : Probe.Spaced e) {p : Law Y} {u : Space m}
    (hb : Best (loss e m) p.val u) (hl : 1 ≤ (m+1:ℝ)*τ) (i j : Y)
    (h : estimate e u j ≤ estimate e u i) : p.val j ≤ p.val i + τ := by
  rcases le_or_gt (p.val j) τ with hj|hj
  · linarith [p.property.1 i]
  obtain ⟨t,ht⟩ := cover p e j hl hj
  obtain ⟨r,_,hr⟩ := exists_mem_eq_sup' (univ_nonempty (α := J m)) (fun r => score e u (r,i))
  have hw : score e u (t,j) ≤ score e u (r,i) := (le_sup' (fun r => score e u (r,j)) (mem_univ t)).trans
    (h.trans_eq hr)
  exact sub_le_iff_le_add.mp (ht.trans (Relative.compare he hb r t i j ((sub_pos.mpr hj).trans_le ht) hw))

variable [Nonempty (ListK Y k)]

/-- The upper bound includes the endpoint. -/
theorem upper (hε : 0 ≤ ε) (ht : (min k (Fintype.card Y-k):ℕ) ≤ (m+1:ℝ)*ε) :
    dim (gain Y k) hε ≤ 2*m-1 := by
  let τ := 1/(m+1:ℝ)
  have hp : 0 < (m+1:ℝ) := by positivity
  have hτ : 0 ≤ τ := by unfold τ; positivity
  have hs : 1 ≤ (m+1:ℝ)*τ := by unfold τ; rw [mul_div_cancel₀ _ hp.ne']
  have hu : ((min k (Fintype.card Y - k) : ℕ):ℝ)*τ ≤ ε := by
    unfold τ; rw [← mul_div_assoc,mul_one,div_le_iff₀' hp]; exact ht
  let e := Probe.code (Y := Y)
  refine minimal hε (can_of_both (compact_scores (L := Relative.loss e m) convexity coercive
    (readout e) (cont e) id (fun p u hb a ha => ?_)) dim_space)
  exact trade hτ hu (fun i hi j hj => order Probe.spaced hb hs i j (exchange ha hi hj))

omit [NeZero m] in
theorem full [Nonempty Y] (hε : 0 ≤ ε) : dim (gain Y k) hε ≤ Fintype.card Y-1 := by
  exact minimal hε (can_of_both (enlarge (Γ := fun p : Law Y => winners (fun a => gain Y k a p.val))
    (Δ := fun p => near (gain Y k) ε p.val) (fun _ _ hi j => (sub_nonpos.mpr (hi j)).trans hε)
    (full_upper (fun v a => gain Y k a v) (fun a => (gain Y k a).continuous_of_finiteDimensional))) (dim_coord _))

end ConvexReports.Approx.Slate
