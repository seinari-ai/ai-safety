import Approx.Sweep

/-! # The first top-k plateau, for every nontrivial list size -/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Sweep
open Targets Targets.Sphere Signs

variable {Y : Type*} [Fintype Y] [Nonempty Y] {k : ℕ} {ε : ℝ}
  [Nonempty (ListK Y (k+1))]

theorem total (x : Directions Y) : 0 < ∑ i, fill k x i := by
  obtain ⟨i,hi⟩ := extreme x
  exact sum_pos' (fun i _ => nonneg _ _) ⟨i,mem_univ _,zero_lt_one.trans_eq (high hi).1.symm⟩

theorem small (x : Directions Y) : ∑ i, fill k x i ≤ ((Fintype.card Y-1:ℕ):ℝ) := by
  obtain ⟨i,hi⟩ := extreme (-x)
  have hz : fill k x i = 0 := by simpa only [neg_neg] using (high (k := k) hi).2.1
  rw [← sum_erase_add _ _ (mem_univ i),hz,add_zero]
  simpa only [nsmul_eq_mul,mul_one,card_erase_of_mem (mem_univ i),card_univ] using
    sum_le_card_nsmul (univ.erase i) (fill k x) 1 (fun _ _ => min_le_left ..)

def law (k : ℕ) [Nonempty (ListK Y (k+1))] (x : Directions Y) : Law Y :=
  ⟨fun i => fill k x i / ∑ j, fill k x j,
    fun _ => div_nonneg (nonneg _ _) (total x).le,by rw [← sum_div,div_self (total x).ne']⟩

theorem continuous : Continuous (obs ∘ law (Y := Y) k) := by
  have h (i : Y) : Continuous (fun x : Directions Y => fill k x i) :=
    continuous_const.min (continuous_const.max ((rise.sub continuous_const).add (flow i)))
  exact continuous_pi fun i => (h i).div (continuous_finsetSum _ fun j _ => h j)
    (fun x => (total x).ne')

variable {x : Directions Y} {a : ListK Y k}

theorem avoid (hε : 0 ≤ ε) (ht : ((Fintype.card Y-1:ℕ):ℝ)*ε < 1)
    (ha : a ∈ near (Slate.gain Y k) ε (law k x).val)
    {i : Y} (hi : i ∉ a.val) (he : fill k x i = 1) : ∀ j ∈ a.val, 0 < fill k x j := by
  intro j hj
  have hn : i ∉ a.val.erase j := fun e => hi (mem_of_mem_erase e)
  let b : ListK Y k := ⟨insert i (a.val.erase j),by
    rw [card_insert_of_notMem hn,card_erase_add_one hj,a.property]⟩
  have hh := ha b
  rw [Slate.value,Slate.value,show b.val = _ from rfl,sum_insert hn,sum_erase_eq_sub hj] at hh
  have hg : (law k x).val i - (law k x).val j ≤ ε := by linarith
  simp only [law,he,← sub_div,div_le_iff₀ (total x)] at hg
  linarith only [hg,ht,mul_le_mul_of_nonneg_left (small (k := k) x) hε]

/-- If a slate is positive in both laws then all but its most expensive
label are strictly past the cap. The two extremes also are, and both lie
outside. This violates the order statistic defining the water level. -/
theorem no_double (hk : 0 < k) (hp : ∀ j ∈ a.val, 0 < fill k x j)
    (hq : ∀ j ∈ a.val, 0 < fill k (-x) j) : False := by
  obtain ⟨i,hi,he⟩ := a.val.exists_max_image price (card_pos.mp (a.property.trans_gt hk))
  have hl := both (hp i hi) (hq i hi)
  have h₀ := lt_of_le_of_lt (show 0 ≤ price i from Nat.cast_nonneg _) hl
  obtain ⟨u,hu⟩ := extreme x
  obtain ⟨v,hv⟩ := extreme (-x)
  have ha := high (k := k) hu
  have hb := high (k := k) hv
  have hz : fill k x v = 0 := by simpa only [neg_neg] using hb.2.1
  have heq : bill x v ≤ 0 := by simpa [bill,odd] using hb.2.2
  have hne : u ≠ v := fun h => zero_ne_one (hz.symm.trans (h ▸ ha.1))
  have h₁ : u ∉ a.val.erase i := fun h => (hq u (mem_of_mem_erase h)).ne ha.2.1.symm
  have h₂ : v ∉ a.val.erase i := fun h => (hp v (mem_of_mem_erase h)).ne hz.symm
  let b : ListK Y (k+1) := ⟨insert u (insert v (a.val.erase i)),by
    rw [card_insert_of_notMem (by simp [hne,h₁]),card_insert_of_notMem h₂,
      card_erase_add_one hi,a.property]⟩
  obtain ⟨j,hj,h⟩ := few x h₀ b
  rcases mem_insert.mp hj with rfl|hj
  · linarith [ha.2.2]
  rcases mem_insert.mp hj with rfl|hj
  · linarith
  obtain ⟨hne,hj⟩ := mem_erase.mp hj
  have hh := step (he j hj) hne
  exact (not_le.mpr ((sub_le_self _ (abs_nonneg (swing x j))).trans_lt (hh.trans_lt hl))) h

/-- At one antipode the slate exchanges an included zero for an excluded one. -/
def safe (x : Directions Y) (a : ListK Y k) :=
  ∀ ⦃i⦄, i ∉ a.val → fill k x i = 1 → ∀ j ∈ a.val, 0 < fill k x j

theorem exclusive (hk : 0 < k) (ha : safe x a) (hb : safe (-x) a) : False := by
  obtain ⟨b,hb'⟩ := many (k := k) x
  have hs : ¬ b.val ⊆ a.val := fun h => by have := card_le_card h; rw [a.property,b.property] at this; omega
  obtain ⟨i,hi,hn⟩ := not_subset.mp hs
  have flip (y : Directions Y) (hy : safe (-y) a)
      (hh : ∀ j ∈ a.val, 0 < fill k y j) : ∀ j ∈ a.val, 0 < fill k (-y) j := by
    obtain ⟨u,hu⟩ := extreme (-y)
    have hz : fill k y u = 0 := by simpa only [neg_neg] using (high (k := k) hu).2.1
    exact hy (fun h => (hh u h).ne hz.symm) (high hu).1
  rcases capped (hb' i hi) with h|h
  · have hp := ha hn h
    exact no_double hk hp (flip x hb hp)
  have hq := hb hn h
  exact no_double hk hq (flip (-x) (by simpa) hq)

theorem conflict (hk : 0 < k) (hε : 0 ≤ ε) (ht : ((Fintype.card Y-1:ℕ):ℝ)*ε < 1)
    (x : Directions Y) : Disjoint (near (Slate.gain Y k) ε (law k x).val)
      (near (Slate.gain Y k) ε (law k (-x)).val) := by
  refine Set.disjoint_left.mpr fun a ha hb => ?_
  exact exclusive hk (fun _ => avoid hε ht ha) (fun _ => avoid hε ht hb)

variable [Nonempty (ListK Y k)]

omit [Nonempty (ListK Y (k+1))] in
theorem full (hk : 0 < k) (hn : k < Fintype.card Y) (hε : 0 ≤ ε)
    (ht : ((Fintype.card Y-1:ℕ):ℝ)*ε < 1) : dim (Slate.gain Y k) hε = Fintype.card Y-1 := by
  let _ : Nonempty (ListK Y (k+1)) := Signs.nonempty hn
  refine le_antisymm (Slate.full hε) ?_
  simpa only [dim_coord,Bands.dim] using simplex (law k) continuous
    (conflict hk hε ht) (via (spec (Slate.gain Y k) hε))

end ConvexReports.Approx.Sweep
