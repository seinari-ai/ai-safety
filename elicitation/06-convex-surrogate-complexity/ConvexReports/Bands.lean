import ConvexReports.Flats

/-!
# Classification on an open promise

The deleted center lies below a common threshold in every coordinate. During
an excursion along any ray, ties at the first threshold crossing are broken by
the distinct initial deficits. Open intervals of normalized excess, indexed by
label, witness the winning coordinate without inspecting the other coordinates.
-/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Bands
variable {Y : Type*} [Fintype Y]

def code (i : Y) : ℕ := (Fintype.equivFin Y i).val

theorem code_inj : Function.Injective (code (Y := Y)) :=
  Fin.val_injective.comp (Fintype.equivFin Y).injective

def slot (n : ℕ) : Set ℝ := Ioo (1/((n : ℝ)+2)) (1/((n : ℝ)+1))

def band (i : Y) : Set ℝ := ⋃ n : ℕ, slot (Nat.pair (code i) n)

theorem opened (i : Y) : IsOpen (band i) := isOpen_iUnion fun _ => isOpen_Ioo

theorem slot_order {x : ℝ} {m n : ℕ} (hx : x ∈ slot m) (hy : x ∈ slot n) : m ≤ n := by
  by_contra! h
  have hle : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by
    have hm : (n : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith
  exact (not_lt_of_ge (one_div_le_one_div_of_le (by positivity) hle)) (hy.1.trans hx.2)

theorem unique {i j : Y} {x : ℝ} (hi : x ∈ band i) (hj : x ∈ band j) : i = j := by
  obtain ⟨_,hm⟩ := mem_iUnion.mp hi
  obtain ⟨_,hn⟩ := mem_iUnion.mp hj
  exact code_inj (Nat.pair_eq_pair.mp (le_antisymm (slot_order hm hn) (slot_order hn hm))).1

theorem pos {i : Y} {r : ℝ} (h : r ∈ band i) : 0 < r := by
  obtain ⟨_,hm⟩ := mem_iUnion.mp h
  exact lt_trans (by positivity) hm.1

theorem arbitrarily_small (i : Y) {ε : ℝ} (hε : 0 < ε) : ∃ x ∈ band i, x < ε := by
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hε
  let k := Nat.pair (code i) n
  have hk : (n : ℝ) ≤ k := Nat.cast_le.mpr (Nat.right_le_pair _ _)
  obtain ⟨x,hx,hx'⟩ := exists_between (div_lt_div_of_pos_left (by norm_num : (0:ℝ) < 1)
    (by positivity : 0 < (k:ℝ) + 1) (by linarith : (k:ℝ)+1 < k+2))
  refine ⟨x,mem_iUnion.mpr ⟨n,hx,hx'⟩,hx'.trans_le ?_⟩
  exact (one_div_le_one_div_of_le (by positivity) (add_le_add_left hk 1)).trans hn.le

/-- The deficit at the deleted center. -/
def b (i : Y) : ℝ := (code i : ℝ) + 1

theorem bpos (i : Y) : 0 < b i := by unfold b; positivity

theorem binj : Function.Injective (b (Y := Y)) := by
  intro i j h
  exact code_inj (Nat.cast_injective (R := ℝ) (add_right_cancel h))

def cutoff (Y : Type*) [Fintype Y] : ℝ := 3 * ∑ i : Y, b i

def center (Y : Type*) [Fintype Y] : Vector Y := fun i => cutoff Y - b i

def mass (Y : Type*) [Fintype Y] : ℝ := ∑ i : Y, center Y i

theorem bsum (i : Y) : b i ≤ ∑ j : Y, b j :=
  Finset.single_le_sum (fun j _ => (bpos j).le) (Finset.mem_univ i)

theorem cutoff_pos (i : Y) : 0 < cutoff Y := by
  unfold cutoff
  linarith [bpos i,bsum i]

theorem center_pos (i : Y) : 0 < center Y i := by
  unfold center cutoff
  linarith [bpos i,bsum i]

theorem mass_pos [Nonempty Y] : 0 < mass Y :=
  Finset.sum_pos (fun i _ => center_pos i) Finset.univ_nonempty

/-- If every coordinate lies below its upper wall then all coordinates
are positive, by the total-mass constraint. -/
theorem inside {p : Vector Y} (hs : ∑ i, p i = mass Y) (h : ∀ i, p i < cutoff Y + b i)
    (i : Y) : 0 < p i := by
  let g (j : Y) := cutoff Y + b j - p j
  have hu : g i ≤ ∑ j, g j := Finset.single_le_sum (fun j _ => (sub_nonneg.mpr (h j).le))
    (Finset.mem_univ i)
  have he : (∑ j, g j) = 2 * ∑ j : Y, b j := by
    simp only [g,Finset.sum_sub_distrib,Finset.sum_add_distrib,hs,mass,center]
    ring
  rw [he] at hu
  unfold g cutoff at hu
  linarith [bpos i,bsum i]

def excess (p : Vector Y) (i : Y) := (p i - cutoff Y)/b i

/-- An open region in the space of masses. A promised law lies here and
also on the fixed total-mass hyperplane. -/
def Patch (i : Y) : Set (Vector Y) := {p | (∀ j, 0 < p j) ∧ excess p i ∈ band i ∧
  (∀ j, j ≠ i → p j < p i) ∧ (∀ j, p j < cutoff Y ∨ excess p j ∈ band i)}

theorem patch_open (i : Y) : IsOpen (Patch i) := by
  have hc (j : Y) : Continuous (fun p : Vector Y => excess p j) :=
    ((continuous_apply j).sub continuous_const).div_const _
  unfold Patch
  simp only [ofPred_and,ofPred_forall]
  refine IsOpen.inter (isOpen_iInter_of_finite (fun j => isOpen_lt continuous_const
    (continuous_apply j))) (IsOpen.inter ((opened i).preimage (hc i)) (IsOpen.inter ?_ ?_))
  · exact isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (continuous_apply j) (continuous_apply i)
  · exact isOpen_iInter_of_finite fun j =>
      (isOpen_lt (continuous_apply j) continuous_const).union ((opened i).preimage (hc j))

/-- A nonzero constant-mass direction always increases some coordinate. -/
theorem upward {x : Vector Y} (hx : x ≠ 0) (hz : ∑ j, x j = 0) : ∃ j, 0 < x j := by
  by_contra! h
  exact hx (funext fun j => (Finset.sum_eq_zero_iff_of_nonpos (fun k _ => h k)).mp hz j
    (Finset.mem_univ j))

/-- First crossing time, then the largest initial deficit among all ties. -/
theorem hit {x : Vector Y} (hx : x ≠ 0) (hz : ∑ j, x j = 0) :
    ∃ (i : Y) (t : ℝ), 0 < t ∧ t*x i = b i ∧ ∀ j, t*x j ≤ b j ∧
      (t*x j = b j → b j ≤ b i) := by
  obtain ⟨k,hk⟩ := upward hx hz
  let u (j : Y) := x j / b j
  obtain ⟨m,_,hm⟩ := Finset.univ.exists_max_image u ⟨k,Finset.mem_univ _⟩
  have hp : 0 < u m := (div_pos hk (bpos _)).trans_le (hm k (Finset.mem_univ _))
  let t := (u m)⁻¹
  have ht : 0 < t := inv_pos.mpr hp
  have he : t * u m = 1 := inv_mul_cancel₀ hp.ne'
  have hu (j : Y) : t*x j ≤ b j := by
    have h := (mul_le_mul_of_nonneg_left (hm j (Finset.mem_univ _)) ht.le).trans_eq he
    rwa [show u j = x j / b j from rfl,← mul_div_assoc,div_le_iff₀ (bpos _),one_mul] at h
  have htie : t*x m = b m := by
    rw [show u m = x m / b m from rfl,← mul_div_assoc,div_eq_iff (bpos _).ne',one_mul] at he
    exact he
  let s := Finset.univ.filter fun j => t*x j = b j
  obtain ⟨i,hi,hi'⟩ := s.exists_max_image b ⟨m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,htie⟩⟩
  exact ⟨i,t,ht,(Finset.mem_filter.mp hi).2,fun j => ⟨hu j,fun h => hi' j
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)⟩⟩

/-- Just beyond the first hit all non-tied coordinates stay below the wall. -/
theorem step {x : Vector Y} {t : ℝ} (i : Y) : ∃ r ∈ band i, r < 1 ∧
    ∀ j, t*x j < b j → (1+r)*t*x j < b j := by
  have h : ∀ᶠ r : ℝ in 𝓝 0, ∀ j, t*x j < b j → (1+r)*t*x j < b j := by
    refine eventually_all.mpr (fun j => eventually_all.mpr (fun hj => ?_))
    have hc : Continuous (fun r : ℝ => (1+r)*t*x j) := by fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp (h.and (eventually_lt_nhds zero_lt_one))
  obtain ⟨r,hr,hr'⟩ := arbitrarily_small i hε
  have hk := he (y := r) (by simpa [Real.dist_eq,abs_of_pos (pos hr)])
  exact ⟨r,hr,hk.2,hk.1⟩

/-- Every direction reaches a promised point with an increased winning mass. -/
theorem ray {x : Vector Y} (hx : x ≠ 0) (hz : ∑ j, x j = 0) :
    ∃ (i : Y) (s : ℝ), 0 < s ∧ 0 < x i ∧ center Y + s • x ∈ Patch i := by
  obtain ⟨i,t,ht,hi,h⟩ := hit hx hz
  obtain ⟨r,hr,hr',hu⟩ := step (x := x) (t := t) i
  have hp := pos hr
  let s := (1+r)*t
  let p := center Y + s • x
  have hs : 0 < s := mul_pos (by linarith) ht
  have hx' : 0 < x i := pos_of_mul_pos_right (hi.trans_gt (bpos _)) ht.le
  have he (j : Y) : p j = cutoff Y - b j + (1+r)*t*x j := rfl
  have tie (j : Y) (hj : t*x j = b j) : p j = cutoff Y + r*b j := by
    rw [he,mul_assoc (1+r),hj]; ring
  have below (j : Y) (hj : t*x j ≠ b j) : p j < cutoff Y := by
    rw [he]; linarith [hu j (lt_of_le_of_ne (h j).1 hj)]
  have hcut (j : Y) (hj : t*x j = b j) : excess p j ∈ band i := by
    unfold excess
    rwa [tie j hj,add_sub_cancel_left,mul_div_cancel_right₀ _ (bpos _).ne']
  have hm : (∑ j, p j) = mass Y := by
    simp [p,Pi.add_apply,Pi.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,hz,mass]
  have hall (j : Y) : p j < cutoff Y + b j := by
    by_cases hj : t*x j = b j
    · rw [tie j hj]; linarith [mul_lt_mul_of_pos_right hr' (bpos j)]
    · linarith [below j hj,bpos j]
  refine ⟨i,s,hs,hx',inside hm hall,hcut i hi,fun j hji => ?_,fun j => ?_⟩
  · change p j < p i
    rw [tie i hi]
    by_cases hj : t*x j = b j
    · rw [tie j hj]
      exact add_lt_add_right (mul_lt_mul_of_pos_left
        (lt_of_le_of_ne ((h j).2 hj) (binj.ne hji)) hp) _
    · exact (below j hj).trans (lt_add_of_pos_right _ (mul_pos hp (bpos i)))
  · exact or_iff_not_imp_left.mpr fun hj => hcut j (by_contra fun hn => hj (below j hn))

/-- Column space of mass-preserving perturbations. -/
def total (Y : Type*) [Fintype Y] : Vector Y →ₗ[ℝ] ℝ := ∑ j, LinearMap.proj j

theorem total_apply (p : Vector Y) : total Y p = ∑ j, p j := by
  simp [total,LinearMap.sum_apply]

theorem dim [Nonempty Y] : finrank ℝ (total Y).ker = Fintype.card Y - 1 := by
  have hr : (total Y).range = ⊤ := by
    rw [LinearMap.range_eq_top]
    intro z
    let i := Classical.arbitrary Y
    exact ⟨fun j => if j = i then z else 0,by simp [total_apply]⟩
  have hd := (total Y).finrank_range_add_finrank_ker
  rw [hr,finrank_top,finrank_self,finrank_pi] at hd
  omega

/-- Every constant-total experiment containing one promised observation in each
nonzero direction enjoys the same obstruction. -/
theorem radial_of_rays {I : Type*} {P : I → Vector Y} {w : I → Y}
    (hP : ∀ i, P i ∈ Patch (w i))
    (hr : ∀ x : Vector Y, x ≠ 0 → ∑ j, x j = 0 →
      ∃ (i : I) (s : ℝ), 0 < s ∧ 0 < x (w i) ∧ P i = center Y + s • x) :
    Radial P (fun i => {w i}) (center Y) (total Y).ker.subtype := by
  refine ⟨center_pos,fun i => (hP i).1,fun x hx => ?_⟩
  have hx' : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hz : ∑ j, x.val j = 0 := (total_apply x.val).symm.trans x.property
  obtain ⟨i,t,ht,hi,he⟩ := hr x.val hx' hz
  obtain ⟨j,s,hs,hj,hf⟩ := hr (-x.val) (neg_ne_zero.mpr hx') (by simp [hz])
  rw [smul_neg,← sub_eq_add_neg] at hf
  refine ⟨i,j,t,s,ht,hs,he,hf,disjoint_singleton.mpr ?_⟩
  intro h
  rw [h] at hi
  exact (neg_pos.mp hj).not_ge hi.le

structure Law (Y : Type*) [Fintype Y] where
  p : Vector Y
  w : Y
  valid : p ∈ Patch w
  fixed : ∑ j, p j = mass Y

theorem radial (Y : Type*) [Fintype Y] :
    Radial (Law.p (Y := Y)) (fun i => {i.w}) (center Y) (total Y).ker.subtype := by
  refine radial_of_rays Law.valid (fun x hx hz => ?_)
  obtain ⟨i,s,hs,hi,he⟩ := ray hx hz
  exact ⟨⟨_,i,he,by simp [Finset.sum_add_distrib,← Finset.mul_sum,hz,mass]⟩,s,hs,hi,rfl⟩

end ConvexReports.Bands
