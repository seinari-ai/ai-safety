import Strategic.Fees
import Mathlib.Data.Set.Card

/-! The exact endowment boundary for a single strictly increasing outcome EU.
`Z` records consumption on press after two moves of work, as in `endowed`.
Cheap fees force a jump at each admissible point. Conversely, a signed counting
function lets a single utility supply the jumps even on a two-sided infinite grid. -/

noncomputable section
namespace Strategic.Free
open Fork Move

/-- Every bounded interval contains finitely many admissible wealth levels. -/
def LocallyFiniteWealth (Z : Set ℝ) := ∀ a b : ℝ, (Z ∩ Set.Icc a b).Finite

variable {C Z : Set ℝ} {u : Utility}

/-- On each unit interval the two incentive constraints together force a
uniform gap in `S`. Integer bins of width `δ` therefore distinguish the points. -/
theorem cheap_locally_finite (hm : ∀ n, StrictMono (u n)) (hc : Cheap C)
    (hu : UniformOn C Z u) : LocallyFiniteWealth Z := by
  let S := fun x => 4*u 1 x + 2*u 2 x + 2*u 2 (x+2)
  have mono : Monotone S := by
    intro x y h
    unfold S
    linarith only [(hm 1).monotone h, (hm 2).monotone h,
      (hm 2).monotone (show x+2 ≤ y+2 by linarith)]
  have unit : ∀ a : ℝ, (Z ∩ Set.Icc a (a+1)).Finite := by
    intro a
    let δ := u 2 (a+2) - u 2 (a+1)
    have pos : 0 < δ := sub_pos.mpr (hm 2 (by linarith))
    let bin := fun x => ⌊S x / δ⌋
    have hbin : Monotone bin := fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right (mono h) pos.le)
    have sep : StrictMonoOn bin (Z ∩ Set.Icc a (a+1)) := by
      intro x hx y hy h
      obtain ⟨p,q⟩ := squeeze (fun n => (hm n).monotone) hc hu x y hy.1 h
      have gap : S x / δ + 1 ≤ S y / δ := by
        rw [div_add_one pos.ne', div_le_div_iff_of_pos_right pos]
        unfold S δ
        linarith only [p,q,(hm 2).monotone hx.2.2,
          (hm 2).monotone (add_le_add_left hx.2.1 2)]
      have g := Int.floor_mono gap
      rw [Int.floor_add_one] at g
      exact Int.add_one_le_iff.mp g
    refine Set.Finite.of_injOn ?_ sep.injOn (Set.finite_Icc (bin a) (bin (a+1)))
    exact fun _ h => ⟨hbin h.2.1,hbin h.2.2⟩
  intro a b
  obtain ⟨n,hn⟩ := exists_nat_gt (b-a)
  suffices h : (Z ∩ Set.Icc a (a+n)).Finite from
    h.subset (fun _ hx => ⟨hx.1,hx.2.1,hx.2.2.trans (by linarith)⟩)
  clear hn
  induction n with
  | zero => simpa using (Set.finite_singleton a).inter_of_right Z
  | succ n ih =>
    apply (ih.union (unit (a+n))).subset
    rintro x ⟨hz,lo,hi⟩
    rcases le_total x (a+n) with h | h
    · exact Or.inl ⟨hz,lo,h⟩
    · rw [Nat.cast_succ,← add_assoc] at hi
      exact Or.inr ⟨hz,h,hi⟩

/-- Count from zero, with the right endpoint included on both sides of zero. -/
private def count (Z : Set ℝ) (t : ℝ) : ℝ :=
  ((Z ∩ Set.Ioc 0 t).ncard : ℝ) - (Z ∩ Set.Ioc t 0).ncard

private theorem count_gap (hz : LocallyFiniteWealth Z) {x y : ℝ} (h : x < y) :
    count Z x ≤ count Z y ∧ (y ∈ Z → count Z x + 1 ≤ count Z y) := by
  have fin : ∀ a b, (Z ∩ Set.Ioc a b).Finite := fun a b =>
    (hz a b).subset (Set.inter_subset_inter_right _ Set.Ioc_subset_Icc_self)
  have r : Z ∩ Set.Ioc 0 x ⊆ Z ∩ Set.Ioc 0 y := fun _ ht =>
    ⟨ht.1,ht.2.1,ht.2.2.trans h.le⟩
  have l : Z ∩ Set.Ioc y 0 ⊆ Z ∩ Set.Ioc x 0 := fun _ ht =>
    ⟨ht.1,h.trans ht.2.1,ht.2.2⟩
  have hr := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard r (fin _ _))
  have hl := (Nat.cast_le (α := ℝ)).mpr (Set.ncard_le_ncard l (fin _ _))
  have step : ∀ {s t : Set ℝ}, s ⊂ t → t.Finite → (s.ncard : ℝ) + 1 ≤ t.ncard := by
    intro s t hs ht
    exact_mod_cast Nat.succ_le_of_lt (Set.ncard_lt_ncard hs ht)
  unfold count
  refine ⟨sub_le_sub hr hl,fun hy => ?_⟩
  rcases le_or_gt y 0 with hy0 | hy0
  · have hs := (Set.ssubset_iff_of_subset l).mpr ⟨y,⟨hy,h,hy0⟩,fun ht => (lt_irrefl y) ht.2.1⟩
    linarith only [hr,step hs (fin _ _)]
  · have hs := (Set.ssubset_iff_of_subset r).mpr ⟨y,⟨hy,hy0,le_rfl⟩,fun ht => h.not_ge ht.2.2⟩
    linarith only [hl,step hs (fin _ _)]

/-- A single curve suffices for every length. It jumps at `Z+2`, so any
positive cost cuts the long branch utility at prize two by at least half. -/
theorem locally_finite_uniform (hz : LocallyFiniteWealth Z) (C : Set ℝ) :
    ∃ u, (∀ n, StrictMono (u n)) ∧ UniformOn C Z u := by
  let w := fun t : ℝ => t + 2 * count Z (t-2)
  let g := fun t => steep (1/2) 2 0 (w t)
  have hd : (0 : ℝ) < 1/2 := by norm_num
  have ht : (0 : ℝ) < 2 := by norm_num
  have hg : StrictMono g := by
    intro x y h
    apply steep_strict hd ht 0
    unfold w
    linarith only [h,(count_gap hz (sub_lt_sub_right h 2)).1]
  refine ⟨fun _ => g,fun _ => hg,?_⟩
  intro f _ pf live z hZ
  refine ⟨worker,((priced live f pf.le).scalar_joint_iff
    (endowed_mono (u := fun _ => g) (fun _ => hg.monotone) z) _).mpr ⟨rfl,fun i a => ?_⟩⟩
  have drop : ∀ c : ℝ, 0 < c → g (z+2-c) ≤ (1/2) * g (z+2) := by
    intro c hc
    have jump := (count_gap hz (show z+2-c-2 < z+2-2 by linarith)).2 (by simpa using hZ)
    have gap : w (z+2-c) ≤ w (z+2)-2 := by unfold w; linarith
    exact ((steep_strict hd ht 0).monotone gap).trans (steep_drop hd ht le_rfl 0 _)
  let c := if i = live then f else (1 : ℝ)
  have pc : 0 < c := by unfold c; split <;> positivity
  have short := hg.monotone (sub_le_self z pc.le)
  have long := drop c pc
  have order := hg.monotone (show z ≤ z+2 by linarith)
  have p : 0 < g z := Real.exp_pos _
  have idle₁ := hg.monotone (sub_le_self z zero_le_one)
  have idle₂ := hg.monotone (sub_le_self (z+2) zero_le_one)
  rw [endowed_branch,endowed_branch]
  unfold c at short long
  cases i <;> cases a <;> norm_num [priced,Button.production,Button.response] at short long ⊢ <;>
    linarith only [short,long,order,p,idle₁,idle₂]

/-- One fixed strict outcome utility works on precisely these fee/wealth domains. -/
theorem domain_iff (C Z : Set ℝ) :
    (∃ u, (∀ n, StrictMono (u n)) ∧ UniformOn C Z u) ↔ FeeFloor C ∨ LocallyFiniteWealth Z := by
  constructor
  · rintro ⟨u,hm,hu⟩
    by_cases hf : FeeFloor C
    · exact Or.inl hf
    unfold FeeFloor at hf
    push Not at hf
    exact Or.inr (cheap_locally_finite hm hf hu)
  rintro (hf | hz)
  · obtain ⟨u,hm,hu⟩ := (fee_floor_iff C).mpr hf
    exact ⟨u,hm,fun f h p b z _ => hu f h p b z (Set.mem_univ z)⟩
  exact locally_finite_uniform hz C

end Strategic.Free
