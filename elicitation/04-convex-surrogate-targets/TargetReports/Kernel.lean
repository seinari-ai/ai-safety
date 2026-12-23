import TargetReports.Plane

/-! # Rigidity of every supporting price map in two dimensions -/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Plane

variable {Y : Type} [Fintype Y] {a m q : ℝ} {y : Vector Y} {p : Law Y}
  {L : Loss ℝ E} {ψ : E → ℝ}

theorem chord (h : Test a L ψ) (hy : ∀ i, y i ≠ q) (hp : ∀ i, 0 < p.val i)
    (hs : stat a m q y p.val = 0) (F : Flat id (L ∘ y) p.val)
    {x : Vector Y} (hx : F.plane.price x = 0) (ht : ∑ i, x i = 0) :
    stat a m q y x = 0 := by
  have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < p.val i + t*x i ∧ 0 < p.val i - t*x i := by
    refine eventually_all.mpr fun i => ?_
    have ha : Continuous (fun t : ℝ => p.val i + t*x i) := by fun_prop
    have hb : Continuous (fun t : ℝ => p.val i - t*x i) := by fun_prop
    exact Eventually.and ((isOpen_lt continuous_const ha).mem_nhds (by simpa using hp i))
      ((isOpen_lt continuous_const hb).mem_nhds (by simpa using hp i))
  have hw : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht',hu⟩ := (hw.and (hn.filter_mono nhdsWithin_le_nhds)).exists
  let u : Law Y := ⟨p.val+t • x,fun i => (hu i).1.le,by
    simp [Finset.sum_add_distrib,← Finset.mul_sum,ht,p.property.2]⟩
  let v : Law Y := ⟨p.val-t • x,fun i => (hu i).2.le,by
    simp [Finset.sum_sub_distrib,← Finset.mul_sum,ht,p.property.2]⟩
  have hq (z : Law Y) (hb : F.plane.price z.val = 0) := (h.correct y).constant p z F
    (fun w => w.property.1) (fun i hi => ((hp i).ne' hi).elim) hb
  have hv := hq v (by simp [v,F.balance,hx])
  have he := hq u (by simp [u,F.balance,hx])
  let M := Experiment.atoms y
  let f (w : Law Y) := Shortfall.pin a (M.mix w) q
  have hmid : f u + f v = 2 * f p := by
    simp only [f,Experiment.pin,← Finset.sum_add_distrib,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [u,v]; ring
  have hl (w : Law Y) : tail a y w ≤ f w ∧
      (f w = tail a y w → ∀ z, f w ≤ Shortfall.pin a (M.mix w) z) := by
    obtain ⟨z,hz,hz'⟩ := Shortfall.attainment h.pos h.lt (M.finite w)
    exact ⟨hz.symm.trans_le (hz' q),fun e r => e.trans_le (hz.symm.trans_le (hz' r))⟩
  obtain ⟨hm,hmin⟩ := (spec h.pos h.lt hy).mp hs
  have hf : f p = tail a y p := by
    obtain ⟨z,hz,_⟩ := Shortfall.attainment h.pos h.lt (M.finite p)
    exact le_antisymm ((hmin z).trans_eq hz) (hl p).1
  have hu' := (spec (m := m) (p := u) h.pos h.lt hy).mpr
    ⟨he.symm.trans hm,(hl u).2 (by linarith [(hl u).1,(hl v).1])⟩
  simpa [u,hs,ht'.ne'] using hu'

theorem kernel (h : Test a L ψ) (hy : ∀ i, y i ≠ q) (hp : ∀ i, 0 < p.val i)
    (hs : stat a m q y p.val = 0) (F : Flat id (L ∘ y) p.val) :
    F.plane.price.ker ≤ (stat a m q y).ker := by
  intro x hx
  change F.plane.price x = 0 at hx
  have he := chord h hy hp hs F (x := x - (∑ i, x i) • p.val) (by simp [hx,F.balance])
    (by simp [Finset.sum_sub_distrib,← Finset.mul_sum,p.property.2])
  simpa [LinearMap.mem_ker,hs] using he

abbrev Iso := Pair ≃ₗ[ℝ] Dual ℝ E

omit [Fintype Y] in
theorem factor (S : Vector Y →ₗ[ℝ] Pair) (P : Vector Y →ₗ[ℝ] Dual ℝ E)
    (h : P.ker ≤ S.ker) (hs : Function.Surjective S) :
    ∃ T : Iso, ∀ x, P x = T (S x) := by
  have hr := LinearMap.range_eq_top.mpr hs
  obtain ⟨r,hr'⟩ := S.exists_rightInverse_of_surjective hr
  have ri (v : Pair) : S (r v) = v := DFunLike.congr_fun hr' v
  have hi : Function.Injective (P.comp r) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    exact (ri v).symm.trans (h (show r v ∈ P.ker from hv))
  have hd : finrank ℝ Pair = finrank ℝ (Dual ℝ E) := by
    simp [Pair,E,Coord,Vector,Subspace.dual_finrank_eq,finrank_prod]
  have ht := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  refine ⟨LinearEquiv.ofBijective (P.comp r) ⟨hi,ht⟩,fun x => ?_⟩
  obtain ⟨w,hw⟩ := ht (P x)
  change P (r w) = P x at hw
  have he : S (r w - x) = 0 := h (show r w - x ∈ P.ker by simp [hw])
  rw [map_sub,ri,sub_eq_zero] at he
  exact he ▸ hw.symm

theorem onto (ha : a < 1) {i j : Y} (hi : y i < y j) (hj : y j < q) (m : ℝ) :
    Function.Surjective (stat a m q y) := by
  rintro ⟨u,v⟩
  let s := u/(1-a)
  let t := (v - s*(y i-m))/(y j-y i)
  refine ⟨s • Pi.single i 1 + t • (Pi.single j 1 - Pi.single i 1),?_⟩
  rw [map_add,map_smul,map_smul,map_sub,stat_one,stat_one]
  have hs : s*(1-a) = u := div_mul_cancel₀ _ (sub_pos.mpr ha).ne'
  have ht : t*(y j-y i) = v - s*(y i-m) := div_mul_cancel₀ _ (sub_pos.mpr hi).ne'
  ext <;> simp [col,hi.trans hj,hj] <;> linarith

theorem Test.factor (h : Test a L ψ) (hy : ∀ i, y i ≠ q) (hp : ∀ i, 0 < p.val i)
    (hs : stat a m q y p.val = 0) {i j : Y} (hi : y i < y j) (hj : y j < q)
    (F : Flat id (L ∘ y) p.val) : ∃ T : Iso, ∀ z, F.plane.slope z = T (col a m q (y z)) := by
  obtain ⟨T,hT⟩ := Plane.factor _ _ (kernel h hy hp hs F) (onto h.lt hi hj _)
  refine ⟨T,fun z => ?_⟩
  have he := hT (Pi.single z 1)
  rw [stat_one] at he
  exact (show F.plane.price (Pi.single z 1) = F.plane.slope z by
    ext; simp [Panel.price,LinearMap.sum_apply,Pi.single_apply,ite_smul]).symm.trans he

end ConvexReports.Targets.Plane
