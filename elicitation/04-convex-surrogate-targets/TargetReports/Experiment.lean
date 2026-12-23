import TargetReports.Cuts

/-! # Both sides of the finite-mixture upper bound

Every finite family of integrable components gives a uniform bound on the
value, even when each law is unbounded in both directions. A second report
can recover the mixing weights, with a continuous decoder obtained by
minimizing over a common compact region of cuts. -/

noncomputable section
open Module MeasureTheory Set Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Experiment
variable {Y J : Type*} [Fintype Y] [Fintype J] (M : Experiment Y) (s : Spectrum J)

theorem bounded (r : Vector Y) : ∃ b : ℝ, ∀ p : Law Y, ∑ i, p.val i * r i ≤ b := by
  obtain ⟨b,hb⟩ := (finite_range r).bddAbove
  refine ⟨b,fun p => ?_⟩
  exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hb (mem_range_self i))
    (p.property.1 i)).trans_eq (by rw [← Finset.sum_mul,p.property.2,one_mul])

theorem bound : ∃ b, ∀ p, s.value (M.mix p) < b := by
  obtain ⟨b,hb⟩ := bounded (M.row s 0)
  exact ⟨b+1,fun p => (M.cut_le s p 0).trans_lt (by rw [M.at_cut]; linarith [hb p])⟩

theorem spectral : Value.Fits obs (fun p => s.value (M.mix p)) (Coord (Fintype.card J+1)) :=
  let ⟨_,hb⟩ := M.bound s
  M.upper s hb

theorem decoder {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ∃ f : Vector Y → ℝ, Continuous f ∧ ∀ p : Law Y, f p.val = Shortfall.cvar α (M.mix p) := by
  obtain ⟨b,hb'⟩ := bounded (fun i => Shortfall.pin α (M.law i) 0)
  obtain ⟨m,hm⟩ := bounded (fun i => ∫ y, y ∂M.law i)
  let K := Icc (-b) ((b+α⁻¹*m)/(α⁻¹-1))
  let F (v : Vector Y) (x : ℝ) := ∑ i, v i * Shortfall.pin α (M.law i) x
  have hF : Continuous ↿F := by
    apply continuous_finsetSum
    intro i _
    have h : Continuous (Shortfall.base α (M.law i)) := continuousOn_univ.mp
      ((Shortfall.extension ha (M.moment i)).convex.continuousOn isOpen_univ)
    exact ((continuous_apply i).comp continuous_fst).mul (h.comp (continuous_snd.prodMk continuous_const))
  refine ⟨fun v => sInf (F v '' K),isCompact_Icc.continuous_sInf hF,fun p => ?_⟩
  obtain ⟨q,he,hq⟩ := Shortfall.attainment ha hb (M.finite p)
  have h0 : Shortfall.pin α (M.mix p) q ≤ b := (hq 0).trans (by rw [M.pin]; exact hb' p)
  have hm' : (∫ y, y ∂M.mix p) ≤ m := (M.integral M.moment p).trans_le (hm p)
  have hK : q ∈ K := by
    obtain ⟨hl,hr⟩ := Shortfall.bounds ha (M.finite p) q
    refine ⟨neg_le.mp (hl.trans h0),(le_div_iff₀' (sub_pos.mpr ((one_lt_inv₀ ha).mpr hb))).mpr ?_⟩
    linarith [mul_le_mul_of_nonneg_left hm' (inv_pos.mpr ha).le]
  apply IsLeast.csInf_eq
  refine ⟨⟨q,hK,(M.pin p _ _).symm.trans he⟩,?_⟩
  rintro _ ⟨x,_,rfl⟩
  exact he.symm.trans_le ((hq _).trans_eq (M.pin p α x))

theorem weights [Nonempty Y] :
    Value.Fits obs (fun p => s.value (M.mix p)) (Coord (Fintype.card Y-1)) := by
  obtain ⟨f,g,hg,hf⟩ := reconstruction (Y := Y)
  choose D hD hd using fun j => M.decoder (s.pos j) (s.lt j)
  let k (j) := (LinearMap.proj j).comp f
  let L := squares 1 k
  let ψ := fun u => ∑ j, s.w j * D j (g u)
  have hp : Continuous ψ := continuous_finsetSum _ fun j _ => continuous_const.mul ((hD j).comp hg)
  have he (p : Law Y) : ψ (f p.val) = s.value (M.mix p) := by
    unfold ψ; rw [hf p.val p.property.2]; simp_rw [hd]; rfl
  have eq (p : Law Y) (u) : risk L p.val u - risk L p.val (f p.val) =
      ∑ j, (u j-f p.val j)^2 := squares_regret one_pos p.property.2 k u
  have hb (p : Law Y) : Best L p.val (f p.val) := fun u => sub_nonneg.mp
    ((Finset.sum_nonneg (fun _ _ => sq_nonneg _)).trans_eq (eq p u).symm)
  have ht (p : Law Y) (u) (j) : (u j-f p.val j)^2 ≤ risk L p.val u - risk L p.val (f p.val) := by
    rw [eq]; exact Finset.single_le_sum (f := fun i => (u i-f p.val i)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  refine ⟨L,ψ,squares_convex one_pos k,fun p => ⟨⟨_,hb p⟩,fun u hu => ?_⟩,fun ε hε p => ?_⟩
  · have he' : u = f p.val := by
      ext j
      by_contra hn
      have h' : risk L p.val u ≤ risk L p.val (f p.val) := hu _
      linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),ht p u j]
    exact he' ▸ he p
  obtain ⟨δ,hδ,hd'⟩ := Metric.continuousAt_iff.mp (hp.continuousAt (x := f p.val)) ε hε
  refine ⟨(hb p).finiteRisk,f p.val,δ^2,by positivity,fun u hu => le_of_not_gt fun hh => hu ?_⟩
  change dist (ψ u) (s.value (M.mix p)) < ε
  rw [← he]
  apply hd'
  rw [dist_eq_norm,pi_norm_lt_iff hδ]
  intro j
  have h' : risk L p.val u < risk L p.val (f p.val) + δ^2 := hh
  have hj : (u j - f p.val j)^2 < δ^2 := by linarith [ht p u j]
  simpa [Real.norm_eq_abs,abs_of_pos hδ] using sq_lt_sq.mp hj

theorem upper_min [Nonempty Y] : Value.Fits obs (fun p => s.value (M.mix p))
    (Coord (min (Fintype.card Y - 1) (Fintype.card J+1))) := by
  rcases le_total (Fintype.card Y - 1) (Fintype.card J+1) with h|h
  · rw [min_eq_left h]; exact M.weights s
  rw [min_eq_right h]; exact M.spectral s

end ConvexReports.Targets.Experiment
