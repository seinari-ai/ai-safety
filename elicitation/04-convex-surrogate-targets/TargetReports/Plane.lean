import TargetReports.Baseline

/-! # Finite-support tests of a full-plane competitor

At an atom-free cut, a prescribed low mass and conditional mean are the
zero set of a two-coordinate linear map on unnormalized law vectors.
Every balanced price vector at a positive law lies in this kernel. -/

noncomputable section
open Set MeasureTheory Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Plane

abbrev E := Coord 2
abbrev Pair := ℝ × ℝ

variable {Y : Type} [Fintype Y] {a m q : ℝ} {y : Vector Y} {p : Law Y}

def col (a m q y : ℝ) : Pair := if y < q then (1-a,y-m) else (-a,0)

def stat (a m q : ℝ) (y : Vector Y) : Vector Y →ₗ[ℝ] Pair :=
  ∑ i, (LinearMap.proj i : Vector Y →ₗ[ℝ] ℝ).smulRight (col a m q (y i))

theorem stat_apply (a m q : ℝ) (y x : Vector Y) :
    stat a m q y x = ∑ i, x i • col a m q (y i) := by
  simp [stat,LinearMap.sum_apply]

theorem stat_one (a m q : ℝ) (y : Vector Y) (i : Y) :
    stat a m q y (Pi.single i 1) = col a m q (y i) := by
  simp [stat_apply,Pi.single_apply,ite_smul]

abbrev tail (a : ℝ) (y : Vector Y) (p : Law Y) := Shortfall.cvar a ((Experiment.atoms y).mix p)

/-- This promise follows by restriction from either conditional criterion. -/
structure Test (a : ℝ) (L : Loss ℝ E) (ψ : E → ℝ) : Prop where
  pos : 0 < a
  lt : a < 1
  convex : ConvexLoss L
  correct : ∀ {Y : Type} [Fintype Y] (y : Vector Y), Value.Correct obs (tail a y) (L ∘ y) ψ

variable {L : Loss ℝ E} {ψ : E → ℝ}

theorem of_real (ha : 0 < a) (hb : a < 1) (hL : ConvexLoss L)
    (h : Observation.identified Observation.allLaws (Shortfall.cvar a)
      (fun μ z => ∫ y, L y z ∂μ) ψ ∨ Observation.calibrated Observation.allLaws
        (Shortfall.cvar a) (fun μ z => ∫ y, L y z ∂μ) ψ) : Test a L ψ := by
  refine ⟨ha,hb,hL,?_⟩
  intro Y _ y
  let M := Experiment.atoms y
  have hm (p : Law Y) : M.mix p ∈ Observation.allLaws := ⟨inferInstance,M.finite p⟩
  have he (p : Law Y) : risk (L ∘ y) p.val = fun z => ∫ u, L u z ∂M.mix p := by
    funext z
    rw [M.integral (fun i => integrable_dirac enorm_lt_top)]
    simp [M,Experiment.atoms,risk]
  rcases h with hi|hc
  · left; intro p; unfold Best obs; rw [he]; exact hi _ (hm p)
  right; intro ε hε p; unfold FiniteRisk obs; rw [he]
  exact ⟨(hc _ (hm p)).1,(hc _ (hm p)).2 ε hε⟩

theorem Test.best (h : Test a L ψ) {u : E} (hu : Best (L ∘ y) p.val u) :
    ψ u = tail a y p := by
  rcases h.correct y with hi|hc
  · exact (hi p).2 _ hu
  by_contra hn
  obtain ⟨v,δ,hd,hv⟩ := (hc _ (dist_pos.mpr hn) p).2
  have hx := hv u (by rw [Metric.mem_ball]; exact lt_irrefl _)
  linarith [hu v]

theorem Test.floor (h : Test a L ψ) (x : ℝ) : ∃ b, ∀ u, b ≤ L x u := by
  let w : Law Unit := ⟨fun _ => 1,fun _ => one_pos.le,by simp⟩
  obtain ⟨b,hb⟩ := (h.correct (fun _ : Unit => x)).finite w
  exact ⟨b,fun u => by simpa [risk,obs,w] using hb (mem_range_self u)⟩

theorem fst_stat (a m q : ℝ) (y : Vector Y) (p : Law Y) :
    (stat a m q y p.val).1 = Knot.mass ((Experiment.atoms y).mix p) q - a := by
  rw [stat_apply,Prod.fst_sum,Experiment.mass]
  conv_rhs => rhs; rw [← one_mul a,← p.property.2,Finset.sum_mul]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hy : y i < q <;>
    simp [col,hy,Experiment.atoms,Knot.mass,measureReal_def,indicator,
      mul_sub,mul_neg]

theorem pin_stat (ha : 0 < a) (m q : ℝ) (y : Vector Y) (p : Law Y) :
    a * (Shortfall.pin a ((Experiment.atoms y).mix p) q + m) =
    (q-m) * (stat a m q y p.val).1 - (stat a m q y p.val).2 := by
  rw [Experiment.pin,stat_apply,Prod.fst_sum,Prod.snd_sum]
  have he : ∑ i, p.val i * m = m := by rw [← Finset.sum_mul,p.property.2,one_mul]
  conv_lhs => rhs; rhs; rw [← he]
  rw [← Finset.sum_add_distrib,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Experiment.atoms,Shortfall.pin,Shortfall.base,integral_dirac,Shortfall.hinge,one_mul]
  rcases lt_or_ge (y i) q with hi|hi
  · simp only [max_eq_left (sub_nonneg.mpr hi.le),col,if_pos hi,Prod.smul_mk,smul_eq_mul]
    field_simp; ring
  simp only [max_eq_right (sub_nonpos.mpr hi),col,if_neg (not_lt.mpr hi),Prod.smul_mk,smul_eq_mul]
  ring

theorem spec (ha : 0 < a) (hb : a < 1) (hy : ∀ i, y i ≠ q) :
    stat a m q y p.val = 0 ↔ tail a y p = -m ∧
      ∀ x, Shortfall.pin a ((Experiment.atoms y).mix p) q ≤ Shortfall.pin a ((Experiment.atoms y).mix p) x := by
  let M := Experiment.atoms y
  have hi := M.finite p
  have hn : ∀ᵐ z ∂M.mix p, z ≠ q := M.ae (fun i => by simpa [M,Experiment.atoms] using hy i) p
  have hc := Knot.optimal hi hn ha
  obtain ⟨z,hz,hz'⟩ := Shortfall.attainment ha hb hi
  have hs := pin_stat ha m q y p
  have hf := fst_stat a m q y p
  change (stat a m q y p.val).1 = Knot.mass (M.mix p) q - a at hf
  change a * (Shortfall.pin a (M.mix p) q + m) = _ at hs
  constructor
  · intro he
    rw [he] at hf hs
    have hu := hc.mpr (sub_eq_zero.mp hf.symm)
    refine ⟨?_,hu⟩
    change Shortfall.cvar a (M.mix p) = -m
    rw [← hz,le_antisymm (hz' q) (hu z)]
    apply eq_neg_of_add_eq_zero_left
    apply (mul_eq_zero.mp ?_).resolve_left ha.ne'
    simpa using hs
  rintro ⟨hv,hu⟩
  have hh : (stat a m q y p.val).1 = 0 := hf.trans (sub_eq_zero.mpr (hc.mp hu))
  have ht : Shortfall.pin a (M.mix p) q = -m := (le_antisymm (hu z) (hz' q)).trans (hz.trans hv)
  exact Prod.ext hh (by rw [ht,hh] at hs; change _ = (0 : ℝ); linarith)

end ConvexReports.Targets.Plane
