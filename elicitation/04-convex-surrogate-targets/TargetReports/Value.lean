import TargetReports.Geometry
import ConvexReports.Shortfall

/-! # Real-valued targets

For a real value we require a positive gap at every fixed error tolerance,
rather than forcing a positive gap between distinct real numbers. A flat
at an interior law forces exact equality of all values on it, even if the
infimum is approached at infinity. -/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Value

variable {I U E Y : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P : I → Vector Y} {v : I → ℝ} {L : Loss Y U} {ψ : U → ℝ}

/-- Correct at all minimizers with attainment, or value calibration. -/
def Correct (P : I → Vector Y) (v : I → ℝ) (L : Loss Y U) (ψ : U → ℝ) :=
  Indirect P (fun i => {v i}) L ψ ∨
    ∀ ε : ℝ, 0 < ε → Calibrated P (fun i => Metric.ball (v i) ε) L ψ

/-- Upper results will give a single link and loss satisfying both criteria. -/
def Fits (P : I → Vector Y) (v : I → ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∃ (L : Loss Y E) (ψ : E → ℝ), ConvexLoss L ∧ Indirect P (fun i => {v i}) L ψ ∧
    ∀ ε : ℝ, 0 < ε → Calibrated P (fun i => Metric.ball (v i) ε) L ψ

def Via (P : I → Vector Y) (v : I → ℝ) (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  ∃ (S : Set E) (L : Loss Y E) (ψ : S → ℝ), Domain.Sections S L ∧ Correct P v (Domain.within S L) ψ

structure Exact (P : I → Vector Y) (v : I → ℝ) (d : ℕ) : Prop where
  upper : Fits P v (Coord d)
  lower : ∀ k, Via P v (Coord k) → d ≤ k

theorem Correct.finite (h : Correct P v L ψ) (i : I) : FiniteRisk L (P i) :=
  h.elim (fun he => (he i).1.choose_spec.finiteRisk) (fun hc => (hc 1 one_pos i).1)

theorem Via.restrict {J : Type*} (h : Via P v E) (f : J → I) :
    Via (P ∘ f) (v ∘ f) E := by
  obtain ⟨S,L,ψ,hL,hh⟩ := h
  exact ⟨S,L,ψ,hL,Or.imp (fun he j => he (f j)) (fun hc ε hε j => hc ε hε (f j)) hh⟩

theorem Correct.constant {σ : U → E} (h : Correct P v L ψ) (i j : I)
    (F : Flat σ L (P i)) (hp : ∀ a y, 0 ≤ P a y) (hs : Supported (P j) (P i))
    (hz : F.plane.price (P j) = 0) : v i = v j := by
  rcases h with he|hc
  · obtain ⟨u,hu⟩ := (he i).1
    have hj := F.transfer (hp i) (hp i) (hp j) (fun _ => id) hs F.balance hz hu
    exact (show ψ u = v i from (he i).2 _ hu).symm.trans ((he j).2 _ hj)
  by_contra hn
  let ε := dist (v i) (v j)/2
  have hε : 0 < ε := half_pos (dist_pos.mpr hn)
  obtain ⟨a,ha⟩ := F.compatible (hp i) hp (hc ε hε) {i,j} (fun k hk => by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact fun _ => id
    exact hs) (by simp [F.balance,hz])
  have hl : dist a (v i) < ε := ha i (by simp)
  have hr : dist a (v j) < ε := ha j (by simp)
  unfold ε at hl hr
  linarith [dist_triangle (v i) a (v j),dist_comm a (v i)]

/-- A two-sided flat must preserve the value. For a concave Bayes value,
equality forces every active affine upper bound to be stationary along it. -/
theorem rank [FiniteDimensional ℝ E] [Nonempty Y] {p : Law Y} {g : Law Y → ℝ}
    (hp : ∀ i, 0 < p.val i)
    (hflat : ∀ x : Vector Y, ∑ i, x i = 0 → ∀ t : ℝ, 0 < t → ∀ q r : Law Y,
      q.val = p.val + t • x → r.val = p.val - t • x → g p = g q → g p = g r → x = 0)
    (h : Via obs g E) : Fintype.card Y - 1 ≤ finrank ℝ E := by
  obtain ⟨S,L,ψ,hL,he⟩ := h
  obtain ⟨D,hD,hz,hc⟩ := Domain.support hL hp (he.finite p)
  let F : Flat (Subtype.val : S → E) (Domain.within S L) p.val := ⟨D,hD,hz,hc⟩
  let T := (Bands.total Y).ker.subtype
  have hi : Function.Injective (F.plane.price.comp T) := by
    rw [injective_iff_map_eq_zero]
    intro d hd
    let x := d.val
    have hs : ∑ i, x i = 0 := (Bands.total_apply _).symm.trans d.property
    have hx : F.plane.price x = 0 := hd
    have hn : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < p.val i + t*x i ∧ 0 < p.val i - t*x i := by
      refine eventually_all.mpr fun i => ?_
      have ha : Continuous (fun t : ℝ => p.val i + t*x i) := by fun_prop
      have hb : Continuous (fun t : ℝ => p.val i - t*x i) := by fun_prop
      exact Eventually.and ((isOpen_lt continuous_const ha).mem_nhds (by simpa using hp i))
        ((isOpen_lt continuous_const hb).mem_nhds (by simpa using hp i))
    have ht : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
    obtain ⟨t,ht',hu⟩ := (ht.and (hn.filter_mono nhdsWithin_le_nhds)).exists
    let q : Law Y := ⟨p.val+t • x,fun i => (hu i).1.le,by
      simp [Finset.sum_add_distrib,← Finset.mul_sum,hs,p.property.2]⟩
    let r : Law Y := ⟨p.val-t • x,fun i => (hu i).2.le,by
      simp [Finset.sum_sub_distrib,← Finset.mul_sum,hs,p.property.2]⟩
    have hq (z : Law Y) (hb : F.plane.price z.val = 0) := he.constant p z F
      (fun a => a.property.1) (fun i hi => ((hp i).ne' hi).elim) hb
    exact Subtype.ext (hflat x hs t ht' q r rfl rfl (hq q (by simp [q,F.balance,hx]))
      (hq r (by simp [r,F.balance,hx])))
  simpa only [Bands.dim, Subspace.dual_finrank_eq] using LinearMap.finrank_le_finrank_of_injective hi

/-- An optimizer and a squared conditional transfer suffice. -/
theorem squared {L : Loss Y E} {ψ : E → ℝ} (hL : ConvexLoss L)
    (h : ∀ i, ∃ u, ∀ z, (ψ z - v i)^2/2 ≤ risk L (P i) z - risk L (P i) u) : Fits P v E := by
  choose u hu using h
  have hb (i) : Best L (P i) (u i) := fun z => sub_nonneg.mp
    ((by positivity : 0 ≤ (ψ z - v i)^2/2).trans (hu i z))
  refine ⟨L,ψ,hL,fun i => ⟨⟨_,hb i⟩,fun z hz => ?_⟩,fun ε hε i =>
    ⟨(hb i).finiteRisk,u i,ε^2/2,by positivity,fun z hn => ?_⟩⟩
  · change ψ z = v i
    by_contra hn
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hn),hu i z,hz (u i)]
  rw [Metric.mem_ball,Real.dist_eq,not_lt] at hn
  nlinarith [hu i z,sq_abs (ψ z-v i)]

end ConvexReports.Targets.Value
