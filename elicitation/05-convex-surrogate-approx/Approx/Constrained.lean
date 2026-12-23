import Approx.Edge

/-!
# Keep relative heights and dispense with the absolute level

Use the interval probes, coupling their heights by a
single mass constraint. This costs 2m−1 coordinates. A two-site variation
gives both the range of heights and the ordering information we need.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Relative
open Targets Gate

variable {m : ℕ} {Y : Type*} [Fintype Y] {e : Y → ℝ} {p : Law Y}

def total (m : ℕ) : Block m →ₗ[ℝ] ℝ :=
  ∑ j, (LinearMap.snd ℝ ℝ ℝ).comp (LinearMap.proj j)

abbrev Space (m : ℕ) := (total m).ker

theorem total_apply (z : Block m) : total m z = ∑ j, (z j).2 := by
  simp [total,LinearMap.sum_apply]

theorem dim_space [NeZero m] : finrank ℝ (Space m) = 2*m-1 := by
  have hs : Function.Surjective (total m) := by
    intro t
    refine ⟨fun j => (0,if j = 0 then t else 0),?_⟩
    simp [total_apply]
  have h := (total m).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,finrank_self] at h
  have he : finrank ℝ (Block m) = 2*m := by
    simp [Block,Pair,J,finrank_pi_fintype,finrank_prod,mul_comm]
  change finrank ℝ (total m).ker = _
  omega

def bias (m : ℕ) : Block m := fun _ => (0,2)

def read (u : Space m) : Block m := u.val + bias m

theorem feasible {z : Block m} (h : ∑ j, (z j).2 = (m:ℝ)*2) : ∃ u : Space m, read u = z := by
  have hh : z - bias m ∈ Space m := by
    rw [LinearMap.mem_ker,map_sub,total_apply,total_apply,h]
    simp [bias,J]
  exact ⟨⟨_,hh⟩,sub_add_cancel _ _⟩

theorem level (u : Space m) : ∑ j, (read u j).2 = (m:ℝ)*2 := by
  rw [← total_apply,read,map_add,LinearMap.mem_ker.mp u.property,total_apply]
  simp [bias,J]

def loss (e : Y → ℝ) (m : ℕ) (i : Y) (u : Space m) :=
  bundle (probes (m := m) e) i (read u)

omit [Fintype Y] in
theorem convexity : ConvexLoss (loss e m) := by
  let A := (Space m).subtype.toAffineMap + AffineMap.const ℝ (Space m) (bias m)
  intro y
  have h := bundle_convex (L := probes (m := m) e) (fun j i => convex_cell _ _) y
  exact h.comp_affineMap A

theorem coercive (p : Law Y) : ∃ r : ℝ, ∀ u : Space m,
    risk (loss e m) p.val u ≤ risk (loss e m) p.val 0 + 1 → ‖u‖ ≤ r := by
  have hb : 0 ≤ bound p e := sum_nonneg fun i _ => mul_nonneg (p.property.1 _) (by positivity)
  let r := risk (loss e m) p.val 0 + 1
  refine ⟨(m+1:ℝ)*r + bound p e + ‖bias m‖,fun u hu => ?_⟩
  rw [← Submodule.norm_coe,show u.val = read u - bias m by simp [read]]
  apply (norm_sub_le _ _).trans
  apply add_le_add_left
  have hh : ∑ j, risk (probes e j) p.val (read u j) ≤ r := by rw [← bundle_risk]; exact hu
  have ht (j : J m) (_ : j ∈ univ) := (radial e j p (read u j)).1
  have hr := (sum_nonneg ht).trans hh
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i => (radial e i p _).2.trans ?_
  exact add_le_add_left (mul_le_mul_of_nonneg_left
    ((single_le_sum ht (mem_univ i)).trans hh) (by positivity)) _

variable {u : Space m}

theorem competitive (hb : Best (loss e m) p.val u) (z : Block m)
    (hz : ∑ j, (z j).2 = (m:ℝ)*2) :
    (∑ j, risk (probes e j) p.val (read u j)) ≤ ∑ j, risk (probes e j) p.val (z j) := by
  obtain ⟨v,rfl⟩ := feasible hz
  rw [← bundle_risk,← bundle_risk]; exact hb v

theorem replace (hb : Best (loss e m) p.val u) (j : J m) (x : ℝ) :
    risk (probes e j) p.val (read u j) ≤
    risk (probes e j) p.val (x,(read u j).2) := by
  let z := Function.update (read u) j (x,(read u j).2)
  have he (i) (hi : i ≠ j) : z i = read u i := Function.update_of_ne hi _ _
  have hh := competitive hb z ((sum_congr rfl fun i _ => show (z i).2 = (read u i).2 by
    rcases eq_or_ne i j with rfl|h
    · simp [z]
    rw [he _ h]).trans (level u))
  rw [← sum_erase_add _ _ (mem_univ j),← sum_erase_add univ (fun i => risk (probes e i) p.val (z i))
    (mem_univ j)] at hh
  have h₁ : (∑ i ∈ univ.erase j, risk (probes e i) p.val (z i)) =
      ∑ i ∈ univ.erase j, risk (probes e i) p.val (read u i) :=
    sum_congr rfl fun i hi => by rw [he i (mem_erase.mp hi).1]
  rw [h₁,show z j = _ from Function.update_self ..] at hh
  exact le_of_add_le_add_left hh

def delta (e : Y → ℝ) (m : ℕ) (p : Law Y) (u : Space m) (j : J m) (t x : ℝ) :=
  let z := read u j
  risk (probes e j) p.val (x,z.2+t) - risk (probes e j) p.val z

/-- Increase one height and decrease another by the same amount. -/
theorem shift (hb : Best (loss e m) p.val u) {j k : J m} (hj : j ≠ k) (t x : ℝ) :
    0 ≤ delta e m p u j t (read u j).1 + delta e m p u k (-t) x := by
  let z (i : J m) : Pair := (if i = k then x else (read u i).1,
    (read u i).2 + (if i = j then t else 0) + (if i = k then -t else 0))
  have hz := competitive hb z (by simp [z,sum_add_distrib,level])
  rw [← sub_nonneg,← sum_sub_distrib] at hz
  have he (i : J m) : risk (probes e i) p.val (z i) - risk (probes e i) p.val (read u i) =
      (if i = j then delta e m p u j t (read u j).1 else 0) + (if i = k then delta e m p u k (-t) x else 0) := by
    by_cases h : i = j
    · subst i; simp [z,hj,delta]
    by_cases h' : i = k
    · subst i; simp [z,h,delta]
    simp [z,h,h']
  simpa only [he,sum_add_distrib,Fintype.sum_ite_eq'] using hz

theorem delta_bound (j : J m) (t : ℝ) (f : Y → ℝ) (hf : ∀ i,
    max |(read u j).1-e i| ((read u j).2+t) - max |(read u j).1-e i| (read u j).2 ≤ f i) :
    delta e m p u j t (read u j).1 ≤ (∑ i, p.val i * f i) + ((read u j).2-1)*t + t^2/2 := by
  let z := read u j
  let g (i) := p.val i * f i + p.val i*((z.2-1)*t) + p.val i*(t^2/2)
  have hl (i) : p.val i * probes e j i (z.1,z.2+t) - p.val i * probes e j i z ≤ g i := by
    have he := mul_le_mul_of_nonneg_left (hf i) (p.property.1 i)
    change p.val i * (max |z.1-e i| (z.2+t) - max |z.1-e i| z.2) ≤ _ at he
    simp only [g,probes,cell]
    linarith
  have hh := sum_le_sum (s := univ) (fun i _ => hl i)
  simp only [g,sum_sub_distrib,sum_add_distrib,← sum_mul,p.property.2,one_mul] at hh
  exact hh

end ConvexReports.Approx.Relative
