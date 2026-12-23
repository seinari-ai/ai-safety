import SmoothRates.Escape

/-! One exact drop in dimension, retaining the conditional transfer constant. -/
noncomputable section
open Set Filter Topology Module ConvexReports
namespace SmoothRates
variable {E Y A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : Loss Y E} {d : E}

namespace Recedes

/-- Take each limit on a parallel line in the original report space. -/
def atEnd (L : Loss Y E) (d : E) (V : Submodule ℝ E) : Loss Y V :=
  fun y u => ⨅ t : ℝ, L y (u.val + t • d)

variable (h : Recedes L d) (H : ∀ y, ∃ a, ∀ x, a ≤ L y x) (V : Submodule ℝ E)
include H in
theorem bounded (y : Y) (x : E) : BddBelow (range (fun t : ℝ => L y (x + t • d))) := by
  obtain ⟨a,ha⟩ := H y
  exact ⟨a,forall_mem_range.mpr (fun _ => ha _)⟩

include h H
theorem limit (y : Y) (u : V) : Tendsto (fun t : ℝ => L y (u.val + t • d)) atTop
    (𝓝 (atEnd L d V y u)) := by
  apply tendsto_atTop_ciInf _ (bounded H _ _)
  intro a b hab
  have he := h y (u.val + a • d) (b-a) (sub_nonneg.mpr hab)
  rwa [add_assoc,← add_smul,add_sub_cancel] at he

/-- Linear and quadratic upper curvature inequalities pass to the limit. -/
theorem convex (hc : ConvexLoss L) : ConvexLoss (atEnd L d V) := by
  refine fun y => ⟨convex_univ,fun u _ v _ a b ha hb hab => ?_⟩
  apply le_of_tendsto_of_tendsto (h.limit H V y _) (((h.limit H V y u).const_mul a).add
    ((h.limit H V y v).const_mul b))
  filter_upwards with t
  have hh := (hc y).2 (mem_univ (u.val+t • d)) (mem_univ (v.val+t • d)) ha hb hab
  rwa [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul] at hh

variable [Fintype Y]
theorem risk_limit (p : Vector Y) (u : V) : Tendsto (fun t : ℝ => risk L p (u.val+t • d))
    atTop (𝓝 (risk (atEnd L d V) p u)) := by
  exact tendsto_finsetSum _ (fun y _ => (h.limit H V y u).const_mul (p y))

/-- A single frequently decoded decision works at every law. -/
theorem transfer [Finite A] {Δ : Law Y → A → ℝ} {ψ : E → A} {c : ℝ}
    (hv : ∀ x, ∃ u : V, ∃ t : ℝ, u.val + t • d = x) (ht : Transfer mass Δ L ψ c) :
    ∃ φ, Transfer mass Δ (atEnd L d V) φ c := by
  have hh (u : V) : ∃ a, ∃ᶠ t : ℝ in atTop, ψ (u.val+t • d) = a :=
    frequently_exists.mp (Eventually.frequently (Eventually.of_forall (fun t => ⟨_,rfl⟩)))
  choose φ hφ using hh
  refine ⟨φ,ht.pos,fun p => ?_,fun p b hb u => ?_⟩
  · obtain ⟨a,ha⟩ := ht.finite p
    exact ⟨a,forall_mem_range.mpr (fun u => ge_of_tendsto (h.risk_limit H V (mass p) u)
      (Eventually.of_forall (fun _ => ha (mem_range_self _))))⟩
  have hl (x : E) : b ≤ risk L (mass p) x := by
    obtain ⟨v,t,rfl⟩ := hv x
    exact (hb v).trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
      (ciInf_le (bounded H y v.val) t) (p.property.1 y))
  by_contra! hn
  obtain ⟨t,he,ht'⟩ := ((hφ u).and_eventually
    ((h.risk_limit H V (mass p) u).eventually_lt tendsto_const_nhds hn)).exists
  rw [← he] at ht'
  exact ht'.not_ge (ht.gap p b hl _)

end Recedes

variable [FiniteDimensional ℝ E]

theorem transversal {d : E} (hd : d ≠ 0) : ∃ V : Submodule ℝ E,
    finrank ℝ V + 1 = finrank ℝ E ∧ ∀ x, ∃ u : V, ∃ t : ℝ, u.val + t • d = x := by
  obtain ⟨g,hg⟩ := Projective.exists_dual_ne_zero ℝ hd
  have he : LinearMap.range g = ⊤ := by
    apply top_unique
    intro a _
    exact ⟨(a/g d) • d,by rw [map_smul,smul_eq_mul,div_mul_cancel₀ _ hg]⟩
  have hl := g.finrank_range_add_finrank_ker
  rw [he,finrank_top,finrank_self,add_comm] at hl
  refine ⟨g.ker,hl,fun x => ?_⟩
  let t := g x / g d
  have hm : x - t • d ∈ g.ker := by
    rw [LinearMap.mem_ker,map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hg,sub_self]
  exact ⟨⟨_,hm⟩,t,sub_add_cancel _ _⟩

end SmoothRates
