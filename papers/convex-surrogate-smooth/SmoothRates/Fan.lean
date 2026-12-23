import SmoothRates.Round

/-!
# Finite optimal-report sets for polyhedral losses

Bounded risks at strictly positive laws attain. A common active set passes
optimality between reports, so a finite list suffices for every such law.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates.Polyhedral
variable {E Y J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype Y] [Finite J] [Nonempty J]
  (D : J → Panel Y E) {p : Vector Y}

/-- Zero slack is obtained by rounding an approximate contact against the
supporting panel. No vertex enumeration is needed. -/
theorem attained (hp : ∀ y, 0 < p y) (hf : FiniteRisk (Panel.roof D) p) :
    ∃ u, Best (Panel.roof D) p u := by
  obtain ⟨F⟩ := flat_exists (Panel.roof_convex (Panel.bounded_finite D)) (fun y => (hp y).le) hf
  let A : E →ₗ[ℝ] Vector (Y × J) := LinearMap.pi fun i => (D i.2).slope i.1 - F.plane.slope i.1
  let b (i : Y × J) := (D i.2).offset i.1 - F.plane.offset i.1
  obtain ⟨δ,hδ,h⟩ := Projection.round A b (α := 1/2) (by norm_num) (by norm_num)
  obtain ⟨ε,hε,he⟩ := (finite_range (fun y => p y * δ)).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := (0:ℝ)) (by rintro _ ⟨y,rfl⟩; exact mul_pos (hp y) hδ)
  obtain ⟨v,hv⟩ := F.contact ε hε
  have hm (y : Y) : Panel.roof D y v - F.plane.eval y v ≤ δ := by
    apply le_of_mul_le_mul_left _ (hp y)
    have hh : p y * (Panel.roof D y v - F.plane.eval y v) ≤
        ∑ z, p z * (Panel.roof D z v - F.plane.eval z v) := Finset.single_le_sum
      (fun z _ => mul_nonneg (hp z).le (sub_nonneg.mpr (F.below z v))) (Finset.mem_univ y)
    simp_rw [mul_sub,Finset.sum_sub_distrib] at hh
    change _ ≤ risk (Panel.roof D) p v - risk F.plane.eval p v at hh
    rw [Panel.risk_eval,F.balance,LinearMap.zero_apply,add_zero] at hh
    linarith [show ε ≤ p y * δ from he _ (mem_range_self y)]
  have eq (x : E) (y : Y) (j : J) : A x (y,j) + b (y,j) = (D j).eval y x - F.plane.eval y x := by
    change (D j).slope y x - F.plane.slope y x + ((D j).offset y - F.plane.offset y) = _
    unfold Panel.eval; ring
  have ha (i : Y × J) : A v i + b i ≤ δ := by
    obtain ⟨y,j⟩ := i
    rw [eq]; exact (sub_le_sub_right (under D j y v) _).trans (hm y)
  obtain ⟨r,hr⟩ := h (fun _ => δ) ⟨v,ha⟩
  have hl (y : Y) : Panel.roof D y r ≤ F.plane.eval y r := by
    apply Panel.roof_le
    intro j
    have h' := hr (y,j)
    rw [eq,sub_self,max_self] at h'; linarith
  refine ⟨r,fun w => le_trans (b := risk F.plane.eval p r) ?_ ?_⟩
  · exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hl y) (hp y).le
  rw [Panel.risk_eval,F.balance,LinearMap.zero_apply,add_zero]
  exact F.lower (fun y => (hp y).le) F.balance w

/-- The common refinement of the outcome-wise face partitions. -/
def face (u : E) : Set (Y × J) := {i | slack D i.1 i.2 u = 0}

omit [FiniteDimensional ℝ E] in
theorem propagate {u v : E} (hp : ∀ y, 0 ≤ p y) (hu : Best (Panel.roof D) p u)
    (hs : face D u ⊆ face D v) : Best (Panel.roof D) p v := by
  let s (i : Y × J) := slack D i.1 i.2 u
  let t (i : Y × J) := slack D i.1 i.2 v
  have hn (i : Y × J) : 0 ≤ s i := sub_nonneg.mpr (under D i.2 i.1 u)
  have ht (i : Y × J) : 0 ≤ t i := sub_nonneg.mpr (under D i.2 i.1 v)
  let I := {i : Y × J // 0 < s i}
  obtain ⟨ε,hε,h⟩ := (finite_range (fun i : I => s i / (t i + 1))).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := (0:ℝ)) (by rintro _ ⟨i,rfl⟩; exact div_pos i.property (by linarith [ht i]))
  have he (i : Y × J) : ε * t i ≤ (1+ε)*s i := by
    rcases (hn i).eq_or_lt with h0|h0
    · rw [show t i = 0 from hs h0.symm,← h0]; simp
    have hh : ε ≤ s i / (t i + 1) := h _ (mem_range_self (⟨i,h0⟩ : I))
    rw [le_div_iff₀ (by linarith [ht i])] at hh
    linarith [mul_pos hε h0]
  let w := (1+ε) • u - ε • v
  have hb (y : Y) : Panel.roof D y w ≤ (1+ε)*Panel.roof D y u - ε*Panel.roof D y v := by
    apply Panel.roof_le
    intro j
    have hh := he (y,j)
    simp only [s,t,slack,Panel.eval,w,map_sub,map_smul,smul_eq_mul] at hh ⊢
    linarith
  have hh := Finset.sum_le_sum (s := Finset.univ) fun y _ => mul_le_mul_of_nonneg_left (hb y) (hp y)
  simp only [mul_sub,mul_left_comm (p _) (1+ε),mul_left_comm (p _) ε,Finset.sum_sub_distrib,← Finset.mul_sum] at hh
  have hr := (hu w).trans hh
  change _ ≤ (1+ε)*risk (Panel.roof D) p u - ε*risk (Panel.roof D) p v at hr
  exact fun z => le_trans (le_of_mul_le_mul_left (by linarith) hε) (hu z)

/-- One report per realizable face suffices on the entire open simplex. -/
theorem list : ∃ S : Set E, S.Finite ∧ ∀ p, (∀ y, 0 < p y) → FiniteRisk (Panel.roof D) p →
    ∃ u ∈ S, Best (Panel.roof D) p u := by
  choose r hr using fun i : range (face D) => i.property
  refine ⟨range r,finite_range _,fun p hp hf => ?_⟩
  obtain ⟨v,hv⟩ := attained D hp hf
  let i : range (face D) := ⟨_,mem_range_self v⟩
  exact ⟨r i,mem_range_self _,propagate D (fun y => (hp y).le) hv (hr i).ge⟩

end SmoothRates.Polyhedral
