import SmoothRates.Unique

/-!
# A support flag forces full report dimension

The argument uses the topology of inverse fibers to build a single fiber
contained in the interior. The final price map is ordinary affine duality.
-/
noncomputable section
open Set Filter Topology Module ConvexReports
namespace SmoothRates
variable {Y A E : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Loss Y E}

/-- Mix into a law in any prescribed neighborhood. -/
theorem mix_near (p q : Law Y) {P : Law Y → Prop} (hp : ∀ᶠ r in 𝓝 p, P r) :
    ∃ r, P r ∧ ∃ t : ℝ, 0 < t ∧ t < 1 ∧ mass r = (1-t) • mass p + t • mass q := by
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hp
  have hc : Continuous (fun t : ℝ => (1-t) • mass p + t • mass q) := by fun_prop
  have hb := (Metric.continuous_iff.mp hc 0 ε hε)
  obtain ⟨δ,hδ,hd⟩ := hb
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hδ zero_lt_one)
  obtain ⟨htd,ht1⟩ := lt_min_iff.mp ht'
  let r : Law Y := ⟨_,(convex_stdSimplex ℝ Y) p.property q.property
    (sub_nonneg.mpr ht1.le) ht.le (sub_add_cancel 1 t)⟩
  refine ⟨r,h ?_,t,ht,ht1,rfl⟩
  have he := hd t (by simpa [Real.dist_eq,abs_of_pos ht] using htd)
  change dist ((1-t) • mass p + t • mass q) (mass p) < ε
  simpa only [sub_zero,one_smul,zero_smul,add_zero] using he

namespace Single
variable (S : Single L)

include S

/-- If one fiber hits no proper face then the price augmented by total mass
is injective. This argument also works for nonsmooth sections. -/
theorem interior {p : Law Y} {u : E} (hb : Best L (mass p) u)
    (h : ∀ q : Law Y, Best L (mass q) u → ∀ y, 0 < mass q y) :
    Fintype.card Y ≤ finrank ℝ E + 1 := by
  have hp := h p hb
  obtain ⟨F⟩ := flat_exists S.convex p.property.1 hb.finiteRisk
  let total : Vector Y →ₗ[ℝ] ℝ := ∑ y, LinearMap.proj y
  have he (x : Vector Y) : total x = ∑ y, x y := by simp [total,LinearMap.sum_apply]
  have hinj : Function.Injective (F.plane.price.prod total) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hbv : F.plane.price v = 0 := congrArg Prod.fst hv
    have hz : total v = 0 := congrArg Prod.snd hv
    by_contra hn
    obtain ⟨a,ha⟩ : ∃ y, 0 < v y := by
      by_contra! hh
      obtain ⟨y,hy⟩ := Function.ne_iff.mp hn
      have hh' := Finset.sum_neg' (s := Finset.univ) (fun i _ => hh i)
        ⟨y,Finset.mem_univ _,lt_of_le_of_ne (hh y) hy⟩
      rw [← he,hz] at hh'; linarith
    obtain ⟨j,_,hj⟩ := Finset.exists_max_image Finset.univ (fun y => v y / mass p y)
      ⟨a,Finset.mem_univ _⟩
    have hpos := (div_pos ha (hp a)).trans_le (hj a (Finset.mem_univ _))
    let c := v j / mass p j
    let q : Vector Y := mass p - c⁻¹ • v
    have hq (y : Y) : 0 ≤ q y := by
      change 0 ≤ mass p y - c⁻¹ * v y
      rw [sub_nonneg,inv_mul_le_iff₀ hpos]
      exact (div_le_iff₀ (hp y)).mp (hj y (Finset.mem_univ y))
    have hqt : q ∈ stdSimplex ℝ Y := by
      refine ⟨hq,?_⟩
      rw [← he,show q = _ from rfl,map_sub,map_smul,hz,smul_zero,sub_zero,he]
      exact p.property.2
    have hbal : F.plane.price q = 0 := by simp [q,hbv,F.balance,mass]
    have hh := F.transfer p.property.1 p.property.1 hq (fun _ hi => hi)
      (fun i hi => ((hp i).ne' hi).elim) F.balance hbal hb
    have hj' : 0 < q j := h ⟨q,hqt⟩ hh j
    change 0 < mass p j - c⁻¹ * v j at hj'
    rw [sub_pos,inv_mul_lt_iff₀ hpos] at hj'
    exact hj'.ne (div_mul_cancel₀ _ (hp j).ne').symm
  simpa only [finrank_pi,finrank_prod,finrank_self,Subspace.dual_finrank_eq] using
    LinearMap.finrank_le_finrank_of_injective hinj

/-- Any family of report-independent strata with these three properties
certifies full dimension. Each step forces one more outcome into the fiber. -/
theorem flag {n : ℕ} (T : ℕ → Set (Law Y)) (Y₀ : ℕ → Set Y)
    (start : ∃ p ∈ T 0, ∃ u, Best L (mass p) u) (step : ∀ k < n, T k ⊆ closure (T (k+1)))
    (forces : ∀ k ≤ n, ∀ p ∈ T k, ∀ u, Best L (mass p) u → ∀ q : Law Y, Best L (mass q) u → ∀ y ∈ Y₀ k, 0 < mass q y)
    (cover : ∀ y, ∃ k ≤ n, y ∈ Y₀ k) : Fintype.card Y ≤ finrank ℝ E + 1 := by
  have aux (k : ℕ) (hk : k ≤ n) : ∃ p ∈ T k, ∃ u, Best L (mass p) u ∧ ∀ i ≤ k,
      ∀ y ∈ Y₀ i, ∀ q : Law Y, Best L (mass q) u → 0 < mass q y := by
    induction k with
    | zero =>
      obtain ⟨p,hp,u,hu⟩ := start
      refine ⟨p,hp,u,hu,fun i hi y hy q he => ?_⟩
      exact forces 0 hk p hp u hu q he y (by simpa [Nat.eq_zero_of_le_zero hi] using hy)
    | succ k ih =>
      obtain ⟨p,hp,u,hu,h⟩ := ih (by omega)
      have ha : ∀ᶠ v in 𝓝 u, ∀ i ∈ Iic k, ∀ y ∈ Y₀ i, ∀ q : Law Y, Best L (mass q) v → 0 < mass q y := by
        refine (eventually_all_finite (finite_Iic k)).mpr fun i hi => ?_
        exact (eventually_all_finite (Y₀ i).toFinite).mpr fun y hy => S.persistent (h i hi y hy)
      obtain ⟨r,⟨v,hv,hr⟩,ht⟩ := mem_closure_iff_nhds.mp (step k hk hp) _ (S.near hu ha)
      refine ⟨r,ht,v,hv,fun i hi y hy q he => ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl|hl
      · exact forces _ hk r ht v hv q he y hy
      · exact hr i (Nat.le_of_lt_succ hl) y hy q he
  obtain ⟨p,_,u,hu,h⟩ := aux n le_rfl
  refine S.interior hu fun q he y => ?_
  obtain ⟨k,hk,hy⟩ := cover y
  exact h k hk y hy q he

end Single
end SmoothRates
