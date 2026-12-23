import SmoothRates.Tangent

/-!
# Rounding simultaneous slacks

A projected polyhedron of upper bounds is upward closed. Shrinking all its
coordinates toward zero by the same small amount, clipping at zero, and
expanding by any preassigned factor greater than one stays feasible. We derive
the finite description of the projection by eliminating one line at a time.
-/

noncomputable section
open Set Module ConvexReports
open scoped Classical
namespace SmoothRates.Projection

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

def Poly (S : Set V) := ∃ C : Set (Dual ℝ V), C.Finite ∧ ∀ x, x ∈ S ↔ ∀ g ∈ C, 0 ≤ g x

private theorem bounds {A B : Set ℝ} (ha : A.Finite) (hb : B.Finite)
    (h : ∀ a ∈ A, ∀ b ∈ B, a ≤ b) : ∃ t, (∀ a ∈ A, a ≤ t) ∧ ∀ b ∈ B, t ≤ b := by
  rcases A.eq_empty_or_nonempty with hA|hA
  · obtain ⟨t,ht⟩ := hb.bddBelow
    exact ⟨t,by simp [hA],fun b h => ht h⟩
  obtain ⟨a,ha',he⟩ := ha.isCompact.exists_isMaxOn hA continuous_id.continuousOn
  exact ⟨a,fun b hb => he hb,h a ha'⟩

/-- Eliminate a scalar by crossing every lower bound with every upper bound. -/
theorem line {S : Set V} (h : Poly S) (v : V) : Poly {x | ∃ t : ℝ, x + t • v ∈ S} := by
  obtain ⟨C,hC,he⟩ := h
  let Z := {g ∈ C | g v = 0}
  let A := {g ∈ C | 0 < g v}
  let B := {g ∈ C | g v < 0}
  let e (g : Dual ℝ V) := -(g v)⁻¹ • g
  have ev (g : Dual ℝ V) (x : V) : e g x = -g x / g v := by
    simp [e,div_eq_mul_inv,mul_comm]
  let pair (p : Dual ℝ V × Dual ℝ V) := e p.2 - e p.1
  have hA : A.Finite := hC.subset fun _ h => h.1
  have hB : B.Finite := hC.subset fun _ h => h.1
  have hZ : Z.Finite := hC.subset fun _ h => h.1
  refine ⟨Z ∪ pair '' (A ×ˢ B),hZ.union ((hA.prod hB).image _),fun x => ?_⟩
  constructor
  · rintro ⟨t,ht⟩ g (hg|hg)
    · simpa [map_add,map_smul,hg.2] using (he _).mp ht g hg.1
    obtain ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩ := hg
    have hl := (he _).mp ht a ha.1
    have hu := (he _).mp ht b hb.1
    simp only [map_add,map_smul,smul_eq_mul] at hl hu
    change 0 ≤ e b x - e a x
    rw [ev,ev,sub_nonneg]
    exact ((div_le_iff₀ ha.2).mpr (by linarith : -a x ≤ t * a v)).trans
      ((le_div_iff_of_neg hb.2).mpr (by linarith))
  · intro hh
    have hpair (a : ℝ) (ha : a ∈ (fun g => e g x) '' A) (b : ℝ)
        (hb : b ∈ (fun g => e g x) '' B) : a ≤ b := by
      obtain ⟨g,hg,rfl⟩ := ha
      obtain ⟨k,hk,rfl⟩ := hb
      exact sub_nonneg.mp (hh _ (.inr ⟨(g,k),⟨hg,hk⟩,rfl⟩))
    obtain ⟨t,hl,hu⟩ := bounds (hA.image _) (hB.image _) hpair
    refine ⟨t,(he _).mpr fun g hg => ?_⟩
    rw [map_add,map_smul,smul_eq_mul]
    rcases lt_trichotomy (g v) 0 with hv|hv|hv
    · have hx : t ≤ e g x := hu _ ⟨g,⟨hg,hv⟩,rfl⟩
      rw [ev,le_div_iff_of_neg hv] at hx; linarith
    · simpa [hv] using hh g (.inl ⟨hg,hv⟩)
    · have hx : e g x ≤ t := hl _ ⟨g,⟨hg,hv⟩,rfl⟩
      rw [ev,div_le_iff₀ hv] at hx; linarith

theorem span {S : Set V} (h : Poly S) {T : Set V} (ht : T.Finite) :
    Poly {x | ∃ u ∈ Submodule.span ℝ T, x + u ∈ S} := by
  induction T, ht using Set.Finite.induction_on with
  | empty => simpa using h
  | @insert v T _ _ ih =>
    have he : {x | ∃ u ∈ Submodule.span ℝ (insert v T), x + u ∈ S} =
        {x | ∃ t : ℝ, x + t • v ∈ {z | ∃ u ∈ Submodule.span ℝ T, z + u ∈ S}} := by
      ext x
      constructor
      · rintro ⟨u,hu,hs⟩
        obtain ⟨a,z,hz,rfl⟩ := Submodule.mem_span_insert.mp hu
        exact ⟨a,z,hz,by rwa [add_assoc]⟩
      · rintro ⟨a,z,hz,hs⟩
        exact ⟨_,Submodule.mem_span_insert.mpr ⟨a,z,hz,rfl⟩,by rwa [← add_assoc]⟩
    rw [he]; exact line ih v

variable {T E : Type*} [Finite T] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]

theorem bounds_poly (A : E →ₗ[ℝ] Vector T) : Poly {b : Vector T | ∃ u, ∀ i, A u i ≤ b i} := by
  have ho : Poly {x : Vector T | ∀ i, 0 ≤ x i} := by
    let g := (LinearMap.proj : T → Dual ℝ (Vector T))
    refine ⟨range g, finite_range _,fun x => ⟨fun h _ hg => ?_,fun h i => h _ (mem_range_self i)⟩⟩
    obtain ⟨i,rfl⟩ := hg; exact h i
  let B := finBasis ℝ E
  have hs := span ho ((finite_range B).image A)
  rw [← Submodule.map_span,B.span_eq,Submodule.map_top] at hs
  convert hs using 1
  ext x
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨A (-u),⟨_,rfl⟩,fun i => ?_⟩
    simpa [sub_eq_add_neg] using sub_nonneg.mpr (hu i)
  · rintro ⟨_,⟨u,rfl⟩,hu⟩
    refine ⟨-u,fun i => ?_⟩
    rw [map_neg,Pi.neg_apply]
    have hh : 0 ≤ x i + A u i := hu i
    linarith

/-- Uniform rounding lemma. Here `s` ranges over all feasible simultaneous
upper bounds, and the original witness `v` can be arbitrarily far away. -/
theorem round (A : E →ₗ[ℝ] Vector T) (c : Vector T) {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s : Vector T, (∃ v, ∀ i, A v i + c i ≤ s i) →
      ∃ r, ∀ i, α * (A r i + c i) ≤ max 0 (s i - δ) := by
  obtain ⟨C,hC,he⟩ := bounds_poly A
  let one : Vector T := fun _ => 1
  have pos (g : Dual ℝ (Vector T)) (hg : g ∈ C) (x : Vector T) (hx : ∀ i, 0 ≤ x i) :
      0 ≤ g x := (he x).mp ⟨0,by simpa using hx⟩ g hg
  let P := {g ∈ C | 0 < g c}
  have hp : P.Finite := hC.subset (fun _ h => h.1)
  let f (g : Dual ℝ (Vector T)) := (1-α)*g c / (g one+1)
  have hf : ∀ a ∈ f '' P, 0 < a := by
    rintro _ ⟨g,⟨hg,hg'⟩,rfl⟩
    have h := pos g hg one (fun _ => zero_le_one)
    exact div_pos (mul_pos (sub_pos.mpr hb) hg') (by linarith)
  obtain ⟨δ,hd,hd'⟩ := (hp.image f).isCompact.exists_forall_le' continuous_id.continuousOn hf
  refine ⟨δ,hd,fun s hs => ?_⟩
  let t (i : T) := max 0 (s i - δ)
  have feas : s-c ∈ {b : Vector T | ∃ u, ∀ i, A u i ≤ b i} := by
    obtain ⟨u,hu⟩ := hs
    exact ⟨u,fun i => le_sub_iff_add_le.mpr (hu i)⟩
  have ht : α⁻¹ • t-c ∈ {b : Vector T | ∃ u, ∀ i, A u i ≤ b i} := by
    apply (he _).mpr
    intro g hg
    rw [map_sub,map_smul,smul_eq_mul,sub_nonneg,← div_eq_inv_mul,le_div_iff₀ ha]
    rcases le_or_gt (g c) 0 with hn|hn
    · exact (mul_nonpos_of_nonpos_of_nonneg hn ha.le).trans (pos g hg t (fun _ => le_max_left _ _))
    have ho := pos g hg one (fun _ => zero_le_one)
    have he' := (le_div_iff₀ (show 0 < g one+1 by linarith)).mp
      (show δ ≤ f g from hd' _ ⟨g,⟨hg,hn⟩,rfl⟩)
    have hs' := (he _).mp feas g hg
    have hu := pos g hg (t - (s-δ • one)) (fun i => sub_nonneg.mpr (by simp [one,t]))
    rw [map_sub,map_sub,map_smul,smul_eq_mul] at hu
    rw [map_sub] at hs'
    linarith
  obtain ⟨r,hr⟩ := ht
  refine ⟨r,fun i => ?_⟩
  have h := hr i
  rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul,le_sub_iff_add_le,
    le_div_iff₀' ha] at h
  exact h

end SmoothRates.Projection
