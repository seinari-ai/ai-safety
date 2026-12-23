import Applications
import Mathlib.Topology.Baire.CompleteMetrizable

/-! # Countably many candidate selectors

If every line along which a property is constant must freeze at least one
of countably many linear selectors, every atlas must freeze one fixed selector
on an open patch. This applies when no selector can be recovered from a target
value, or even from a single level set's collection of lines.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical
namespace EDim

variable {X E F ι : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ X] {U : Set X} {A : Type*} {G : X → A} {k : ℕ}

/-- A subspace covered by countably many real subspaces lies in one of them. -/
theorem one_space [Countable ι] (P : Submodule ℝ X) (D : ι → Submodule ℝ X)
    (cover : ∀ v ∈ P, ∃ i, v ∈ D i) : ∃ i, P ≤ D i := by
  let := FiniteDimensional.complete ℝ P
  let T (i : ι) := (D i).comap P.subtype
  have hu : (⋃ i, (T i : Set P)) = univ := eq_univ_iff_forall.mpr fun v =>
    mem_iUnion.mpr (cover v v.property)
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i => (T i).closed_of_finiteDimensional) hu
  refine ⟨i,Submodule.comap_subtype_eq_top.mp (top_unique ?_)⟩
  intro y _
  obtain ⟨t,ht,he⟩ := (along isOpen_interior hx y).exists_gt
  have h : t • y ∈ T i := by simpa using (T i).sub_mem (interior_subset he) (interior_subset hx)
  exact ((T i).smul_mem_iff ht.ne').mp h

namespace Atlas
variable (s : Atlas U G k)

/-- On the open chart, the graph of the flat direction spaces is closed
relative to the chart. Test a short displacement using a midpoint gap. -/
theorem open_gap (ho : IsOpen U) : IsOpen {p : X × X | p.1 ∈ U ∧ p.2 ∉ s.K p.1} := by
  apply isOpen_iff_mem_nhds.mpr
  rintro ⟨x,v⟩ ⟨hx,hv⟩
  obtain ⟨t,ht,hz⟩ := (along ho hx v).exists_gt
  have nz : ¬Flat s.f x (x+t • v) := by
    rw [s.cell x hx _ hz,add_sub_cancel_left,(s.K x).smul_mem_iff ht.ne']
    exact hv
  have hlt : 2*s.f (midpoint ℝ x (x+t • v)) < s.f x + s.f (x+t • v) :=
    lt_of_le_of_ne (mid_le s.cv hx hz) nz
  let z (p : X × X) := p.1 + t • p.2
  have cz : Continuous z := continuous_fst.add (continuous_const.smul continuous_snd)
  have cm : Continuous (fun p : X × X => midpoint ℝ p.1 (z p)) := by
    simp only [mid_smul]
    exact (continuous_const.smul continuous_fst).add (continuous_const.smul cz)
  have f := s.cv.continuousOn ho
  have h₁ : ContinuousAt (fun p : X × X => s.f p.1) (x,v) :=
    (f.continuousAt (ho.mem_nhds hx)).comp continuousAt_fst
  have h₂ : ContinuousAt (fun p : X × X => s.f (z p)) (x,v) :=
    ContinuousAt.comp (f := z) (f.continuousAt (ho.mem_nhds hz)) cz.continuousAt
  have hm : ContinuousAt (fun p : X × X => s.f (midpoint ℝ p.1 (z p))) (x,v) :=
    ContinuousAt.comp (f := fun p : X × X => midpoint ℝ p.1 (z p))
      (f.continuousAt (ho.mem_nhds (s.cv.1.midpoint_mem hx hz))) cm.continuousAt
  have ev : ∀ᶠ p : X × X in 𝓝 (x,v), 2*s.f (midpoint ℝ p.1 (z p)) < s.f p.1 + s.f (z p) :=
    (continuousAt_const.mul hm).eventually_lt (h₁.add h₂) hlt
  filter_upwards [ev,continuousAt_fst.eventually (ho.eventually_mem hx),
    cz.continuousAt.eventually (ho.eventually_mem hz)] with p hp hx' hz'
  refine ⟨hx',fun e => hp.ne ((s.cell _ hx' _ hz').mpr ?_)⟩
  simpa [z] using (s.K p.1).smul_mem t e

/-- Disjointness from a fixed subspace persists locally. -/
theorem transverse (ho : IsOpen U) {x : X} (hx : x ∈ U) {T : Submodule ℝ X}
    (tr : Disjoint (s.K x) T) : ∀ᶠ y in 𝓝 x, Disjoint (s.K y) T := by
  let := FiniteDimensional.proper_real X
  let Q : Set X := sphere 0 1 ∩ T
  have hQ : IsCompact Q := (isCompact_sphere _ _).inter_right T.closed_of_finiteDimensional
  have sub : {x} ×ˢ Q ⊆ {p : X × X | p.1 ∈ U ∧ p.2 ∉ s.K p.1} := by
    rintro ⟨a,v⟩ ⟨(rfl : a = x),h,hv⟩
    refine ⟨hx,fun e => ?_⟩
    have eq := Submodule.disjoint_def.mp tr v e hv
    simp [eq] at h
  obtain ⟨W,V,hw,_,hwx,hv,h⟩ := generalized_tube_lemma isCompact_singleton hQ (s.open_gap ho) sub
  filter_upwards [hw.mem_nhds (hwx (mem_singleton _))] with y hy
  apply Submodule.disjoint_def.mpr
  intro v hk ht
  by_contra hn
  let t := 1 / ‖v‖
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hn
  have hs : t • v ∈ sphere (0:X) 1 := by
    rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_of_pos (show 0 < t by unfold t; positivity)]
    exact div_mul_cancel₀ _ hp.ne'
  exact (h (show (y,t • v) ∈ W ×ˢ V from ⟨hy,hv ⟨hs,T.smul_mem _ ht⟩⟩)).2 ((s.K y).smul_mem _ hk)

private lemma rank_add {P T D : Submodule ℝ X} (ht : Disjoint P T) (hp : P ≤ D) (ht' : T ≤ D) :
    finrank ℝ P + finrank ℝ T ≤ finrank ℝ D := by
  have h := P.finrank_sup_add_finrank_inf_eq T
  rw [ht.eq_bot,finrank_bot,add_zero] at h
  exact h.ge.trans (Submodule.finrank_mono (sup_le hp ht'))

/-- A neighborhood with constant, minimum flat dimension. -/
theorem thin_patch (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ W ⊆ U, IsOpen W ∧ W.Nonempty ∧ ∀ x ∈ W, ∀ y ∈ U, finrank ℝ (s.K x) ≤ finrank ℝ (s.K y) := by
  let S : Set ℕ := (fun x => finrank ℝ (s.K x)) '' U
  obtain ⟨x,hx,he⟩ := Nat.sInf_mem (s := S) (hn.image _)
  obtain ⟨T,hT⟩ := (s.K x).exists_isCompl
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    ((ho.eventually_mem hx).and (s.transverse ho hx hT.disjoint))
  refine ⟨ball x r,fun _ hw => (hsub hw).1,isOpen_ball,⟨x,mem_ball_self hr⟩,?_⟩
  intro a ha b hb
  have h := rank_add (D := ⊤) (hsub ha).2 le_top le_top
  rw [finrank_top,← Submodule.finrank_add_eq_of_isCompl hT] at h
  exact (Nat.le_of_add_le_add_right h).trans (he.trans_le (Nat.sInf_le ⟨b,hb,rfl⟩))

/-- Where the dimension is minimal, containment in a fixed subspace is closed. -/
lemma branch_closed (ho : IsOpen U) {W : Set X} (sub : W ⊆ U)
    (thin : ∀ x ∈ W, ∀ y ∈ U, finrank ℝ (s.K x) ≤ finrank ℝ (s.K y)) (D : Submodule ℝ X) :
    IsClosed {x : W | s.K x ≤ D} := by
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ¬s.K x ≤ D at hx
  let P := D ⊓ s.K x
  have lt : finrank ℝ P < finrank ℝ (s.K x) :=
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_right (fun e => hx (e ▸ inf_le_left)))
  obtain ⟨S,hS⟩ := P.exists_isCompl
  let T := D ⊓ S
  have td : T ≤ D := inf_le_left
  have tr : Disjoint (s.K x) T := Submodule.disjoint_def.mpr fun v h₁ h₂ =>
    Submodule.disjoint_def.mp hS.disjoint v ⟨h₂.1,h₁⟩ h₂.2
  have hs := D.finrank_sup_add_finrank_inf_eq S
  have hs' := (D ⊔ S).finrank_le
  have ht : finrank ℝ D ≤ finrank ℝ P + finrank ℝ T := by
    have := Submodule.finrank_add_eq_of_isCompl hS
    unfold T
    omega
  filter_upwards [continuous_subtype_val.continuousAt.eventually (s.transverse ho (sub x.property) tr)] with y hy
  intro he
  have h := rank_add hy he td
  have := thin _ x.property _ (sub y.property)
  omega

/-- A countable disjunction of fixed directional constraints reduces on some
open ball to one constraint, uniformly for all flat directions. -/
theorem branch [Countable ι] (ho : IsOpen U) (hn : U.Nonempty) (D : ι → Submodule ℝ X)
    (cover : ∀ x ∈ U, ∀ v ∈ s.K x, ∃ i, v ∈ D i) :
    ∃ i, ∃ W ⊆ U, IsOpen W ∧ Convex ℝ W ∧ W.Nonempty ∧ ∀ x ∈ W, s.K x ≤ D i := by
  let := FiniteDimensional.complete ℝ X
  obtain ⟨V,sub,vo,vn,thin⟩ := s.thin_patch ho hn
  let := vo.baireSpace
  let : Nonempty V := vn.to_subtype
  have hu : (⋃ i, {x : V | s.K x ≤ D i}) = univ := eq_univ_iff_forall.mpr fun x =>
    mem_iUnion.mpr (one_space _ D (cover x (sub x.property)))
  obtain ⟨i,x,hx⟩ := nonempty_interior_of_iUnion_of_closed
    (fun i => s.branch_closed ho sub thin (D i)) hu
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp
    ((vo.isOpenMap_subtype_val _ isOpen_interior).mem_nhds (mem_image_of_mem _ hx))
  have hh : ∀ y ∈ ball (x:X) r, y ∈ U ∧ s.K y ≤ D i := by
    intro y hy
    obtain ⟨z,hz,rfl⟩ := hsub hy
    exact ⟨sub z.property,interior_subset hz⟩
  exact ⟨i,_,fun _ h => (hh _ h).1,isOpen_ball,convex_ball _ _,⟨x,mem_ball_self hr⟩,fun _ h => (hh _ h).2⟩

end Atlas
end EDim
