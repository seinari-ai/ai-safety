import Approx.Features
import TargetReports.Radon

/-!
# A real-valued constraint on the disjoint-faces theorem

Disjoint faces are required to conflict when a continuous statistic takes
one and the same value at the two laws. We charge one real coordinate for
this constraint and work without assuming attained minima.
-/

noncomputable section
open Module Finset Filter Topology
open scoped Classical
namespace ConvexReports.Approx
open Rewards Targets Targets.Sphere

variable {A Y X E : Type*} [Fintype X] [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {G : Law Y → Set A}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem atomic_floor {S : Set E} {L : Loss Y E} {ψ : S → A}
    (h : Indirect obs G (Domain.within S L) ψ ∨ Calibrated obs G (Domain.within S L) ψ) :
    ∃ g : Vector Y, ∀ y, ∀ u ∈ S, g y ≤ L y u := by
  have hf (y : Y) : ∃ b : ℝ, ∀ u ∈ S, b ≤ L y u := by
    let i := Reject.point y
    have hr : FiniteRisk (Domain.within S L) i.val := h.elim
      (fun hh => (hh i).1.choose_spec.finiteRisk) (fun hh => (hh i).1)
    obtain ⟨b,hb⟩ := hr
    refine ⟨b,fun u hu => ?_⟩
    simpa [i,Reject.point,risk,Pi.single_apply,Domain.within] using hb (Set.mem_range_self (⟨u,hu⟩ : S))
  exact Classical.axiomOfChoice hf

open Set in
theorem constrained [Nonempty Y] (b : Law Y → ℝ) (hb : Continuous b)
    (hd : ∀ p q, Disjoint (supp p) (supp q) → b p = b q → Disjoint (G p) (G q))
    (h : Via obs G E) : Fintype.card Y - 1 ≤ finrank ℝ E + 1 := by
  obtain ⟨S,L,ψ,hL,he⟩ := h
  obtain ⟨g,hg⟩ := atomic_floor he
  let f : Directions Y → Law Y := side
  have hf : Continuous (obs ∘ f) := sides
  have hc : Continuous (b ∘ f) := hb.comp (continuous_induced_rng.mpr hf)
  let C (x : Directions Y) := {z : E × E | b (f x) = b (f (-x)) →
    z ∈ pairs S L (f x).val (f (-x)).val}
  have hc' (x) : Convex ℝ (C x) := fun _ hu _ hv _ _ ha hb' ha' hx =>
    pairs_convex hL (f x).property.1 (f (-x)).property.1 (hu hx) (hv hx) ha hb' ha'
  have hs (x) : ∃ z, ∀ᶠ y in 𝓝 x, z ∈ C y := by
    by_cases heq : b (f x) = b (f (-x))
    · let a := f x
      let d := f (-x)
      let k : Law Y := ⟨(1/2:ℝ) • (a.val+d.val),fun j => mul_nonneg (by norm_num)
        (add_nonneg (a.property.1 j) (d.property.1 j)),by
          simp [Finset.sum_add_distrib,← Finset.mul_sum,a.property.2,d.property.2]; norm_num⟩
      have hh := split he a d k rfl (hd a d (apart x) heq)
      obtain ⟨z,hz⟩ := local_pair hf (hf.comp continuous_neg) (fun y j =>
        add_nonneg ((f y).property.1 j) ((f (-y)).property.1 j)) hg x hh
      exact ⟨z,hz.mono fun _ hy _ => hy⟩
    have ho : ∀ᶠ y in 𝓝 x, b (f y) ≠ b (f (-y)) :=
      (isOpen_ne_fun hc (hc.comp continuous_neg)).mem_nhds heq
    exact ⟨0,ho.mono fun _ hy heq => (hy heq).elim⟩
  obtain ⟨u,hu⟩ := exists_continuous_forall_mem_convex_of_local_const hc' hs
  by_contra! hn
  have hdim : finrank ℝ (E × ℝ) < finrank ℝ (Bands.total Y).ker := by
    rw [finrank_prod,Bands.dim,finrank_self]; exact hn
  obtain ⟨x,hx⟩ := TauCeti.borsuk_ulam (fun _ => hdim) zero_le_one
    ((u.continuous.fst.sub u.continuous.snd).prodMk hc)
  have heq : b (f (-x)) = b (f x) := congrArg Prod.snd hx
  let v := u x
  let w := u (-x)
  have hw : w.1 - w.2 = v.1 - v.2 := congrArg Prod.fst hx
  have ha : v ∈ pairs S L (f x).val (f (-x)).val := hu x heq.symm
  have hb' : w ∈ pairs S L (f (-x)).val (f x).val := by
    simpa only [neg_neg] using hu (-x) (by simpa only [neg_neg] using heq)
  have hz : (w.2,w.1) ∈ pairs S L (f x).val (f (-x)).val :=
    ⟨hb'.2.1,hb'.1,fun i hi => by simpa only [add_comm] using hb'.2.2 i hi⟩
  have hh := pairs_convex hL (f x).property.1 (f (-x)).property.1 ha hz
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have e : ((1/2:ℝ) • v + (1/2:ℝ) • (w.2,w.1)).1 =
      ((1/2:ℝ) • v + (1/2:ℝ) • (w.2,w.1)).2 := by
    simp only [Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,← smul_add]
    rw [← sub_eq_sub_iff_add_eq_add.mp hw,add_comm]
  have hn' := hh.2.2 _ hh.1
  rw [← e] at hn'
  exact (lt_irrefl _) hn'

/-- Push an arbitrary decision experiment onto an embedded face. -/
def push (e : X ↪ Y) (p : Law X) : Law Y :=
  ⟨fun y => ∑ x, p.val x * ((Pi.single (e x) 1 : Vector Y) y),fun _ =>
    sum_nonneg fun i _ => mul_nonneg (p.property.1 i) (by simp [Pi.single_apply]; split <;> simp),
    by rw [sum_comm]; simp [Pi.single_apply,p.property.2]⟩

theorem push_val (e : X ↪ Y) (p : Law X) (i : X) : (push e p).val (e i) = p.val i := by
  simp [push,Pi.single_apply,e.injective.eq_iff]

theorem push_supp (e : X ↪ Y) (p : Law X) {y : Y} (hy : 0 < (push e p).val y) :
    ∃ i, y = e i ∧ i ∈ supp p := by
  by_cases he : ∃ i, y = e i
  · obtain ⟨i,rfl⟩ := he
    rw [push_val] at hy
    exact ⟨i,rfl,mem_filter.mpr ⟨mem_univ _,hy⟩⟩
  push Not at he
  simp [push,Pi.single_apply,he] at hy

omit [FiniteDimensional ℝ E] in
theorem face (e : X ↪ Y) (h : Via obs G E) : Via obs (G ∘ push e) E := by
  exact (h.restrict (push e)).channel (Q := obs) (fun i => Pi.single (e i) 1)
    (fun _ _ => by simp [Pi.single_apply]; split <;> simp) (fun _ _ => rfl)

end ConvexReports.Approx
