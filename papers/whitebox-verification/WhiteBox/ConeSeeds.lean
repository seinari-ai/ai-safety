import WhiteBox.Pointed
import Mathlib.LinearAlgebra.Vandermonde

/-! Sharing an exposing row across finite random seeds. Any `f+1` seeds
recover the same exposing score and `f` unrestricted scalar readings from
one polynomial evaluation apiece. The other readings vary freely by seed. -/

namespace WhiteBox
open Module
noncomputable section
namespace Wedge

variable {E I T B C : Type} [AddCommGroup E] [Module ℝ E] [Fintype I]
  {s p q b f : ℕ}

private theorem share (a : Fin (f+1) → Row E) :
    ∃ r : I → Row E, ∀ J : Finset I, J.card = f+1 → ∀ x,
      (∀ i ∈ J, r i x = 0) → ∀ j, a j x = 0 := by
  let t (i : I) : ℝ := ((Fintype.equivFin I i).val : ℝ)
  have hi : Function.Injective t := fun _ _ he =>
    (Fintype.equivFin I).injective (Fin.ext (Nat.cast_injective (R := ℝ) he))
  refine ⟨fun i => ∑ j, (t i ^ j.val) • a j, fun J hJ x hz j => ?_⟩
  let e : Fin (f+1) ≃ J := (Fintype.equivFinOfCardEq (by simpa using hJ)).symm
  have he : Function.Injective (fun k => t (e k)) :=
    fun _ _ h => e.injective (Subtype.ext (hi h))
  have hv : (fun k => a k x) = 0 := by
    apply Matrix.eq_zero_of_forall_index_sum_pow_mul_eq_zero he
    intro k
    simpa [LinearMap.sum_apply] using hz (e k) (e k).property
  exact congrFun hv j

variable [FiniteDimensional ℝ E]

/-- The tests may be different for each coalition. A single array suffices
if all their flats fit after reserving one *coalition-wide* slot. -/
theorem shared_score [Finite T] (J : T → Finset I) (hj : ∀ t, (J t).card = f+1)
    (W : T → Wedge E) (score : Row E) (hs : ∀ t, (W t).score = score)
    (hq : ∀ t, finrank ℝ (W t).flat < (f+1)*(q+1)) :
    ∃ a : I → Fin (q+1) → Row E, ∀ t x, (W t).ray x →
      (∀ i ∈ J t, ∀ j, a i j x = 0) → x = 0 := by
  classical
  let slots (t : T) := ((J t) ×ˢ (Finset.univ : Finset (Fin q))).disjSum
    (Finset.univ : Finset (Fin f))
  have hc (t) : finrank ℝ (W t).flat ≤ (slots t).card := by
    have h := hq t
    rw [Nat.mul_succ] at h
    simp only [slots, Finset.card_disjSum, Finset.card_product, hj,
      Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a,ha⟩ := (simultaneous_iff slots (fun t => (W t).flat)).mpr hc
  let coeff : Fin (f+1) → Row E := Fin.cons score (fun j => a (.inr j))
  obtain ⟨r,hr⟩ := share (I := I) coeff
  refine ⟨fun i => Fin.cons (r i) (fun j => a (.inl (i,j))),fun t x hx hz => ?_⟩
  have he := hr (J t) (hj t) x (fun i hi => by simpa using hz i hi 0)
  apply ha t x ((W t).vanishes x hx (by rw [hs]; simpa [coeff] using he 0))
  rintro (⟨i,j⟩|j) h
  · have hi : i ∈ J t := (Finset.mem_product.mp (Finset.inl_mem_disjSum.mp h)).1
    simpa using hz i hi j.succ
  · simpa [coeff] using he j.succ

variable (K : Wedge E) [Fintype B] [DecidableEq B]

/-- A finite set-design problem. Every group of `f+1` clean-accepting seeds
pays for the largest surviving support, including its one-sided cost. -/
def Coverage (I B : Type) [Fintype I] [Fintype B] [DecidableEq B] (s p q b f : ℕ) : Prop :=
  ∃ (L : Finset I) (S : I → Finset B), Fintype.card I ≤ L.card + b ∧
    (∀ i, (S i).card ≤ p) ∧ ∀ J ⊆ L, J.card = f+1 →
      K.price (min s (Fintype.card B - (J.biUnion S).card)) ≤ (f+1)*q

omit [DecidableEq B] in
private theorem design [Finite T] (J : T → Finset I) (hj : ∀ t, (J t).card = f+1)
    (U : T → Finset B) (hc : ∀ t, K.price (U t).card ≤ (f+1)*q) :
    ∃ a : I → Fin q → Row (B → E), ∀ t x, (K.onBlocks (U t)).ray x →
      (∀ i ∈ J t, ∀ j, a i j x = 0) → x = 0 := by
  classical
  let W (t : T) := K.onBlocks (U t)
  have hr (t) : finrank ℝ (W t).flat + (W t).toll ≤ (f+1)*q := by
    rw [show W t = K.onBlocks (U t) from rfl,K.price_eq]; exact hc t
  by_cases h : ∃ t, (W t).Extra
  · obtain ⟨t,ht⟩ := h
    have he := (K.onBlocks_extra _).mp ht
    have hp := hr t
    rw [show (W t).toll = 1 by simp [toll, ht]] at hp
    cases q with
    | zero => simp at hp
    | succ q =>
      apply shared_score J hj W (∑ i : B, K.score.comp (localPatch E i)) (fun _ => rfl)
      intro z
      by_cases hn : (U z).Nonempty
      · have hx : (W z).Extra := (K.onBlocks_extra _).mpr ⟨hn,he.2⟩
        have hz := hr z
        rw [show (W z).toll = 1 by simp [toll,hx]] at hz
        exact hz
      · change finrank ℝ (blocks (fun _ => K.flat) (U z)) < _
        rw [blocks_rank, Finset.not_nonempty_iff_eq_empty.mp hn]
        simp
  · let slots (t : T) := (J t) ×ˢ (Finset.univ : Finset (Fin q))
    have hd (t) : finrank ℝ (W t).flat ≤ (slots t).card := by
      rw [show (slots t).card = (f+1)*q by simp [slots,hj]]
      exact (Nat.le_add_right ..).trans (hr t)
    obtain ⟨a,ha⟩ := (simultaneous_iff slots (fun t => (W t).flat)).mpr hd
    refine ⟨fun i j => a (i,j),fun t x hx hz => ha t x ?_ ?_⟩
    · by_contra hn
      exact h ⟨t,x,hx,hn⟩
    · exact fun ij hij => hz _ (Finset.mem_product.mp hij).1 ij.2

/-- Exact finite-randomness law, including zero scalar slots, empty supports
and cones with no one-sided directions. -/
theorem local_coalition {obs : (B → E) → C} {bad : (B → E) → Prop}
    (cover : ∀ x, bad x → obs x = obs 0 → x ≠ 0 ∧ Sparse s x ∧ ∀ i, K.ray (x i))
    (realize : ∀ x, x ≠ 0 → Sparse s x → (∀ i, K.ray (x i)) →
      ∃ r : ℝ, bad (r • x) ∧ obs (r • x) = obs 0) :
    CanAudit (localPatch E) obs bad I p q b f ↔ K.Coverage I B s p q b f := by
  classical
  rw [normal_form]
  have hfree (P : Finset B) : (Finset.univ \ P).card = Fintype.card B - P.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  constructor
  · rintro ⟨L,S,a,hL,hS,ha⟩
    refine ⟨L,S,hL,hS,fun J hJ hj => ?_⟩
    obtain ⟨t,ht,hc⟩ := Finset.exists_subset_card_eq
      (min_le_right s (Finset.univ \ J.biUnion S).card)
    rw [← hfree,← hc,← K.price_eq]
    let e : Fin ((f+1)*q) ≃ (↥J × Fin q) :=
      (Fintype.equivFinOfCardEq (by simp [hj])).symm
    apply (K.onBlocks t).cost (fun k => a (e k).1 (e k).2)
    intro x hx hz
    by_contra hn
    obtain ⟨r,hb,ho⟩ := realize x hn ⟨⟨t,hc.trans_le (min_le_left ..)⟩,hx.2⟩ hx.1
    apply ha J hJ (by omega) _ hb ho
    constructor
    · intro i hi j hjs
      have hnj : j ∉ t := fun h => (Finset.mem_sdiff.mp (ht h)).2
        (Finset.mem_biUnion.mpr ⟨i,hi,hjs⟩)
      rw [map_smul,localPatch_apply,hx.2 _ hnj,smul_zero]
    · intro i hi j
      have hh := hz (e.symm (⟨i,hi⟩,j))
      rw [e.apply_symm_apply] at hh
      rw [map_smul,show a i j x = 0 from hh,smul_zero]
  · rintro ⟨L,S,hL,hS,hc⟩
    let T := {J : Finset I // J ⊆ L ∧ J.card = f+1} × Small B s
    let U (z : T) := z.2.val \ z.1.val.biUnion S
    have hd (z : T) : K.price (U z).card ≤ (f+1)*q := by
      refine (K.price_mono (le_min ?_ ?_)).trans (hc _ z.1.property.1 z.1.property.2)
      · exact (Finset.card_le_card Finset.sdiff_subset).trans z.2.property
      · rw [← hfree]
        exact Finset.card_le_card fun i hi => Finset.mem_sdiff.mpr
          ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
    obtain ⟨a,ha⟩ := K.design (fun z : T => z.1.val) (fun z => z.1.property.2) U hd
    refine ⟨L,S,a,hL,hS,fun J hJ hj x hx ho hz => ?_⟩
    obtain ⟨J',hJ',hc'⟩ := Finset.exists_subset_card_eq hj
    obtain ⟨hn,⟨t,ht⟩,hr⟩ := cover x hx ho
    let z : T := (⟨J',hJ'.trans hJ,hc'⟩,t)
    refine hn (ha z x ⟨hr,fun i hi => ?_⟩ (fun j hj' => hz.2 j (hJ' hj')))
    by_cases he : i ∈ J'.biUnion S
    · obtain ⟨j,hj',hij⟩ := Finset.mem_biUnion.mp he
      exact hz.1 j (hJ' hj') i hij
    · exact ht i (fun hm => hi (Finset.mem_sdiff.mpr ⟨hm,he⟩))

end Wedge

namespace Trial
variable {F D J I : Type} [Fintype F] [Fintype D] [Fintype J] [Fintype I]
  {R : SAE D J} {w : Trial F D (Vec J)} (h : w.Regular) (hm : w.monitor = R.monitor)
  {p q b f : ℕ}
include h hm

open scoped Classical

theorem off_sae_seeds (he : 0 < w.ε) (hg : w.g^w.L ≠ 0) :
    CanAudit (localPatch (Vec D)) w.report w.Off I p q b f ↔
      R.cone.Coverage I w.Branch w.s p q b f := by
  obtain ⟨hc,hr⟩ := off_rays h hm he hg
  exact R.cone.local_coalition hc hr

theorem sharp_sae_seeds {δ : ℝ} (hs : R.StrictSlack δ) (he : δ ≤ w.ε)
    (reach : w.margin ≤ w.gain * δ) :
    CanAudit (localPatch (Vec D)) w.report w.Bad I p q b f ↔
      R.cone.Coverage I w.Branch w.s p q b f := by
  obtain ⟨hc,hr⟩ := bad_rays h hm hs he reach
  exact R.cone.local_coalition hc hr

end Trial
end
end WhiteBox
