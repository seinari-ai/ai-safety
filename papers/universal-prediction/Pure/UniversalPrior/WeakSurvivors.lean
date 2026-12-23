import Pure.UniversalPrior.WeakMeasure

/-! The budget from priority i onward is at most 8/15 of a depth-width(i)
cylinder. A chosen batch starts with at least 3/4, leaving at least 13/60
of the cylinder after all its own and later exclusions. -/
namespace UniversalPrior.Weak
open MeasureTheory

theorem code_closed {Q} (h : ClosedCode Q) : IsClosed Q := by
  obtain ⟨U,_,rfl⟩ := h
  exact (opens_open U).isClosed_compl

variable {P : ℕ → Set Path} {B : ℕ → List Hole}

private theorem closed_safe (B : ℕ → List Hole) : IsClosed (safe B) := by
  have he : safe B = ⋂ i, ⋂ h ∈ B i, (forbidden h)ᶜ := by ext; simp [safe,allowed]
  rw [he]
  exact isClosed_iInter fun _ => isClosed_iInter fun h => isClosed_iInter fun _ =>
    (forbidden_clopen h).isOpen.isClosed_compl

private def future (B : ℕ → List Hole) (i : ℕ) : Set Path := ⋃ n : ℕ, (allowed (B (i+n)))ᶜ

private theorem batch (hb : Chosen P B) (i : ℕ) :
    mass (allowed (B i))ᶜ ≤ 1/(2:ℝ)^width i/2 := by
  have h := hb.one i
  cases he : B i with
  | nil => simp [allowed,mass]; positivity
  | cons a l =>
    have hl : l = [] := by simpa [he] using h
    subst l
    have hshape := hb.shape i a (by simp [he])
    have heq : (allowed [a])ᶜ = forbidden a := by ext; simp [allowed]
    rw [heq,forbidden_mass a hshape.2.1,cyl_mass,hshape.1]

private theorem future_bound (hb : Chosen P B) (i : ℕ) :
    mass (future B i) ≤ 8/15 * (1/(2:ℝ)^width i) := by
  let c := 1/(2:ℝ)^width i/2
  have hs : HasSum (fun n : ℕ => c * (1/16:ℝ)^n) (8/15 * (1/(2:ℝ)^width i)) := by
    rw [show 8/15 * (1/(2:ℝ)^width i) = c * (1-1/16)⁻¹ by unfold c; ring]
    exact (hasSum_geometric_of_lt_one (r := (1/16:ℝ)) (by norm_num) (by norm_num)).mul_left c
  refine mass_union_of_hasSum hs fun n => ?_
  apply (batch hb (i+n)).trans
  have hw : width (i+n) = width i + 4*n := by unfold width; omega
  rw [hw,pow_add,pow_mul,show (2:ℝ)^4 = 16 by norm_num,div_pow,one_pow]
  unfold c; exact le_of_eq (by ring)

private theorem decompose (B : ℕ → List Hole) (i : ℕ) :
    allowed (past B i) ⊆ safe B ∪ future B i := by
  intro α hα
  apply or_iff_not_imp_right.mpr
  intro h j
  by_cases hj : j < i
  · intro a ha
    exact hα a (List.mem_flatMap.mpr ⟨j,by simpa using hj,ha⟩)
  · by_contra bad
    exact h (Set.mem_iUnion.mpr ⟨j-i,by rw [Nat.add_sub_of_le (by omega : i ≤ j)]; exact bad⟩)

private theorem survive_batch (hb : Chosen P B) (i : ℕ) (h : Hole) (hh : h ∈ B i) :
    0 < mass ((P i ∩ safe B) ∩ cyl h.1) := by
  have sub : (P i ∩ allowed (past B i)) ∩ cyl h.1 ⊆ ((P i ∩ safe B) ∩ cyl h.1) ∪ future B i := by
    rintro α ⟨⟨hP,hA⟩,hc⟩
    exact (decompose B i hA).imp_left fun hs => ⟨⟨hP,hs⟩,hc⟩
  have le := (hb.high i h hh).trans ((measureReal_mono sub).trans (measureReal_union_le _ _))
  have hl : 0 < mass (cyl h.1) := by rw [cyl_mass]; positivity
  have ht : mass (future B i) ≤ 8/15 * mass (cyl h.1) := by
    rw [cyl_mass,(hb.shape i h hh).1]; exact future_bound hb i
  unfold mass at *
  linarith only [le,hl,ht]

theorem survives {r : Word → ℝ} (hp : Complete P) (hb : Chosen P B)
    (hj : ∀ i h, h ∈ B i → ∀ α ∈ safe B ∩ cyl h.1,
      r (pref α h.2) = 1/2 ∧ r (pref α (h.2+1)) = 1) :
    IsClosed (safe B) ∧ 0 < mass (safe B) ∧ Recurrent (safe B) r := by
  have hs := closed_safe B
  refine ⟨hs,?_,?_⟩
  · have sub : Set.univ ⊆ safe B ∪ future B 0 := by
      intro α _; apply decompose; simp [past,allowed]
    have h : mass Set.univ ≤ mass (safe B) + mass (future B 0) :=
      (measureReal_mono sub).trans (measureReal_union_le _ _)
    have hu : mass Set.univ = 1 := by simp [mass,Measure.real]
    have ht := future_bound hb 0
    norm_num [width] at ht
    linarith only [ht,hu,h]
  · intro Q hQ hq N
    obtain ⟨K,hK⟩ := density ((code_closed hQ).inter hs) hq
    obtain ⟨i,hi,rfl⟩ := hp.2 Q hQ (max K N)
    obtain ⟨x,hx,hhigh⟩ := hK (width i) (by unfold width; omega)
    have sub : (P i ∩ safe B) ∩ cyl x ⊆ (P i ∩ allowed (past B i)) ∩ cyl x := by
      rintro α ⟨⟨hP,hA⟩,hc⟩
      refine ⟨⟨hP,fun a ha => ?_⟩,hc⟩
      obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp ha
      exact hA j a hj
    obtain ⟨a,ha⟩ := hb.found i x hx (hhigh.le.trans (measureReal_mono sub))
    obtain ⟨he,hl,_⟩ := hb.shape i a ha
    exact ⟨a.1,survive_batch hb i a ha,a.2,by unfold width at he; omega,hj i a ha⟩

#print axioms survives
end UniversalPrior.Weak
