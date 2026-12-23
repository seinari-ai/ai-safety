import Gametheory.Brouwer

/-! # Fixed points on products of norm balls

We import the standard-simplex theorem of the Scarf–Brouwer project. A bounded
map of a finite-dimensional real space factors through a large simplex.
Radial clipping then gives the particular form needed in the deformation proof.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical
namespace EDim

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def clip (a : E) (r : ℝ) (x : E) := a + (r / max r ‖x-a‖) • (x-a)

lemma clip_cont (a : E) {r : ℝ} (hr : 0 < r) : Continuous (clip a r) := by
  have hp (x : E) : max r ‖x-a‖ ≠ 0 := (hr.trans_le (le_max_left _ _)).ne'
  exact continuous_const.add ((continuous_const.div
    (continuous_const.max (continuous_id.sub continuous_const).norm) hp).smul
      (continuous_id.sub continuous_const))

lemma clip_mem (a : E) {r : ℝ} (hr : 0 < r) (x : E) : clip a r x ∈ closedBall a r := by
  have hp := hr.trans_le (le_max_left r ‖x-a‖)
  rw [mem_closedBall, dist_eq_norm, clip, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos (div_pos hr hp), div_mul_eq_mul_div, div_le_iff₀ hp]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hr.le

lemma clip_eq {a x : E} {r : ℝ} (hr : 0 < r) (hx : x ∈ closedBall a r) : clip a r x = x := by
  rw [mem_closedBall, dist_eq_norm] at hx
  rw [clip,max_eq_left hx,div_self hr.ne',one_smul,add_sub_cancel]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

/-- A continuous map on the whole space with bounded image has a fixed point. -/
theorem fixed_compact {f : E → E} (hf : Continuous f) {D : Set E} (hd : IsCompact D)
    (him : ∀ x, f x ∈ D) : ∃ x, f x = x := by
  let n := finrank ℝ E
  let e : E ≃L[ℝ] (Fin n → ℝ) := (finBasis ℝ E).equivFun.toContinuousLinearEquiv
  obtain ⟨b,hb⟩ := hd.exists_bound_of_continuousOn e.continuous.continuousOn
  let R := |b| + 1
  let M := (n+1 : ℝ) * (2*R)
  have hr : 0 < R := by unfold R; positivity
  have hm : 0 < M := by unfold M; positivity
  let w (x : E) (i : Fin n) := (e (f x) i + R)/M
  have bound (x : E) (i : Fin n) : 0 ≤ w x i ∧ w x i ≤ 2*R/M := by
    have h := (norm_le_pi_norm (e (f x)) i).trans (hb _ (him x))
    rw [Real.norm_eq_abs] at h
    have hh : |e (f x) i| ≤ R := h.trans ((le_abs_self _).trans (by unfold R; linarith))
    refine ⟨div_nonneg (by linarith [(abs_le.mp hh).1]) hm.le,
      div_le_div_of_nonneg_right (by linarith [(abs_le.mp hh).2]) hm.le⟩
  let u (x : E) : Fin (n+1) → ℝ := Fin.cons (α := fun _ => ℝ) (1-∑ i,w x i) (w x)
  have hu (x : E) : u x ∈ stdSimplex ℝ (Fin (n+1)) := by
    constructor
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp only [u,Fin.cons_zero,sub_nonneg]
        have h := Finset.sum_le_card_nsmul Finset.univ (w x) (2*R/M) (fun j _ => (bound x j).2)
        simp only [Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at h
        refine h.trans ?_
        rw [← mul_div_assoc,div_le_iff₀ hm]
        unfold M
        linarith
      · simpa [u] using (bound x j).1
    · simp [u,Fin.sum_univ_succ]
  have cu : Continuous u := by
    have cw (i : Fin n) : Continuous (fun x => w x i) :=
      (((continuous_apply i).comp (e.continuous.comp hf)).add continuous_const).div_const _
    refine continuous_pi fun i => Fin.cases ?_ (fun j => ?_) i
    · simp only [u,Fin.cons_zero]
      exact continuous_const.sub (continuous_finsetSum _ fun j _ => cw j)
    · simpa [u] using cw j
  let S := stdSimplex ℝ (Fin (n+1))
  let l : S → E := fun y => e.symm fun i => y.val i.succ * M - R
  have cl : Continuous l := e.symm.continuous.comp (continuous_pi fun i =>
    (((continuous_apply i.succ).comp continuous_subtype_val).mul continuous_const).sub continuous_const)
  let z : S → S := fun y => ⟨u (l y),hu _⟩
  have cz : Continuous z := (cu.comp cl).subtype_mk _
  obtain ⟨y,hy⟩ := Brouwer (n := ⟨n+1,Nat.succ_pos _⟩) z cz
  refine ⟨l y,?_⟩
  calc
    f (l y) = l (z y) := by
      apply e.injective
      rw [show l (z y) = e.symm _ from rfl,e.apply_symm_apply]
      funext i
      change _ = u (l y) i.succ * M - R
      rw [show u (l y) i.succ = w (l y) i from Fin.cons_succ _ _ i]
      dsimp only [w]
      rw [div_mul_cancel₀ _ hm.ne',add_sub_cancel_right]
    _ = l y := congrArg l hy

/-- The fixed-point input for the local linking argument. -/
theorem fixed_product {x : E} {y : F} {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    {f : E × F → E × F} (hf : ContinuousOn f (closedBall x r ×ˢ closedBall y s))
    (hm : MapsTo f (closedBall x r ×ˢ closedBall y s) (closedBall x r ×ˢ closedBall y s)) :
    ∃ z ∈ closedBall x r ×ˢ closedBall y s, f z = z := by
  let := FiniteDimensional.proper_real E
  let := FiniteDimensional.proper_real F
  let c (z : E × F) := (clip x r z.1, clip y s z.2)
  have cc : Continuous c := ((clip_cont x hr).comp continuous_fst).prodMk
    ((clip_cont y hs).comp continuous_snd)
  have cm (z) : c z ∈ closedBall x r ×ˢ closedBall y s := ⟨clip_mem _ hr _,clip_mem _ hs _⟩
  obtain ⟨z,hz⟩ := fixed_compact (hf.comp_continuous cc cm)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (fun t => hm (cm t))
  have h : z ∈ closedBall x r ×ˢ closedBall y s := hz ▸ hm (cm z)
  have he : c z = z := Prod.ext (clip_eq hr h.1) (clip_eq hs h.2)
  exact ⟨z,h,by simpa [Function.comp_apply,he] using hz⟩

end EDim
