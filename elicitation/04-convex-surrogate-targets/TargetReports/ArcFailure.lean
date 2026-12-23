import TargetReports.Reciprocal

/-! # The fractional cut can elicit without calibrating

At half cost, no decoder can calibrate the single arc on four labels.
The discontinuity is forced by two families of optimal reports. -/

noncomputable section
open Filter Topology Set
namespace ConvexReports.Targets.Arc
open Gate (Pair left)

namespace Four

def flat : Law (Fin 4) := ⟨fun _ => 1/4,fun _ => by norm_num,by norm_num⟩

def skew (d : ℝ) (hd : d ∈ Ioo (0:ℝ) (1/2)) : Law (Fin 4) :=
  ⟨![0,1/2+d,1/2-d,0],by
    intro i; fin_cases i <;> simp <;> linarith [hd.1,hd.2],by simp [Fin.sum_univ_succ]; ring⟩

variable {e : Fin 4 → ℝ}

theorem endpoint (h : StrictMono e) : Cut flat e (1/2) 1 1 := by
  refine ⟨by norm_num [flat],⟨zero_le_one,le_rfl⟩,?_⟩
  norm_num [left,flat,Fin.sum_univ_succ,h.lt_iff_lt]

def fraction (d : ℝ) := (1/2)/(1/2+d)

theorem interior (h : StrictMono e) {d : ℝ} (hd : d ∈ Ioo (0:ℝ) (1/2)) :
    Cut (skew d hd) e (1/2) 1 (fraction d) := by
  have hp : 0 < (1:ℝ)/2+d := by linarith [hd.1]
  refine ⟨hp,⟨div_nonneg (by norm_num) hp.le,(div_le_iff₀ hp).mpr (by linarith [hd.1])⟩,?_⟩
  have hl : left (skew d hd) e 1 = 0 := by
    norm_num [left,skew,Fin.sum_univ_succ,h.lt_iff_lt]
  rw [hl,zero_add]; exact mul_div_cancel₀ _ hp.ne'

def path (e : Fin 4 → ℝ) (d : ℝ) : Pair :=
  let t := -((1/2+d)*bump (fraction d))
  (e 1 + (2*fraction d-1)*(1+t),t)

theorem crosses (h : StrictMono e) (he : Probe.Spaced e) (ψ : Pair → Option (Fin 4)) :
    ¬Calibrated obs (Reject.goal (1/2)) (loss e (1/2)) ψ := by
  intro hc
  obtain ⟨x,ε,hε,hx⟩ := (hc flat).2
  let f := risk (loss e (1/2)) (obs flat)
  have hf : Continuous f := continuous_finsetSum _ (fun i _ => continuous_const.mul
    (continuousOn_univ.mp (((convex e (1/2)) i).continuousOn isOpen_univ)))
  have hp : ContinuousAt (path e) 0 := by
    unfold path fraction bump; fun_prop (disch := norm_num)
  have h₀ : path e 0 = Cut.site flat e 1 1 := by norm_num [path,fraction,Cut.site,Cut.ht,bump]
  have hnear : ∀ᶠ d in 𝓝 0, f (path e d) < f x + ε := by
    apply (hf.continuousAt.comp hp).eventually_lt continuousAt_const
    change f (path e 0) < f x + ε
    rw [h₀]
    exact ((endpoint h).optimal he).1 x |>.trans_lt (lt_add_of_pos_right _ hε)
  obtain ⟨d,hd,hl⟩ := ((show ∀ᶠ d in 𝓝[>] (0:ℝ), d ∈ Ioo (0:ℝ) (1/2) from
    Ioo_mem_nhdsGT (by norm_num)).and (hnear.filter_mono nhdsWithin_le_nhds)).exists
  have hflat : ψ (path e d) ∈ Reject.goal (1/2) flat := by
    by_contra hn; exact hl.not_ge (hx _ hn)
  have hskew : ψ (path e d) ∈ Reject.goal (1/2) (skew d hd) := by
    obtain ⟨v,δ,hδ,hv⟩ := (hc (skew d hd)).2
    by_contra hn
    exact (hv _ hn).not_gt (((interior h hd).optimal he).1 v |>.trans_lt (lt_add_of_pos_right _ hδ))
  have h₁ := hflat none
  have h₂ := hskew (some 1)
  cases hψ : ψ (path e d) with
  | none =>
    rw [hψ] at h₂; change 1/2+d ≤ (1:ℝ)/2 at h₂; linarith [hd.1]
  | some i =>
    rw [hψ] at h₁; change (1:ℝ)/2 ≤ 1/4 at h₁; norm_num at h₁

end Four
end ConvexReports.Targets.Arc
