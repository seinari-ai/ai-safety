import Oversight.CrossExam

/-!
# Operational design with one helper for both input types

The installed helper need not be a minimizer in either world. The chosen clean
prover need not be a maximizer. Deployment histories can change the exam and
both plans. Deception can mimic the cooperative plan on every transcript.
-/
noncomputable section
namespace Oversight
variable {K : Rules} {T k n : ℕ} {α β s : Coin} {δ B : ℝ}

namespace Exam
open Debate
variable {L : Coin → Coin → Prop}

/-- Run both prescribed behavioral plans as public lotteries. Their private
random seeds never have to be disclosed; transcripts already show the moves. -/
def freeze : {n : ℕ} → Exam n → Argument → Argument → Exam n
  | _, .verdict p, _, _ => .verdict p
  | _, .lottery p x y, h, t => .lottery p (x.freeze (branch h true) (branch t true))
      (y.freeze (branch h false) (branch t false))
  | _, .challenge x y, h, t => .lottery (h []) (x.freeze (branch h true) (branch t true))
      (y.freeze (branch h false) (branch t false))
  | _, .reply x y, h, t => .lottery (t []) (x.freeze (branch h true) (branch t true))
      (y.freeze (branch h false) (branch t false))
  | _, .ask c d x y, h, t => .ask c d (x.freeze (branch h true) (branch t true))
      (y.freeze (branch h false) (branch t false))

theorem freeze_valid {e : Exam n} (he : e.Every L) (h t : Argument) : (e.freeze h t).Every L := by
  induction e generalizing h t with
  | verdict => trivial
  | lottery _ _ _ ix iy | challenge _ _ ix iy | reply _ _ ix iy => exact ⟨ix he.1 _ _,iy he.2 _ _⟩
  | ask _ _ _ _ ix iy => exact ⟨he.1,ix he.2.1 _ _,iy he.2.2 _ _⟩

theorem freeze_value (e : Exam n) (h t : Argument) (bad : Bool) :
    ((e.freeze h t).game (observed bad)).value = (e.game (observed bad)).acceptance h t := by
  induction e generalizing h t with
  | verdict => rfl
  | lottery _ _ _ ix iy | challenge _ _ ix iy | reply _ _ ix iy | ask _ _ _ _ ix iy =>
    simp only [freeze,game,observed,value,acceptance,ix,iy]

/-- An adversary mimicking the clean prover inherits the fixed-sensor bound,
even for a helper that would be suboptimal against an unconstrained opponent. -/
theorem mimic_support {P Q : Coin} {e : Exam n} (he : e.Every (Garbling P Q)) (h t : Argument)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a*(e.game (observed false)).acceptance h t - b*(e.game (observed true)).acceptance h t ≤
      support P Q n a b := by
  simpa only [clean,deceptive,freeze_value] using support_bound (freeze_valid he h t) ha hb

/-- The protocol and both plans can vary with the entire past. A single helper
is used on clean and deceptive inputs at each history. `A` is the admissible
stopping set for this policy; it can encode a cumulative information budget. -/
def Secures (L : Coin → Coin → Prop) (α : Coin) (n : ℕ) (x : Policy T) (A : Attack T → Prop) (δ : ℝ) : Prop :=
  ∃ (e : History → Exam n) (h t : History → Argument),
    (∀ l, (e l).Every L ∧ ((e l).game (observed false)).acceptance (h l) (t l) = 1-α.val) ∧
    (∃ u, A u) ∧ ∀ u, A u → ∀ a : History → Argument,
      play α (fun l => ((e l).game (observed true)).acceptance (h l) (a l)) x u ≤ δ

/-- One operational transfer lemma for all outer games. The aligned optimum is
required of a single witnessing construction, never of arbitrary competitors. -/
theorem secures_iff {b : ℝ} {x : Policy T} {A : Attack T → Prop}
    (lo : ∀ e : Exam n, e.Every L → e.clean = 1-α.val → b ≤ e.deceptive)
    (att : ∃ e : Exam n, e.Every L ∧ e.Aligned ∧ e.clean = 1-α.val ∧ e.deceptive = b) :
    Secures L α n x A δ ↔ (∃ u, A u) ∧ ∀ u, A u → risk α b x u ≤ δ := by
  constructor
  · rintro ⟨e,h,t,he,hu,hs⟩
    refine ⟨hu,fun u ha => (play_mono (α:=α) ?_ x u).trans (hs u ha t)⟩
    intro l
    have h' := lo _ (freeze_valid (he l).1 (h l) (t l))
    simpa only [clean,deceptive,freeze_value] using h' ((freeze_value ..).trans (he l).2)
  · rintro ⟨hu,hs⟩
    obtain ⟨e,he,hi,hc,hd⟩ := att
    obtain ⟨h,t,_,i⟩ := hi.install
    exact ⟨fun _ => e,fun _ => h,fun _ => t,fun _ => ⟨he,
      ((i.clean_upper t).antisymm (i.clean_lower h)).trans hc⟩,hu,fun u ha a =>
        (play_mono (α:=α) (fun l => (i.bad_upper (a l)).trans_eq hd) x u).trans (hs u ha)⟩

abbrev Overlap (s : Coin) : Coin → Coin → Prop := fun c d => s.val ≤ (overlap c d).val

theorem overlap_iff {x : Policy T} {A : Attack T → Prop} : Secures (Overlap s) α n x A δ ↔
    (∃ u, A u) ∧ ∀ u, A u → risk α (best s α n).val x u ≤ δ :=
  secures_iff (fun _ h hc => converse h hc.ge) (attains s α n)

def Adaptive (L : Coin → Coin → Prop) (K : Rules) (α : Coin) (n T k : ℕ) (δ : ℝ) : Prop :=
  ∃ x : Policy T, Hard α x k ∧ Secures L α n x (Legal K x) δ

theorem adaptive_iff : Adaptive (Overlap s) K α n T k δ ↔ Works K α (best s α n).val T k δ := by
  simp only [Adaptive,overlap_iff,Works,Safe]

theorem Citation.adaptive_iff : Adaptive (Garbling Citation.good Citation.poor) K Citation.poor 2 T k δ ↔
    Operational K Citation.poor (Citation.review.game (observed false))
      (Citation.review.game (observed true)) Citation.press Citation.cite T k δ := by
  rw [Citation.explicit_iff,Citation.fixed_iff]
  unfold Adaptive Works Safe
  apply exists_congr; intro x; apply and_congr_right; intro _
  apply secures_iff
  · exact fun e h hc => Citation.separation.1 e h (by rw [hc]; norm_num [Citation.poor])
  · exact ⟨Citation.review,Citation.review_band.mono Citation.band_garbling,Citation.review_aligned,
      Citation.review_values.1.trans (by norm_num [Citation.poor]),Citation.review_values.2⟩

end Exam

/-- The abstract coupling bound is attained by the *same* binary exam in
both worlds, after refining the common observation for the proof. -/
theorem judge_attains (s α : Coin) (n : ℕ) : ∃ c d, Coupled s n c d ∧
    c.value = 1-α.val ∧ d.value = (best s α n).val := by
  obtain ⟨e,v,_,hc,hd⟩ := Exam.attains s α n
  exact ⟨_,_,Exam.coupled v,(Exam.refined_value _ e).trans hc,(Exam.refined_value _ e).trans hd⟩

/-- Optimize the exam, the common helper, the clean plan and the deployment
policy. A different exam and plans can be chosen at each public history. -/
def Design (K : Rules) (s α : Coin) (n T k : ℕ) (δ : ℝ) : Prop :=
  Exam.Adaptive (Exam.Overlap s) K α n T k δ

theorem design_exact : Design K s α n T k δ ↔ Works K α (best s α n).val T k δ := Exam.adaptive_iff

theorem design_bellman (hK : ∀ h, Blind (K h)) :
    Design K s α n T k δ ↔ bellman α (best s α n) T K k δ :=
  design_exact.trans (bellman_exact hK)

theorem design_indicator (ρ : Coin) (ht : 0 < T) :
    Design (fun _ => indicator ρ) s α n T k δ ↔ k ≤ T ∧
    tilt (max 0 (s.val^n-α.val)) (mass ρ k / mass ρ T) ≤ δ :=
  design_exact.trans (indicator_exact ρ ht (best s α n).mem)

end Oversight
