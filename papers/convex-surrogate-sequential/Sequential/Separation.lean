import Sequential.Overlap

/-!
# Exact sequential separation: 2n+1 versus 3n

The calibrated construction asks for a positive precision t and then
regresses x+z/t and y-z/t in the two channels. The price in a fixed
attained protocol is three whole blocks, in any order, with any menus.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential.Overlap

abbrev side (b : Bool) (n : ℕ) : Slot Query := ⟨n,{some b}⟩

def half (n : ℕ) (b : Bool) : Vector (Pair n) →ₗ[ℝ] Coord n :=
  LinearMap.pi fun i => LinearMap.proj (b,i)

variable (n : ℕ) [NeZero n]

theorem exact_upper : Resolves (data n) [side false (n+n), side true n] (W n) := by
  let B := pack (half n false) (half n true)
  have hr := Reads.signal (s := side true n) (C := channel n) (q := some true) (mem_singleton _)
    (half n false) Reads.nil
  have hl := hr.signal (s := side false (n+n)) (q := some false) (mem_singleton _) B
  refine ⟨_,hl,?_⟩
  rintro ⟨⟨u,v⟩,w⟩ h
  obtain ⟨h₁,h₂⟩ := (pack_zero _ _ _).mp h
  have hu : u = 0 := ((pack_zero _ _ _).mp h₁).1
  have hw : w = 0 := ((pack_zero _ _ _).mp h₁).2
  have hv : v = 0 := ((pack_zero _ _ _).mp h₂).1
  rw [tie_coords,hu,hw,hv]
  simp

omit [NeZero n] in
private theorem near_tie (c : ℝ) (hc : 0 < c) (u v w : Coord n)
    (hu : ‖((u,v),w)‖ ≤ 1) (hl : u + c⁻¹ • w = 0) (hr : v - c⁻¹ • w = 0) :
    ∀ i j, W n i ((u,v),w) ≤ W n j ((u,v),w) + 2*c := by
  have hs : u + v = 0 := by rw [sub_eq_zero.mp hr]; exact hl
  have hb : ‖w‖ ≤ c := by
    have hv : ‖v‖ ≤ 1 := (max_le_iff.mp (max_le_iff.mp hu).1).2
    rw [sub_eq_zero.mp hr,norm_smul,norm_inv,Real.norm_of_nonneg hc.le] at hv
    simpa using (inv_mul_le_iff₀ hc).mp hv
  have h (i : Action n) : |W n i ((u,v),w)| ≤ c := by
    rcases i with _ | ⟨b,i⟩
    · simpa [W,Tower.score] using hc.le
    cases b
    · have he : W n (some (false,i)) ((u,v),w) = 0 := congrFun hs i
      simpa [he] using hc.le
    · exact (norm_le_pi_norm w i).trans hb
  intro i j
  linarith [(abs_le.mp (h i)).2,(abs_le.mp (h j)).1]

theorem limiting : Approaches (data n) [side false n, side true n] (W n) := by
  intro ε hε
  let c := ε/2
  let B := half n false + c⁻¹ • half n true
  let D := half n false - c⁻¹ • half n true
  have hr := Reads.signal (s := side true n) (C := channel n) (q := some true) (mem_singleton _)
    D Reads.nil
  have hl := hr.signal (s := side false n) (q := some false) (mem_singleton _) B
  refine ⟨_,hl,?_⟩
  rintro ⟨⟨⟨u,v⟩,w⟩,ht⟩ h
  obtain ⟨h₁,h₂⟩ := (pack_zero _ _ _).mp h
  have hh := near_tie n c (half_pos hε) u v w ht h₁ ((pack_zero _ _ _).mp h₂).1
  rwa [show 2*c = ε by unfold c; ring] at hh

/-- An uninformative first query of width one makes the limiting schedule
attainable as a single fixed protocol with nonattained first risk. -/
theorem uniform_upper : ∃ p : Plan (data n).law (Action n) [tick none,side false n,side true n],
    p.uniform (W n) := (limiting n).clocked none

/-- Neither of these two positive-width slots can double as the precision
request. Thus the limiting condition alone does not characterize calibration. -/
theorem no_clock : ¬ ∃ p : Plan (data n).law (Action n) [side false n,side true n],
    p.uniform (W n) := by
  rintro ⟨p,hp⟩
  have h := uniform_lower (NeZero.pos n) hp
  simp [side] at h
  omega

/-- Same timetable and observation laws. Even a center-attained pointwise
calibrated tree fails; an unrestricted tree is uniformly value calibrated. -/
theorem same_slots :
    (∃ p : Plan (data n).law (Action n) [tick none,side false n,side true n],
      p.uniform (W n) ∧ p.calibrates (target (W n))) ∧
    ¬ ∃ p : Plan (data n).law (Action n) [tick none,side false n,side true n],
      p.attainedOnPath (origin _) ∧ p.calibrates (target (W n)) := by
  obtain ⟨p,hp⟩ := uniform_upper n
  refine ⟨⟨p,hp,hp.calibrates⟩,?_⟩
  rintro ⟨k,hk,hc⟩
  have hh := (hc.resolves hk).erase fun q hq => by rw [show q = none from hq,blank]
  have h := exact_lower hh
  have hn := NeZero.pos n
  simp [side] at h
  omega

/-- Minimum total width over every finite menu, timing and history pattern. -/
theorem totals :
    IsLeast {d | ∃ ss : List (Slot Query), total ss = d ∧
      ∃ p : Plan (data n).law (Action n) ss, p.uniform (W n)} (2*n+1) ∧
    IsLeast {d | ∃ ss : List (Slot Query), total ss = d ∧
      ∃ p : Plan (data n).law (Action n) ss, p.elicits (target (W n))} (3*n) := by
  refine ⟨⟨⟨_,?_,uniform_upper n⟩,?_⟩,⟨⟨_,?_,elicitation_iff.mpr (exact_upper n)⟩,?_⟩⟩
  · simp [tick,side]; omega
  · rintro _ ⟨ss,rfl,p,hp⟩; exact uniform_lower (NeZero.pos n) hp
  · simp [side]; omega
  · rintro _ ⟨ss,rfl,p,hp⟩; exact exact_lower (elicitation_iff.mp ⟨p,hp⟩)

end Sequential.Overlap
