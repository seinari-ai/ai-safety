import TargetReports.Local
import TargetReports.Radon

/-! # Exact indirect elicitation on all cost steps including breakpoints

A grid point strictly inside a label's mass interval recovers its whole
mass. When there is no strict hit, the corresponding height is zero.
The decoder at zero need not have a positive calibration gap. -/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Targets.Arc
open Gate (Pair left left_bounds)

variable {Y : Type*} [Fintype Y] {e : Y → ℝ} {p : Law Y} {q s τ : ℝ} {z : Pair} {i : Y} {m : ℕ}

def slope (y : ℝ) (z : Pair) := ((z.1-y)/(1+z.2)+1)/2

def readMass (y : ℝ) (z : Pair) : ℝ :=
  if z.2 = 0 then 0 else if |z.1-y| ≤ 1 then -z.2 / bump (slope y z) else 0

theorem Cut.read (c : Cut p e q i s) (he : Probe.Spaced e) (hz : Best (loss e q) p.val z)
    (hl : 0 < s) (hr : s < 1) (a : Y) : readMass (e a) z = if a=i then p.val i else 0 := by
  rw [c.identify he hz hl hr]
  have h := c.near
  have hb : 0 < bump s := mul_pos hl (sub_pos.mpr hr)
  have hht : (site p e i s).2 ≠ 0 := by
    simp only [site,ht,neg_ne_zero]
    exact (mul_pos c.pos hb).ne'
  unfold readMass
  rw [if_neg hht]
  by_cases ha : a=i
  · subst a
    rw [if_pos h,if_pos rfl]
    have hd : 1+ht p i s ≠ 0 := by linarith [c.height.1]
    have hs : slope (e i) (site p e i s) = s := by
      simp only [slope,site,add_sub_cancel_left,mul_div_cancel_right₀ _ hd]; ring
    rw [hs]
    simp only [site,ht,neg_neg,mul_div_cancel_right₀ _ hb.ne']
  rw [if_neg ha,if_neg]
  intro hn
  have hh := abs_sub_le (e a) (site p e i s).1 (e i)
  rw [abs_sub_comm (e a) (site p e i s).1] at hh
  linarith [he a i ha]

theorem under (he : Probe.Spaced e) (hq : 0 < q) (hq' : q ≤ 1)
    (hz : Best (loss e q) p.val z) (a : Y) : readMass (e a) z ≤ p.val a := by
  obtain ⟨i,s,c⟩ := exists_cut p e he hq hq'
  by_cases h : 0 < s ∧ s < 1
  · rw [c.read he hz h.1 h.2]; split
    · next h => exact h ▸ le_rfl
    exact p.property.1 _
  have heq : bump s = 0 := by
    rcases c.unit.1.eq_or_lt with h₀|h₀
    · simp [bump,← h₀]
    simp [bump,c.unit.2.eq_or_lt.resolve_right (fun h₁ => h ⟨h₀,h₁⟩)]
  have ht : z.2 = 0 := by rw [((c.optimal he).2 z hz).1,Cut.ht,heq,mul_zero,neg_zero]
  simpa [readMass,ht] using p.property.1 a

def level (r : Fin m) := ((r.val:ℝ)+1)/(m+1:ℝ)

theorem level_bounds (r : Fin m) : 0 < level r ∧ level r ≤ 1 := by
  have h : (r.val:ℝ) < (m:ℝ) := Nat.cast_lt.mpr r.isLt
  unfold level; exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩

def rows (e : Y → ℝ) (m : ℕ) (r : Fin m) := loss e (level r)

theorem hit (he : Probe.Spaced e) (hp : 1 < (m+1:ℝ)*p.val i) {u : Fin m → Pair}
    (hu : Best (bundle (rows e m)) p.val u) : ∃ r, readMass (e i) (u r) = p.val i := by
  obtain ⟨hl,hr⟩ := left_bounds p e i
  obtain ⟨r,h₁,h₂⟩ := Gate.grid hl hr (le_refl _) hp
  have hd : 0 < (m+1:ℝ) := by positivity
  have ha : left p e i < level r := (lt_div_iff₀ hd).mpr (by linarith)
  have hb : level r < left p e i + p.val i := (div_lt_iff₀ hd).mpr (by linarith)
  obtain ⟨s,c⟩ := mk_cut ha hb.le
  have hs : 0 < s := pos_of_mul_pos_right (show 0 < p.val i * s by linarith [c.total]) c.pos.le
  have hs' : s < 1 := lt_of_mul_lt_mul_left (by linarith [c.total] : p.val i*s < p.val i*1) c.pos.le
  exact ⟨r,by simpa using c.read he (bundle_best hu r) hs hs' i⟩

def scores (e : Y → ℝ) (τ : ℝ) (u : Fin m → Pair) : Option (Fin m × Y) → ℝ
  | none => τ
  | some (r,i) => readMass (e i) (u r)

theorem correct (he : Probe.Spaced e) (hτ : 1 ≤ (m+1:ℝ)*τ) {u : Fin m → Pair}
    (hu : Best (bundle (rows e m)) p.val u) (a : Option (Fin m × Y))
    (ha : a ∈ winners (scores e τ u)) : a.map Prod.snd ∈ Reject.goal τ p := by
  have h : scores e τ u a ≤ Reject.score τ p.val (a.map Prod.snd) := by
    rcases a with _ | ⟨r,i⟩
    · exact le_rfl
    exact under he (level_bounds r).1 (level_bounds r).2 (bundle_best hu r) i
  intro b; apply le_trans _ h
  have hw : τ ≤ scores e τ u a := ha none
  cases b with
  | none => exact hw
  | some i =>
    rcases le_or_gt (p.val i) τ with hi|hi
    · exact hi.trans hw
    obtain ⟨r,hr⟩ := hit he (hτ.trans_lt (mul_lt_mul_of_pos_left hi (by positivity))) hu
    exact hr.symm.trans_le (ha (some (r,i)))

theorem attain (p : Law Y) (he : Probe.Spaced e) : ∃ u, Best (bundle (rows e m)) p.val u := by
  choose i s c using fun r : Fin m => exists_cut p e he (level_bounds r).1 (level_bounds r).2
  refine ⟨fun r => Cut.site p e (i r) (s r),fun v => ?_⟩
  rw [bundle_risk,bundle_risk]
  exact sum_le_sum fun r _ => ((c r).optimal he).1 (v r)

theorem upper (hτ : 1 ≤ (m+1:ℝ)*τ) : ElicitsVia obs (Reject.goal (Y := Y) τ) (Coord (2*m)) := by
  let e := Probe.code (Y := Y)
  let L := bundle (rows e m)
  let hc : ConvexLoss L := bundle_convex fun r => convex e (level r)
  choose ψ _ hψ using fun u : Fin m → Pair => univ.exists_max_image (scores e τ u) univ_nonempty
  let f : Coord (2*m) ≃ₗ[ℝ] (Fin m → Pair) := LinearEquiv.ofFinrankEq _ _ (by
    simp [Pair,finrank_pi_fintype,finrank_prod,mul_comm])
  refine ⟨fun y => L y ∘ f,fun z => (ψ (f z)).map Prod.snd,fun y => ⟨convex_univ,?_⟩,fun p => ?_⟩
  · intro x _ z _ a b ha hb hab
    simp only [Function.comp_apply,map_add,map_smul]
    exact (hc y).2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  obtain ⟨u,hu⟩ := attain (m := m) p (show Probe.Spaced e from Probe.spaced)
  have eq (z) : risk (fun y => L y ∘ f) (obs p) z = risk L p.val (f z) := rfl
  refine ⟨⟨f.symm u,fun v => ?_⟩,fun v hv => correct Probe.spaced hτ (u := f v) ?_ _
    (fun b => hψ (f v) b (mem_univ _))⟩
  · rw [eq,eq,f.apply_symm_apply]; exact hu _
  intro w; simpa only [eq,f.apply_symm_apply] using hv (f.symm w)

/-- Every step is closed at its lower threshold for indirect elicitation.
The converse includes both criteria and allows arbitrary convex domains. -/
theorem exact [Nonempty Y] (hl : (m:ℝ)*τ < 1) (hr : 1 ≤ (m+1:ℝ)*τ) :
    let d := min (Fintype.card Y - 1) (2*m)
    ElicitsVia obs (Reject.goal (Y := Y) τ) (Coord d) ∧
      ∀ k, Via obs (Reject.goal (Y := Y) τ) (Coord k) → d ≤ k := by
  refine ⟨?_,fun k h => by simpa using Reject.staircase_lower hl h⟩
  rcases le_total (Fintype.card Y - 1) (2*m) with hn|hn
  · rw [min_eq_left hn]; exact (Reject.upper τ).elicit
  rw [min_eq_right hn]; exact upper hr

theorem half (hn : 3 ≤ Fintype.card Y) :
    ElicitsVia obs (Reject.goal (Y := Y) (1/2)) (Coord 2) ∧
      ∀ d, Via obs (Reject.goal (Y := Y) (1/2)) (Coord d) → 2 ≤ d := by
  have : Nonempty Y := Fintype.card_pos_iff.mp (by omega)
  have h := exact (Y := Y) (m := 1) (τ := 1/2) (by norm_num) (by norm_num)
  dsimp only at h
  rw [show min (Fintype.card Y - 1) (2*1) = 2 by omega] at h
  exact h

end ConvexReports.Targets.Arc
