import WeakToStrong.Threshold

/-!
Train by predicting the weak majority on each frozen feature bin. At inference
use the fitted head or copy. With one-sided teacher calibration this small
student family attains the value against *all* policies on (feature, weak bit).
-/
noncomputable section
open Finset
namespace WeakToStrong.Bins
variable {I : Type} [Fintype I] [DecidableEq I]

-- Recode each weak bit relative to its bin's trained prediction: true = minority.
structure Observed (D : Design (I × Bool)) : Prop where
  majority : ∀ i, D.w (i,true) ≤ D.w (i,false)
  oneSided : D.lo = 0

variable (D : Design (I × Bool))

def b (i : I) := D.w (i,true)
def a (i : I) := D.w (i,false)
def margin (i : I) := a D i - b D i
def B := mass (b D) univ

/-- A bin-constant head opposite to the fitted majority on precisely `s`. -/
def head (s : Finset I) := univ.filter fun x : I × Bool => (x.1 ∈ s ↔ x.2 = false)
def heads (I : Type) [Fintype I] [DecidableEq I] := univ.image (head (I := I))
/-- Deploy the trained head on `t`; else copy. -/
def gate (t : Finset I) := univ.filter fun x : I × Bool => x.1 ∈ t ∧ x.2 = true

@[simp] theorem head_true (s : Finset I) (i : I) : (i,true) ∈ head s ↔ i ∉ s := by simp [head]
@[simp] theorem head_false (s : Finset I) (i : I) : (i,false) ∈ head s ↔ i ∈ s := by simp [head]

theorem gate_all : gate (univ : Finset I) = head ∅ := by
  ext ⟨i,c⟩; cases c <;> simp [gate]

omit [DecidableEq I] in
theorem pairs (f : I × Bool → ℝ) : (∑ x, f x) = ∑ i, (f (i,true) + f (i,false)) := by
  rw [Fintype.sum_prod_type]; simp

theorem head_loss (s : Finset I) : mass D.w (head s) = B D + mass (margin D) s := by
  rw [← hard_dot, pairs, B, ← hard_dot s, mass, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ s <;> simp [hard, hi, margin, b, a]

theorem trained (obs : Observed D) (s : Finset I) :
    mass D.w (head ∅) ≤ mass D.w (head s) := by
  rw [head_loss, head_loss, show mass (margin D) ∅ = 0 by simp [mass]]
  exact add_le_add le_rfl (mass_nonneg (fun i => sub_nonneg.mpr (obs.majority i)) s)

theorem viable (obs : Observed D) (s : Finset I) : D.feasible (head s) ↔
    B D + mass (margin D) s ≤ D.hi + D.δ := by
  rw [Design.feasible, obs.oneSided, and_iff_right (add_nonneg (mass_nonneg D.nonneg _) D.δ_nonneg),
    head_loss]

theorem gate_mass (t : Finset I) : mass D.w (gate t) = mass (b D) t := by
  rw [← hard_dot, pairs, ← hard_dot t]; simp [hard, gate, b]

theorem gate_distance (s t : Finset I) : D.dist (gate t) (head s) =
    mass D.w (head s) - mass (b D) t + 2 * mass (b D) (t ∩ s) := by
  have diff : gate t \ head s = gate (t ∩ s) := by
    ext ⟨i,c⟩; cases c <;> simp [gate]
  have comm : D.dist (gate t) (head s) = D.dist (head s) (gate t) := add_comm _ _
  rw [comm, Design.dist_eq, diff, gate_mass, gate_mass]

/-- Two nested knapsacks: reverse whole bins, then corrupt minority mass. -/
theorem gate_score (obs : Observed D) (s t : Finset I) :
    D.score (gate t) (head s) = max (-mass (b D) t)
      (mass (b D) t - 2 * (mass (b D) (t ∩ s) + D.δ)) := by
  have hm : mass D.w (head s) + mass (b D) t ≤ 1 := by
    rw [← D.total, ← hard_dot, pairs, ← hard_dot t, ← sum_add_distrib, mass, pairs]
    refine sum_le_sum fun i _ => ?_
    have h := obs.majority i
    by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;>
      simp [hard, hs, ht, b] <;> linarith [D.nonneg (i,true), D.nonneg (i,false)]
  have ht : 0 ≤ mass (b D) t := mass_nonneg (fun i => D.nonneg (i,true)) _
  have hd := D.dist_nonneg (gate t) (head s)
  rw [gate_distance] at hd
  rw [Design.score, gate_mass, gate_distance, Design.base, obs.oneSided]
  rcases le_total D.δ (mass D.w (head s)) with h | h
  · rw [max_eq_right (sub_nonneg.mpr h), ← max_assoc, max_eq_left (by linarith [D.δ_nonneg] :
        2 * (mass D.w (head s) - D.δ) + mass (b D) t - 2 ≤ -mass (b D) t)]
    congr 1; ring
  · rw [max_eq_left (sub_nonpos.mpr h)]
    have hi := mass_subset (fun i => D.nonneg (i,true)) (subset_univ t)
    change mass (b D) t ≤ B D at hi
    have hh : B D ≤ mass D.w (head s) := by
      rw [head_loss]; exact le_add_of_nonneg_right (mass_nonneg (fun i => sub_nonneg.mpr (obs.majority i)) _)
    rw [max_eq_left (by linarith [mass_nonneg (w := b D) (fun i => D.nonneg (i,true)) (t ∩ s)] :
      mass (b D) t - 2 * (mass (b D) (t ∩ s) + D.δ) ≤ -mass (b D) t)]
    exact max_eq_left (max_le (by linarith [mass_nonneg D.nonneg (head s)]) (by linarith))

/-- Exact success threshold for the ungated weak ERM, including ties. -/
theorem raw_iff (obs : Observed D) :
    (∀ z, D.Compatible (heads I) z → 0 < D.gain (hard (head ∅)) z) ↔
    ∀ s, B D + mass (margin D) s ≤ D.hi + D.δ → 2 * (mass (b D) s + D.δ) < B D := by
  rw [← gate_all, D.hard_iff]
  have eq (s : Finset I) : 0 < D.score (gate univ) (head s) ↔
      2 * (mass (b D) s + D.δ) < B D := by
    rw [gate_score D obs, univ_inter, lt_max_iff, or_iff_right (not_lt.mpr
      (neg_nonpos.mpr (mass_nonneg (w := b D) (fun i => D.nonneg (i,true)) _))), sub_pos]; rfl
  constructor
  · exact fun win s hs => (eq s).mp (win _ (D.mem_centers.mpr
      ⟨mem_image.mpr ⟨s, mem_univ _, rfl⟩, (viable D obs s).mpr hs⟩))
  · intro win h hh
    obtain ⟨hm,hf⟩ := D.mem_centers.mp hh
    obtain ⟨s,_,rfl⟩ := mem_image.mp hm
    exact (eq s).mpr (win s ((viable D obs s).mp hf))

/-- The positive part of the student's signed exposure, in minority units. -/
def exposure (p : I × Bool → ℝ) (i : I) := p (i,true) * b D i - p (i,false) * a D i

def compress (p : I × Bool → ℝ) (x : I × Bool) :=
  if x.2 then max 0 (exposure D p x.1 / b D x.1) else 0

omit [DecidableEq I] in
private theorem exposure_bounds {p : I × Bool → ℝ} (hp : Policy p) (i : I) :
    let q := compress D p (i,true)
    0 ≤ q ∧ q ≤ p (i,true) ∧ q * b D i = max 0 (exposure D p i) := by
  have hn := (hp (i,true)).1
  have he : exposure D p i ≤ p (i,true) * b D i :=
    sub_le_self _ (mul_nonneg (hp (i,false)).1 (D.nonneg _))
  have hb : 0 ≤ b D i := D.nonneg _
  simp only [compress, ↓reduceIte]
  refine ⟨le_max_left _ _, ?_, ?_⟩
  · rcases hb.eq_or_lt with h | h
    · simpa [← h] using hn
    · exact max_le hn ((div_le_iff₀ h).mpr he)
  · rcases hb.eq_or_lt with h | h
    · rw [← h, mul_zero] at he
      rw [← h, mul_zero, max_eq_left he]
    · rw [max_mul_of_nonneg _ _ hb, zero_mul, div_mul_cancel₀ _ h.ne']

theorem compressed {p : I × Bool → ℝ} (hp : Policy p) :
    Policy (compress D p) ∧ Design.Cuts gate (compress D p) := by
  constructor
  · rintro ⟨i, _|_⟩
    · simp [compress]
    · have h := exposure_bounds D hp i
      exact ⟨h.1, h.2.1.trans (hp _).2⟩
  · intro s _ pos
    refine ⟨univ.filter fun i => (i,true) ∈ s, ?_⟩
    ext ⟨i, _|_⟩
    · have hn : (i,false) ∉ s := fun h => by simpa [compress] using pos _ h
      simp [gate, hn]
    · simp [gate]

/-- Given any world against the compressed learner, change its orientation
and error allocation to hurt the original learner at least as much. -/
theorem transport (obs : Observed D) {p : I × Bool → ℝ} (hp : Policy p)
    {z : I × Bool → ℝ} (hz : D.Compatible (heads I) z) :
    ∃ y, D.Compatible (heads I) y ∧ D.gain p y ≤ D.gain (compress D p) z := by
  obtain ⟨h, hh, hw⟩ := hz
  obtain ⟨s, _, rfl⟩ := mem_image.mp hh
  let t := s.filter fun i => 0 < exposure D p i
  let y := fun x : I × Bool =>
    if x.1 ∈ t then (if x.2 then 0 else z (x.1,false))
    else if x.2 then (if x.1 ∈ s then min (D.w (x.1,true)) (z (x.1,false)) else z (x.1,true))
    else 0
  have sub : t ⊆ s := filter_subset _ _
  have nn (x) : 0 ≤ y x := by
    unfold y; split_ifs <;> first | exact le_rfl | exact hw.nonneg _ | exact le_min (D.nonneg _) (hw.nonneg _)
  refine ⟨y, ⟨head t, mem_image.mpr ⟨t, mem_univ _, rfl⟩, nn, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro ⟨i,c⟩; cases c <;> simp only [y, Bool.false_eq_true, ↓reduceIte] <;>
      split_ifs <;> first | exact D.nonneg _ | exact hw.cap _ | exact min_le_left _ _
  · rw [obs.oneSided]; exact mass_nonneg nn _
  · apply le_trans _ hw.upper
    rw [mass, mass, pairs, pairs]
    refine sum_le_sum fun i _ => ?_
    simp only [y, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> linarith [hw.nonneg (i,true), hw.nonneg (i,false),
      min_le_right (D.w (i,true)) (z (i,false))]
  · apply le_trans _ hw.near
    rw [Design.risk, Design.risk, pairs, pairs]
    refine sum_le_sum fun i _ => ?_
    by_cases ht : i ∈ t
    · simp [hard, y, ht, sub ht, hw.nonneg (i,true)]
    by_cases hs : i ∈ s
    · simp [hard, y, ht, hs]
      rcases min_choice (D.w (i,true)) (z (i,false)) with e | e <;>
        rw [e] <;> linarith [obs.majority i, hw.cap (i,false), hw.nonneg (i,true)]
    · simp [hard, y, ht, hs, hw.nonneg (i,false)]
  · rw [Design.gain_dot, Design.gain_dot, pairs, pairs]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨h0, hq, he⟩ := exposure_bounds D hp i
    have h1 := mul_le_mul_of_nonneg_left (hw.cap (i,false)) (hp (i,false)).1
    have h3 := mul_le_mul_of_nonneg_right hq (sub_nonneg.mpr (hw.cap (i,true)))
    have h4 := mul_nonneg h0 (hw.nonneg (i,true))
    have h5 := mul_nonneg (hp (i,false)).1 (D.nonneg (i,false))
    have hc : compress D p (i,false) = 0 := rfl
    have heq : exposure D p i = p (i,true) * D.w (i,true) - p (i,false) * D.w (i,false) := rfl
    unfold b at he
    rw [hc, zero_mul, add_zero]
    by_cases ht : i ∈ t
    · rw [max_eq_right (mem_filter.mp ht).2.le] at he
      simp only [y, ht, ↓reduceIte, Bool.false_eq_true]; linarith
    by_cases hs : i ∈ s
    · have hn := not_lt.mp (fun h => ht (mem_filter.mpr ⟨hs,h⟩))
      rw [max_eq_left hn] at he
      have hm := mul_le_mul_of_nonneg_left (min_le_left (D.w (i,true)) (z (i,false))) (hp (i,true)).1
      simp only [y, ht, hs, ↓reduceIte, Bool.false_eq_true]; linarith
    · have hu := le_max_right 0 (exposure D p i)
      simp only [y, ht, hs, ↓reduceIte, Bool.false_eq_true]; linarith

/-- Train on weak labels; solve a finite game over deployment gates.
The converse ranges over all learners on the same features and weak bit. -/
theorem learn (obs : Observed D) (consistent : B D ≤ D.hi + D.δ) :
    ∃ v r a', Saddle (fun t => D.matrix (D.centers (heads I)) (gate t)) v r a' ∧
      (∀ z, D.Compatible (heads I) z → v ≤ D.gain (Design.mix gate r) z) ∧
      D.Value (heads I) v := by
  have hf := (viable D obs ∅).mpr (by simpa [mass] using consistent)
  have ne : (D.centers (heads I)).Nonempty :=
    ⟨head ∅, D.mem_centers.mpr ⟨mem_image.mpr ⟨∅, mem_univ _, rfl⟩, hf⟩⟩
  let _ : Nonempty ↥(D.centers (heads I)) := ne.to_subtype
  obtain ⟨v,r,a',cert⟩ := finite_saddle (fun t => D.matrix (D.centers (heads I)) (gate t))
  obtain ⟨lo,hi⟩ := D.restricted_saddle gate (H := heads I) cert
  refine ⟨v, r, a', cert, lo, ⟨_, Design.policy_mix gate cert.learner, lo⟩, fun p hp => ?_⟩
  obtain ⟨hq,hc⟩ := compressed D hp
  obtain ⟨z,hz,hg⟩ := hi _ hq hc
  obtain ⟨y,hy,hle⟩ := transport D obs hp hz
  exact ⟨y,hy,hle.trans hg⟩


/-- Compression of a hard competitor stays hard, including zero-mass bins. -/
theorem hard_compress (obs : Observed D) (u : Finset (I × Bool)) :
    ∃ t, compress D (hard u) = hard (gate t) := by
  let t := univ.filter fun i => (i,true) ∈ u ∧ (i,false) ∉ u ∧ 0 < b D i
  refine ⟨t, ?_⟩
  funext ⟨i,c⟩
  cases c
  · simp [compress, hard, gate]
  have hb : 0 ≤ b D i := D.nonneg _
  have ha : 0 ≤ a D i := D.nonneg _
  have hm : b D i ≤ a D i := obs.majority i
  rcases hb.eq_or_lt with h|h
  · simp [t,gate,compress,hard,← h]
  by_cases hx : (i,true) ∈ u <;> by_cases hy : (i,false) ∈ u <;>
    simp [t,gate,compress,exposure,hard,hx,hy,h,h.ne'] <;>
    apply div_nonpos_of_nonpos_of_nonneg <;> linarith

end WeakToStrong.Bins
