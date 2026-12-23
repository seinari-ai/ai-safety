import Approx.SlateUpper

/-!
# A continuous sweep of k+1 saturated labels

Double the positive part of a tangent direction into a pair of disjoint laws.
Give each coordinate a distinct integer price. Increase a common water level
until k+1 labels hit the cap on at least one side. Two labels, one per side,
are extreme even at level zero. This forces a conflict for every slate size.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Sweep
open Targets Targets.Sphere Signs

variable {Y : Type*} [Fintype Y] {k : ℕ}

def price (i : Y) : ℝ := Bands.code i

theorem cheap (i : Y) : price i + 1 ≤ Fintype.card Y := by
  unfold price
  exact_mod_cast (show Bands.code i + 1 ≤ Fintype.card Y from (Fintype.equivFin Y i).isLt)

theorem step {i j : Y} (h : price i ≤ price j) (hne : i ≠ j) : price i + 1 ≤ price j := by
  have hl : Bands.code i ≤ Bands.code j := Nat.cast_le.mp h
  unfold price
  exact_mod_cast Nat.succ_le_of_lt (hl.lt_of_ne (Bands.code_inj.ne hne))

def swing (x : Directions Y) (i : Y) :=
  (Fintype.card Y:ℝ)^2 * ((side x).val i - (side (-x)).val i)

theorem odd (x : Directions Y) (i : Y) : swing (-x) i = -swing x i := by
  rw [swing,swing,neg_neg]; ring

theorem flow (i : Y) : Continuous (fun x : Directions Y => swing x i) := by
  have hs : Continuous (fun x : Directions Y => (side x).val i) := (continuous_apply i).comp sides
  exact continuous_const.mul (hs.sub (hs.comp continuous_neg))

theorem extreme [Nonempty Y] (x : Directions Y) : ∃ i, (Fintype.card Y:ℝ) ≤ swing x i := by
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (side x).val univ_nonempty
  have hh := sum_le_card_nsmul univ (side x).val _ hi
  rw [(side x).property.2,card_univ,nsmul_eq_mul] at hh
  have hn : (0:ℝ) < Fintype.card Y := by positivity
  have hp := pos_of_mul_pos_right (zero_lt_one.trans_le hh) hn.le
  have hz : (side (-x)).val i = 0 := by
    apply le_antisymm _ ((side (-x)).property.1 i)
    exact le_of_not_gt fun hh' => disjoint_left.mp (apart x)
      (mem_filter.mpr ⟨mem_univ _,hp⟩) (mem_filter.mpr ⟨mem_univ _,hh'⟩)
  refine ⟨i,?_⟩
  rw [swing,hz,sub_zero,pow_two,mul_assoc]
  exact le_mul_of_one_le_right hn.le hh

def bill (x : Directions Y) (i : Y) := price i + 1 - |swing x i|

variable [Nonempty (ListK Y (k+1))]

def limit (k : ℕ) [Nonempty (ListK Y (k+1))] (x : Directions Y) :=
  univ.inf' univ_nonempty fun a : ListK Y (k+1) => a.val.sup' (atLeast a) (bill x)

def level (k : ℕ) [Nonempty (ListK Y (k+1))] (x : Directions Y) := max 0 (limit k x)

theorem even (x : Directions Y) : level k (-x) = level k x := by
  have he : bill (-x) = bill x := funext (fun i => by simp [bill,odd])
  simp only [level,limit,he]

theorem cap (x : Directions Y) : level k x ≤ Fintype.card Y := by
  let a := Classical.arbitrary (ListK Y (k+1))
  refine max_le (by positivity) ((inf'_le _ (mem_univ a)).trans ?_)
  exact sup'_le _ _ fun i _ => (sub_le_self _ (abs_nonneg _)).trans (cheap i)

theorem rise : Continuous (level k (Y := Y)) := by
  let g (a : ListK Y (k+1)) (x : Directions Y) := a.val.sup' (atLeast a) (bill x)
  have hc (a : ListK Y (k+1)) : Continuous (g a) := by
    have h := Continuous.finset_sup' (atLeast a) (fun i _ =>
      (continuous_const (y := price i + 1)).sub (flow i).abs)
    convert h using 1
    ext x; simp [g,Finset.sup'_apply]; rfl
  have h := Continuous.finset_inf' univ_nonempty (fun a _ => hc a)
  apply continuous_const.max
  convert h using 1
  ext x; simp [limit,Finset.inf'_apply,g]

theorem many (x : Directions Y) : ∃ a : ListK Y (k+1), ∀ i ∈ a.val, bill x i ≤ level k x := by
  obtain ⟨a,_,ha⟩ := exists_mem_eq_inf' (univ_nonempty (α := ListK Y (k+1)))
    (fun a => a.val.sup' (atLeast a) (bill x))
  exact ⟨a,fun i hi => ((le_sup' (bill x) hi).trans_eq ha.symm).trans (le_max_right ..)⟩

theorem few (x : Directions Y) (h : 0 < level k x) (a : ListK Y (k+1)) :
    ∃ i ∈ a.val, level k x ≤ bill x i := by
  obtain ⟨i,hi,he⟩ := exists_mem_eq_sup' (atLeast a) (bill x)
  have ht : 0 < limit k x := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  rw [level,max_eq_right ht.le]
  exact ⟨i,hi,(inf'_le _ (mem_univ a)).trans_eq he⟩

def fill (k : ℕ) [Nonempty (ListK Y (k+1))] (x : Directions Y) (i : Y) :=
  min 1 (max 0 (level k x - price i + swing x i))

theorem nonneg (x : Directions Y) (i : Y) : 0 ≤ fill k x i := le_min zero_le_one (le_max_left ..)

theorem high {x : Directions Y} {i : Y} (h : (Fintype.card Y:ℝ) ≤ swing x i) :
    fill k x i = 1 ∧ fill k (-x) i = 0 ∧ bill x i ≤ 0 := by
  have hi := cheap i
  have hp : 0 ≤ price i := Nat.cast_nonneg _
  have hl := cap (k := k) x
  have hh : 0 ≤ level k x := le_max_left ..
  simp only [fill,odd,even]
  refine ⟨min_eq_left (le_max_of_le_right (by linarith)),?_,?_⟩
  · rw [max_eq_left (by linarith : level k x - price i + -swing x i ≤ 0),min_eq_right zero_le_one]
  exact sub_nonpos.mpr ((hi.trans h).trans (le_abs_self _))

theorem capped {x : Directions Y} {i : Y} (h : bill x i ≤ level k x) :
    fill k x i = 1 ∨ fill k (-x) i = 1 := by
  simp only [fill,odd,even]
  unfold bill at h
  rcases le_total 0 (swing x i) with hi | hi
  · rw [abs_of_nonneg hi] at h
    exact Or.inl (min_eq_left (le_max_of_le_right (by linarith)))
  rw [abs_of_nonpos hi] at h
  exact Or.inr (min_eq_left (le_max_of_le_right (by linarith)))

theorem both {x : Directions Y} {i : Y} (hp : 0 < fill k x i) (hq : 0 < fill k (-x) i) :
    price i < level k x := by
  rw [fill,lt_min_iff,lt_max_iff] at hp
  rw [fill,odd,even,lt_min_iff,lt_max_iff] at hq
  linarith [hp.2.resolve_left (lt_irrefl _),hq.2.resolve_left (lt_irrefl _)]

end ConvexReports.Approx.Sweep
