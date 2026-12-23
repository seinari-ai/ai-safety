import Universal.Basics
import Mathlib.Topology.Semicontinuity.Basic

/-! # A dense set of colors, each with its own sequence of small sites
The construction does not need number-theoretic properties of dyadic centers. Keep
the amplitudes dyadic and insert each new site sufficiently close to its color's anchor.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Classical
namespace Universal.Sites

abbrev Line := Ioo (0 : ℝ) 1
abbrev UnitSeg := Icc (0 : ℝ) 1

instance : Nonempty Line := ⟨⟨1/2, by constructor <;> norm_num⟩⟩

def anchor (m : ℕ) := denseSeq Line m

def color (i : ℕ) := (Nat.unpair i).1

def dy (n : ℕ) : ℝ := (1/2 : ℝ) ^ n

theorem dy_pos (n : ℕ) : 0 < dy n := by unfold dy; positivity

theorem dy_zero : Tendsto dy atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem dy_le (n : ℕ) : dy n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

theorem dy_step (n : ℕ) : dy (n+1) = dy n / 2 := by unfold dy; rw [pow_succ]; ring

private def Avoid (x a b r : ℝ) : Prop :=
  2 * x < r ∧ 2 * x ≤ |a + 8*x - (b + 8*r)| ∧
  (a = b → 2*r ≤ |a + 8*x - (b + 8*r)|) ∧
  (|a + 8*x - (b + 8*r)| < 2*r → |a + 8*x - (b + 8*r)| + 2*x ≤ 2*r)

private theorem eventually_avoid (a b r : ℝ) (hr : 0 < r) : ∀ᶠ n in atTop, Avoid (dy n) a b r := by
  have small (d : ℝ) (hd : 0 < d) : ∀ᶠ n in atTop, 10 * dy n < d := by
    simpa only [mul_zero] using (dy_zero.const_mul 10).eventually_lt_const (show 10 * 0 < d by simpa)
  have h (t : ℝ) : ∀ᶠ n in atTop, a < t → a + 10 * dy n < t := by
    by_cases ha : a < t
    · filter_upwards [small (t-a) (sub_pos.mpr ha)] with n hn h'
      linarith
    · exact Eventually.of_forall fun _ h' => (ha h').elim
  filter_upwards [small r hr, h (b+8*r), h (b+6*r), h (b+10*r)] with n hn h₁ h₂ h₃
  have hp := dy_pos n
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · rcases lt_or_ge a (b + 8*r) with hlt | hge
    · exact le_trans (by linarith [h₁ hlt] : 2 * dy n ≤ -(a + 8*dy n - (b + 8*r)))
        (neg_le_abs _)
    · exact le_trans (by linarith : 2 * dy n ≤ a + 8*dy n - (b + 8*r)) (le_abs_self _)
  · intro hab
    exact le_trans (by linarith : 2*r ≤ -(a + 8*dy n - (b + 8*r))) (neg_le_abs _)
  · intro ht
    rw [abs_lt] at ht
    have ha : b + 6*r ≤ a := le_of_not_gt fun hlt => by linarith [h₂ hlt]
    have hb : a < b + 10*r := by linarith
    rw [← le_sub_iff_add_le, abs_le]
    constructor <;> linarith [h₃ hb]

private def Good (i : ℕ) (f : ∀ j : ℕ, j < i → ℕ) (n : ℕ) : Prop :=
  i+1 ≤ n ∧ (anchor (color i)).val + 8 * dy n < 1 ∧
  ∀ j (h : j < i), Avoid (dy n) (anchor (color i)).val (anchor (color j)).val (dy (f j h))

private theorem feasible (i : ℕ) (f : ∀ j : ℕ, j < i → ℕ) : ∃ n, Good i f n := by
  have h₁ : ∀ᶠ n in atTop, (anchor (color i)).val + 8 * dy n < 1 := by
    have h : Tendsto (fun n => (anchor (color i)).val + 8 * dy n) atTop (𝓝 (anchor (color i)).val) := by
      simpa only [mul_zero, add_zero] using (dy_zero.const_mul 8).const_add (anchor (color i)).val
    exact h.eventually_lt_const (anchor (color i)).property.2
  have h₂ : ∀ᶠ n in atTop, ∀ j : Fin i,
      Avoid (dy n) (anchor (color i)).val (anchor (color j.val)).val (dy (f j.val j.isLt)) :=
    eventually_all.mpr (fun _ => eventually_avoid _ _ _ (dy_pos _))
  obtain ⟨n, hn, hn', hn''⟩ := ((eventually_ge_atTop (i+1)).and (h₁.and h₂)).exists
  exact ⟨n, hn, hn', fun j hj => hn'' ⟨j,hj⟩⟩

private def step (i : ℕ) (f : ∀ j : ℕ, j < i → ℕ) := (feasible i f).choose

def level : ℕ → ℕ := Nat.strongRec (motive := fun _ => ℕ) step

private theorem good (i : ℕ) : Good i (fun j _ => level j) (level i) := by
  have h : level i = step i (fun j _ => level j) := Nat.strongRec_eq (motive := fun _ => ℕ) step i
  rw [h]
  exact (feasible i _).choose_spec

def e (i : ℕ) := dy (level i)

def c (i : ℕ) := (anchor (color i)).val + 8 * e i

def height (i : ℕ) := e i ^ 3

theorem ep (i : ℕ) : 0 < e i := dy_pos _

theorem el (i : ℕ) : e i ≤ 1/2 := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (show level i ≠ 0 by have := (good i).1; omega)
  unfold e
  rw [hk, dy_step]
  linarith [dy_le k]

theorem es (i : ℕ) : e i ∈ UnitSeg := ⟨(ep i).le, by linarith [el i]⟩

theorem cs (i : ℕ) : c i ∈ Line :=
  ⟨add_pos (anchor (color i)).property.1 (mul_pos (by norm_num) (ep i)), (good i).2.1⟩

theorem hp (i : ℕ) : 0 < height i := pow_pos (ep i) _

theorem hl (i : ℕ) : height i ≤ 1/2 := by
  exact (pow_le_of_le_one (ep i).le (es i).2 (by decide : 3 ≠ 0)).trans (el i)

theorem ez : Tendsto e atTop (𝓝 0) :=
  dy_zero.comp (tendsto_atTop_mono (fun n => (Nat.le_succ n).trans (good n).1) tendsto_id)

theorem hz : Tendsto height atTop (𝓝 0) := by
  unfold height
  simpa using ez.pow 3

theorem site_in_patch {i j : ℕ} (h : i ≠ j) (hij : |c i - c j| < 2 * e j) :
    2 * e i < e j ∧ color i ≠ color j ∧ |c i - c j| + 2 * e i ≤ 2 * e j := by
  rcases lt_or_gt_of_ne h with hlt | hgt
  · rw [abs_sub_comm] at hij
    exact ((good j).2.2 i hlt).2.1.not_gt hij |>.elim
  · have ht := (good i).2.2 j hgt
    exact ⟨ht.1,fun he => (ht.2.2.1 (by rw [he])).not_gt hij,ht.2.2.2 hij⟩

theorem disjoint {i j : ℕ} (hij : color i = color j) {u : ℝ}
    (hi : |u - c i| < 2 * e i) (hj : |u - c j| < 2 * e j) : i = j := by
  have h : ∀ a b, a < b → color a = color b → |u - c a| < 2 * e a → |u - c b| < 2 * e b → False := by
    intro a b hab he ha hb
    have hh : 2*e b < e a := ((good b).2.2 a hab).1
    unfold c at ha hb
    rw [he, abs_lt] at ha
    rw [abs_lt] at hb
    linarith [ep b]
  rcases lt_trichotomy i j with hlt | eq | hgt
  · exact (h i j hlt hij hi hj).elim
  · exact eq
  · exact (h j i hgt hij.symm hj hi).elim

/-- Every relative open patch contains arbitrarily small sites of a *fixed* color. -/
theorem dense_sites (U : Set Line) (ho : IsOpen U) (hn : U.Nonempty) :
    ∃ m, ∀ δ : ℝ, 0 < δ → ∃ i, color i = m ∧ (⟨c i,cs i⟩ : Line) ∈ U ∧ e i < δ := by
  obtain ⟨m,hm⟩ := (denseRange_denseSeq Line).exists_mem_open ho hn
  have hu : ∀ n, color (Nat.pair m n) = m := by simp [color]
  have he : Tendsto (fun n => e (Nat.pair m n)) atTop (𝓝 0) :=
    ez.comp (tendsto_atTop_mono (Nat.right_le_pair m) tendsto_id)
  have hc : Tendsto (fun n => (⟨c (Nat.pair m n),cs _⟩ : Line)) atTop (𝓝 (anchor m)) := by
    rw [tendsto_subtype_rng]
    simp only [c, hu]
    simpa only [mul_zero, add_zero] using (he.const_mul 8).const_add (anchor m).val
  refine ⟨m, fun δ hδ => ?_⟩
  obtain ⟨n,h₁,h₂⟩ := ((hc.eventually (ho.mem_nhds hm)).and (he.eventually_lt_const hδ)).exists
  exact ⟨Nat.pair m n, hu _, h₁, h₂⟩

end Universal.Sites
