import Pure.StateLift
import Pure.StateReturn
import Mathlib.Tactic.GCongr

/-! The same small rational parameter works for all entries. The transition
minorizes a fresh stationary draw with probability one half. -/
namespace Controlled.State
open Matrix Sharp Finset Machine
noncomputable section

structure Mixing {S : Type} [Fintype S] (P : Machine Bool Bool S) where
  T : Matrix S S ℚ
  bias : S → ℚ
  init : ∀ i, 0 < P.initial i ∧ ∃ q : ℚ, P.initial i = q
  lower : ∀ i j, P.initial j / 2 ≤ T i j
  total : ∀ i, ∑ j, T i j = 1
  fixed : ∀ j, ∑ i, P.initial i * T i j = P.initial j
  interior : ∀ i, 2/5 ≤ bias i ∧ bias i ≤ 3/5
  factor : ∀ x y i j, P.edge x y i j = (if x = y then (bias i : ℝ) else 1 - bias i) * T i j

namespace Modes
variable {d : ℕ} (a : Modes d) {t : ℚ}

def Good (t : ℚ) := (∀ i j, a.mass j / 2 ≤ a.T t i j) ∧ t*(1+a.z) ≤ 1/10

theorem small : ∃ h : ℚ, 0 < h ∧ ∀ t : ℚ, 0 < t → t ≤ h → a.Good t := by
  let f (p : S d × S d) := (a.mass p.2 / 2) / (1 + |a.B p.1 p.2|)
  obtain ⟨p,_,le⟩ := exists_min_image univ f univ_nonempty
  have fp (q) : 0 < f q := by unfold f; have := a.pos_mass q.2; positivity
  have := a.nn
  refine ⟨min (f p) ((1/10)/(1+a.z)),lt_min (fp _) (by positivity),fun t ht b => ⟨?_,?_⟩⟩
  · intro i j
    have g := (le_div_iff₀ (by positivity : (0:ℚ) < 1 + |a.B i j|)).mp
      ((le_min_iff.mp b).1.trans (le (i,j) (mem_univ _)))
    simp only [T,of_apply]
    linarith [mul_le_mul_of_nonneg_left (neg_le_abs (a.B i j)) ht.le]
  · exact (le_div_iff₀ (by positivity)).mp (le_min_iff.mp b).2

def prob (t : ℚ) (i : S d) : ℚ := 1/2 + t * marker d a.z i

theorem range (ht : 0 < t) (g : a.Good t) (i) : 2/5 ≤ a.prob t i ∧ a.prob t i ≤ 3/5 := by
  have := a.nn
  cases i <;> simp only [prob,marker] <;> constructor <;> nlinarith [g.2]

def tr (t : ℚ) := (a.T t).map (fun q => (q : ℝ))

theorem tsum (t : ℚ) (i) : ∑ j, a.T t i j = 1 := by
  simpa only [mulVec,dotProduct_one,Pi.one_apply] using congrFun (a.ones t) i

theorem fixed (t : ℚ) (j) : ∑ i, (a.mass i : ℝ) * a.tr t i j = a.mass j := by
  have h := a.stationary t (Pi.single j 1)
  rw [mulVec_single_one,dotProduct_single,mul_one] at h
  simpa [dotProduct,tr,Matrix.col] using congrArg (fun q : ℚ => (q : ℝ)) h

def machine (ht : 0 < t) (g : a.Good t) : Machine Bool Bool (S d) where
  initial i := a.mass i
  initial_nn i := by exact_mod_cast (a.pos_mass i).le
  initial_sum := by rw [← Rat.cast_sum,a.total]; simp
  edge x y := Matrix.of fun i j => (if x=y then (a.prob t i : ℝ) else 1-a.prob t i) * a.tr t i j
  edge_nn x y i j := by
    have b : 0 ≤ a.tr t i j := by
      have p := a.pos_mass j
      change 0 ≤ (a.T t i j : ℝ)
      exact_mod_cast (show 0 ≤ a.T t i j from le_trans (by positivity) (g.1 i j))
    obtain ⟨u,v⟩ := a.range ht g i
    apply mul_nonneg _ b
    split
    · exact_mod_cast (show 0 ≤ a.prob t i by linarith)
    · exact sub_nonneg.mpr (by exact_mod_cast (show a.prob t i ≤ 1 by linarith))
  edge_sum x i := by
    rw [sum_comm]
    have s : ∑ j, a.tr t i j = 1 := by simp only [tr,map_apply,← Rat.cast_sum,a.tsum,Rat.cast_one]
    refine Eq.trans (sum_congr rfl fun j _ => ?_) s
    cases x <;> simp <;> ring

def mixing (ht : 0 < t) (g : a.Good t) : Mixing (a.machine ht g) where
  T := a.T t
  bias := a.prob t
  init i := ⟨by change 0 < (a.mass i : ℝ); exact_mod_cast a.pos_mass i,_,rfl⟩
  lower i j := by change (a.mass j : ℝ)/2 ≤ _; exact_mod_cast g.1 i j
  total := a.tsum t
  fixed := a.fixed t
  interior := a.range ht g
  factor _ _ _ _ := rfl

def marked (ht : 0 < t) (g : a.Good t) : Marked (a.machine ht g) t where
  T := a.tr t
  atMark := none
  b i := (marker d a.z i : ℝ)
  ones := by ext i; rw [mulVec,dotProduct_one]; simp only [tr,map_apply,← Rat.cast_sum,a.tsum,Rat.cast_one,Pi.one_apply]
  mean x := by
    rw [dotProduct_mulVec]
    have e : (a.machine ht g).initial ᵥ* a.tr t = (a.machine ht g).initial := funext (a.fixed t)
    rw [e]
  norm := by
    rw [dotProduct,Fintype.sum_option]
    have : 0 < 1 + (a.z : ℝ) := by
      have : 0 ≤ (a.z : ℝ) := by exact_mod_cast a.nn
      linarith
    simp [machine,mass,marker,inv_mul_cancel₀ this.ne']
  split x v := by
    ext i
    change (fun j => (if x.1=x.2 then (a.prob t i : ℝ) else 1-a.prob t i) * a.tr t i j) ⬝ᵥ v = _
    simp only [dotProduct,mul_assoc,← mul_sum,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mulVec,sign,prob,
      Rat.cast_add,Rat.cast_div,Rat.cast_mul,Rat.cast_one,Rat.cast_ofNat]
    cases i <;> simp only [marker,Rat.cast_zero] <;> split <;> ring

theorem lag_eq (ht : 0 < t) (g : a.Good t) (k : ℕ) :
    (a.marked ht g).lag k = 1 + (t : ℝ)^k * a.lag k := by
  have e (j : ℕ) : ((a.tr t).mulVecLin ^ j) (fun i => (marker d a.z i : ℝ)) =
      fun i => (((a.T t ^ j) *ᵥ marker d a.z) i : ℝ) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',pow_succ',Module.End.mul_apply,ih,← mulVec_mulVec]
      ext; simp [tr,mulVec,dotProduct]
  simp only [Marked.lag,marked,e,a.returns,Rat.cast_add,Rat.cast_one,Rat.cast_mul,Rat.cast_pow]

#print axioms lag_eq
#print axioms mixing
end Modes
end
end Controlled.State
