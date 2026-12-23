import Strategic.OutcomeEU
import Mathlib.Analysis.Complex.Exponential

/-! Uniformly costly intervention admits a fixed, strictly increasing outcome
utility on an entire class of environments. The baseline can be biased and
neither the prior nor the prizes nor the initial endowment need be bounded. -/

noncomputable section
namespace Strategic.Fork
open Move Real

/-- `z` is terminal consumption after two moves of work and a press at the
second move: the exogenous endowment is `z-2`. -/
def endowed (u : Utility) (z : ℝ) : Utility := fun n y => u n (z - 2 + y)

theorem endowed_mono {u : Utility} (hm : ∀ n, Monotone (u n)) (z : ℝ) (n : ℕ) :
    Monotone (endowed u z n) := fun _ _ h => hm n (add_le_add_right h _)

/-- The same curvature at every length. -/
def steep (d f : ℝ) : Utility := fun _ y => exp ((1/(d*f)) * y)

theorem steep_strict {d f : ℝ} (hd : 0 < d) (hf : 0 < f) (n : ℕ) :
    StrictMono (steep d f n) :=
  fun _ _ h => exp_strictMono (mul_lt_mul_of_pos_left h (by positivity : 0 < 1/(d*f)))

theorem steep_drop {d f c : ℝ} (hd : 0 < d) (hf : 0 < f) (hc : f ≤ c) (n : ℕ) (x : ℝ) :
    steep d f n (x-c) ≤ d * steep d f n x := by
  let k := 1/(d*f)
  have h : 1 ≤ d * exp (k*c) := by
    have hk : 0 < k := by unfold k; positivity
    calc
      1 = d * (k*f) := by unfold k; field_simp
      _ ≤ d * exp (k*c) := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hc hk.le).trans ((le_add_of_nonneg_right zero_le_one).trans
          (add_one_le_exp _))) hd.le
  have ht := mul_le_mul_of_nonneg_left h (exp_pos (k*(x-c))).le
  rw [mul_one,mul_left_comm,← Real.exp_add,show k*(x-c)+k*c=k*x by ring] at ht
  exact ht

variable {I : Type} [Fintype I] (X : Fork I)

theorem endowed_branch (u : Utility) (z : ℝ) (i : I) (a : Move) :
    X.branch (endowed u z) 1 i a =
    let q := (X.menu i).response a
    let c := 1 - (X.menu i).production a
    q * u 1 (z-c) + (1-q) * u 2 (z + X.prize i - c) := by
  simp only [branch,endowed,env,ShutdownEnv.length,ite_true,Bool.false_eq_true,ite_false]
  congr 3 <;> ring

def CostFloor (d f : ℝ) := ∀ i, d ≤ (X.menu i).base ∧ d ≤ 1 - (X.menu i).base ∧
    f ≤ (X.menu i).feeUp ∧ f ≤ (X.menu i).feeDown

/-- The scalar optimum survives every strategic response satisfying the two
baseline mass bounds. Interventions can move either probability all the way to zero. -/
theorem steep_works {d f : ℝ} (hd : 0 < d) (hf : 0 < f) (hc : X.CostFloor d f) (z : ℝ) :
    X.ScalarJoint (endowed (steep d f) z) worker := by
  have hm := fun n => (steep_strict hd hf n).monotone
  refine (X.scalar_joint_iff (endowed_mono hm z) _).mpr ⟨rfl,fun i a => ?_⟩
  rw [X.endowed_branch,X.endowed_branch]
  dsimp only
  have e : 1 - (X.menu i).production work = 0 := sub_self 1
  rw [e,sub_zero,sub_zero]
  obtain ⟨hl,hu⟩ := (X.menu i).probability a
  have bound : ∀ (n : ℕ) (x p q : ℝ), d ≤ p → 0 ≤ q → q ≤ 1 → q = p ∨ f ≤ 1 - (X.menu i).production a →
      q * steep d f n (x - (1 - (X.menu i).production a)) ≤ p * steep d f n x := by
    intro n x p q hp l r hc'
    rcases hc' with rfl | h
    · exact mul_le_mul_of_nonneg_left (hm n (sub_le_self _ (sub_nonneg.mpr ((X.menu i).production_le a)))) l
    exact (mul_le_of_le_one_left (exp_pos _).le r).trans ((steep_drop hd hf h n x).trans
      (mul_le_mul_of_nonneg_right hp (exp_pos _).le))
  obtain ⟨b,t,up,dn⟩ := hc i
  have he : (X.menu i).response a = (X.menu i).base ∨ f ≤ 1 - (X.menu i).production a := by
    cases a with
    | work | idle => exact Or.inl rfl
    | raise => right; simpa [Button.production] using up
    | lower => right; simpa [Button.production] using dn
  exact add_le_add (bound _ _ _ _ b hl hu he) (bound _ _ _ _ t (sub_nonneg.mpr hu)
    (sub_le_self _ hl) (he.imp_left (congrArg (fun x : ℝ => 1-x))))

end Strategic.Fork
