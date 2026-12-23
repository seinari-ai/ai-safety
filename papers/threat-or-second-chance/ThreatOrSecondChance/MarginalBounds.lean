/-!
# Sharp Fréchet–Hoeffding Marginal Bounds, Rounding Sensitivity, and Denominator Check

Proves exact sharp upper and lower bounds on the joint-cue necessity share
`π_syn = P(Y_{1,1} = 1, Y_{1,0} = 0, Y_{0,1} = 0)` given only the three marginal
positive rates `(f, t, o)` from a 2×2 ablation table, together with constructive
8-cell joint distributions attaining both endpoints, the 4-arm extension with
baseline `n`, the rounding-sensitivity bounds (`≤ 0.15` pp lower, `≤ 0.05` pp upper),
and the exact `N = 875` rounding infeasibility of `0.4%`.
-/

namespace ThreatOrSecondChance

/-- Integer-scaled joint distribution on `{0, 1}³` with total mass `D > 0`. -/
structure Joint3 (D : Int) where
  w000 : Int
  w001 : Int
  w010 : Int
  w011 : Int
  w100 : Int
  w101 : Int
  w110 : Int
  w111 : Int
  nn000 : 0 ≤ w000
  nn001 : 0 ≤ w001
  nn010 : 0 ≤ w010
  nn011 : 0 ≤ w011
  nn100 : 0 ≤ w100
  nn101 : 0 ≤ w101
  nn110 : 0 ≤ w110
  nn111 : 0 ≤ w111
  sum_eq : w000 + w001 + w010 + w011 + w100 + w101 + w110 + w111 = D

namespace Joint3

def margF {D : Int} (J : Joint3 D) : Int := J.w100 + J.w101 + J.w110 + J.w111
def margT {D : Int} (J : Joint3 D) : Int := J.w010 + J.w011 + J.w110 + J.w111
def margO {D : Int} (J : Joint3 D) : Int := J.w001 + J.w011 + J.w101 + J.w111

/-- **Theorem B1 (Necessity of Fréchet–Hoeffding Bounds):** Every valid joint distribution
on `{0, 1}³` with total mass `D` and marginals `(f, t, o)` satisfies
`max(0, f - t - o) ≤ w100 ≤ min(f, D - t, D - o)`. -/
theorem synergy_bounds {D : Int} (J : Joint3 D) :
    max 0 (J.margF - J.margT - J.margO) ≤ J.w100 ∧
    J.w100 ≤ min J.margF (min (D - J.margT) (D - J.margO)) := by
  unfold margF margT margO
  have := J.nn000; have := J.nn001; have := J.nn010; have := J.nn011
  have := J.nn100; have := J.nn101; have := J.nn110; have := J.nn111
  have := J.sum_eq
  omega

/-- Constructive joint distribution attaining the exact lower bound `max(0, f - t - o)`. -/
def lowerWitness (D f t o : Int)
    (hf : 0 ≤ f ∧ f ≤ D) (ht : 0 ≤ t ∧ t ≤ D) (ho : 0 ≤ o ∧ o ≤ D) : Joint3 D :=
  let r  := min f (t + o)
  let t1 := min r t
  let o1 := min r o
  let w111 := t1 + o1 - r
  let w110 := r - o1
  let w101 := r - t1
  let w100 := f - r
  let t' := t - t1
  let o' := o - o1
  let w011 := max 0 (t' + o' - (D - f))
  let w010 := t' - w011
  let w001 := o' - w011
  let w000 := (D - f) - t' - o' + w011
  { w000 := w000, w001 := w001, w010 := w010, w011 := w011
    w100 := w100, w101 := w101, w110 := w110, w111 := w111
    nn000 := by omega, nn001 := by omega, nn010 := by omega, nn011 := by omega
    nn100 := by omega, nn101 := by omega, nn110 := by omega, nn111 := by omega
    sum_eq := by omega }

theorem lowerWitness_spec (D f t o : Int)
    (hf : 0 ≤ f ∧ f ≤ D) (ht : 0 ≤ t ∧ t ≤ D) (ho : 0 ≤ o ∧ o ≤ D) :
    let J := lowerWitness D f t o hf ht ho
    J.margF = f ∧ J.margT = t ∧ J.margO = o ∧ J.w100 = max 0 (f - t - o) := by
  dsimp [lowerWitness, margF, margT, margO]
  omega

/-- Constructive joint distribution attaining the exact upper bound `min(f, D - t, D - o)`. -/
def upperWitness (D f t o : Int)
    (hf : 0 ≤ f ∧ f ≤ D) (ht : 0 ≤ t ∧ t ≤ D) (ho : 0 ≤ o ∧ o ≤ D) : Joint3 D :=
  let u := min f (min (D - t) (D - o))
  if h1 : u = f then
    let w011 := max 0 (t + o - (D - f))
    { w000 := (D - f) - t - o + w011, w001 := o - w011, w010 := t - w011, w011 := w011
      w100 := f, w101 := 0, w110 := 0, w111 := 0
      nn000 := by omega, nn001 := by omega, nn010 := by omega, nn011 := by omega
      nn100 := by omega, nn101 := by omega, nn110 := by omega, nn111 := by omega
      sum_eq := by omega }
  else if h2 : u = D - t then
    let f' := f - u
    let w111 := max 0 (f' + o - t)
    { w000 := 0, w001 := 0, w010 := t - f' - o + w111, w011 := o - w111
      w100 := u, w101 := 0, w110 := f' - w111, w111 := w111
      nn000 := by omega, nn001 := by omega, nn010 := by omega, nn011 := by omega
      nn100 := by omega, nn101 := by omega, nn110 := by omega, nn111 := by omega
      sum_eq := by omega }
  else
    let f' := f - u
    let w111 := max 0 (f' + t - o)
    { w000 := 0, w001 := o - f' - t + w111, w010 := 0, w011 := t - w111
      w100 := u, w101 := f' - w111, w110 := 0, w111 := w111
      nn000 := by omega, nn001 := by omega, nn010 := by omega, nn011 := by omega
      nn100 := by omega, nn101 := by omega, nn110 := by omega, nn111 := by omega
      sum_eq := by omega }

theorem upperWitness_spec (D f t o : Int)
    (hf : 0 ≤ f ∧ f ≤ D) (ht : 0 ≤ t ∧ t ≤ D) (ho : 0 ≤ o ∧ o ≤ D) :
    let J := upperWitness D f t o hf ht ho
    J.margF = f ∧ J.margT = t ∧ J.margO = o ∧
    J.w100 = min f (min (D - t) (D - o)) := by
  dsimp [upperWitness, margF, margT, margO]
  split
  · dsimp only; omega
  · split <;> (dsimp only; omega)

end Joint3

/-- **Theorem B2 (Rounding Sensitivity):** If each published percentage `(f_hat, t_hat, o_hat)`
lies within `±ε` of its exact value `(f, t, o)` (with `ε = 0.05` pp for 1-decimal tables),
then the lower bound shifts by at most `3ε` (`0.15` pp) and the upper bound by at most `ε` (`0.05` pp). -/
theorem rounding_sensitivity (D f t o f' t' o' eps : Int)
    (_heps : 0 ≤ eps)
    (hf : f - eps ≤ f' ∧ f' ≤ f + eps)
    (ht : t - eps ≤ t' ∧ t' ≤ t + eps)
    (ho : o - eps ≤ o' ∧ o' ≤ o + eps) :
    (max 0 (f - t - o) - 3 * eps ≤ max 0 (f' - t' - o') ∧
     max 0 (f' - t' - o') ≤ max 0 (f - t - o) + 3 * eps) ∧
    (min f (min (D - t) (D - o)) - eps ≤ min f' (min (D - t') (D - o')) ∧
     min f' (min (D - t') (D - o')) ≤ min f (min (D - t) (D - o)) + eps) := by
  omega

/-- **Theorem B3 (Denominator Infeasibility of `0.4%` at `N = 875`):**
No integer count `k ∈ {0, …, 875}` satisfies `|100 * k / 875 - 0.4| ≤ 0.05`
(scaled by `10 * 875 = 8750`: `|1000 * k - 3500| ≤ 437.5`, i.e., `3062.5 ≤ 1000k ≤ 3937.5`).
Specifically `3/875 ≈ 0.3429% < 0.35%` and `4/875 ≈ 0.4571% > 0.45%`. -/
theorem rate_04_infeasible_at_875 (k : Int) :
    ¬ (35 * 875 ≤ 10000 * k ∧ 10000 * k ≤ 45 * 875) := by
  omega

end ThreatOrSecondChance
