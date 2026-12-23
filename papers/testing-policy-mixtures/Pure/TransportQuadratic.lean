import Pure.TransportTV
import Pure.TransportHelly

/-! Turning a simultaneous quadratic error estimate into a categorical audit.
The assumptions below concern a single primitive experiment: its two moment
bounds, the norm of the split residual, and the deterministic expansion. -/
namespace TransportGame.Categorical
open Conflict Finset Real
open scoped Classical
noncomputable section
variable {Ω G D X : Type} [Fintype Ω] [Fintype G] [Fintype D] [Fintype X]

/-- Under pooled splitting write r for the residual norm, A for the sum of
squared projected errors, C for the squared Frobenius cross-error norm.
The two linear terms together are bounded by 2 r √A, the cross term by 2 √C. -/
theorem quadratic_error {Q r A C : ℝ} (a : 0 ≤ A)
    (expansion : |Q-r^2| ≤ 2*r*√A + 2*√C) :
    |Q-r^2| ≤ r^2/2 + (2*A + 2*√C) := by
  nlinarith [sq_nonneg (r-2*√A),sq_sqrt a]

/-- One-draw risk from the pooled second moments. Here z=1/(n√s), L=K+1,
T=ε²/(8D′). The sample condition is 96Lz ≤ T. -/
theorem quadratic_risk {w : Ω → ℝ} (hw : w ∈ stdSimplex ℝ Ω) {A C : Ω → ℝ}
    (a : ∀ o, 0 ≤ A o) (c : ∀ o, 0 ≤ C o) {L z T : ℝ} (hl : 1 ≤ L) (hz : 0 ≤ z)
    (ht : 0 < T) (size : 96*L*z ≤ T)
    (linear : ∑ o, w o * A o ≤ 2*L*z) (cross : ∑ o, w o * C o ≤ L*z^2) :
    prob w (fun o => T < 2*A o + 2*√(C o)) ≤ 1/16 := by
  have s := sum_mul_sq_le_sq_mul_sq univ (fun o => √(w o)) (fun o => √(w o) * √(C o))
  simp only [← mul_assoc,← sq,mul_pow,sq_sqrt (hw.1 _),sq_sqrt (c _),hw.2,one_mul] at s
  have rt : ∑ o, w o * √(C o) ≤ L*z := by
    have ub : L*z^2 ≤ (L*z)^2 := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
    exact le_of_sq_le_sq (s.trans (cross.trans ub)) (mul_nonneg (by linarith) hz)
  apply le_of_mul_le_mul_left _ ht
  unfold prob; rw [mul_sum]
  calc
    _ ≤ ∑ o, w o * (2*A o + 2*√(C o)) := by
      refine sum_le_sum fun o _ => ?_; rw [mul_left_comm]
      apply mul_le_mul_of_nonneg_left _ (hw.1 o); split
      · rename_i h; simpa using h.le
      · rw [mul_zero]; exact add_nonneg (mul_nonneg (by norm_num) (a o)) (by positivity)
    _ = 2 * ∑ o, w o * A o + 2 * ∑ o, w o * √(C o) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
    _ ≤ _ := by linarith

variable (K : G → X → D → ℝ) (y : X → D → ℝ) (ε : ℝ)

def distance (x : X) (p : G → ℝ) := tv (fun a => ∑ g, p g * K g x a) (y x)

def ball (x : X) : Region G where
  carrier := {p | distance K y x p ≤ ε/2}
  closed := by
    apply isClosed_le _ continuous_const; unfold distance tv; fun_prop
  convex := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq,distance,tv] at hp hq ⊢
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    have step (d : D) : |(∑ g, (a*p g + b*q g)*K g x d) - y x d| ≤
        a*|(∑ g, p g*K g x d)-y x d| + b*|(∑ g, q g*K g x d)-y x d| := by
      have e : (∑ g, (a*p g + b*q g)*K g x d) - y x d =
          a*((∑ g, p g*K g x d)-y x d) + b*((∑ g, q g*K g x d)-y x d) := by
        simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum]; linear_combination y x d * hab
      rw [e]; exact (abs_add_le _ _).trans_eq (by rw [abs_mul,abs_mul,abs_of_nonneg ha,abs_of_nonneg hb])
    have h := sum_le_sum (s := univ) (fun d _ => step d)
    rw [sum_add_distrib,← mul_sum,← mul_sum] at h
    nlinarith [mul_le_mul_of_nonneg_left hp ha,mul_le_mul_of_nonneg_left hq hb,congrArg (· * ε) hab]

def passing (Q : Ω → X → ℕ → (G → ℝ) → ℝ) (T : ℝ) (o : Ω) (x : X) (j : ℕ) :=
  {p ∈ stdSimplex ℝ G | Q o x j p ≤ T}

/-- T=ε²/(8D′). The third hypothesis is Cauchy–Schwarz on D′ refined
symbols and TV preservation. A single error bound must cover all weights. -/
theorem quadratic_search [Nonempty G] (he : 0 < ε) {D' T δ : ℝ} (hd : 0 < D')
    (ht : 8*D'*T = ε^2) (w : Ω → ℝ) (hw : w ∈ stdSimplex ℝ Ω)
    (Q : Ω → X → ℕ → (G → ℝ) → ℝ) (r : Ω → X → ℕ → (G → ℝ) → ℝ)
    (zero : ∀ o x j p, (∀ a, ∑ g, p g * K g x a = y x a) → r o x j p = 0)
    (cs : ∀ o x j p, p ∈ stdSimplex ℝ G → 4*(distance K y x p)^2 ≤ D'*(r o x j p)^2)
    (e : Ω → X → ℕ → Prop) (err : ∀ o x j, ¬e o x j → ∀ p ∈ stdSimplex ℝ G,
      |Q o x j p - (r o x j p)^2| ≤ (r o x j p)^2/2 + T)
    {b : ℕ} (d : δ ≤ 1) (size : Fintype.card G * (2*(1/2:ℝ)^b) ≤ δ)
    (risk : ∀ x, weak w (fun o => e o x) (b*(rounds X G+1))) :
    (Fits K y → prob w (fun o => ¬test (passing Q T) b o) ≤ δ) ∧
    (Far K y ε → prob w (test (passing Q T) b) ≤ δ) := by
  let A := fun x => {p ∈ stdSimplex ℝ G | ∀ a, ∑ g, p g * K g x a = y x a}
  have oracle (o x j) (good : ¬e o x j) : A x ⊆ passing Q T o x j ∧
      passing Q T o x j ⊆ (ball K y ε x).carrier := by
    constructor
    · rintro p ⟨hp,eq⟩; refine ⟨hp,?_⟩
      have h := (abs_le.mp (err o x j good p hp)).2; rw [zero o x j p eq] at h; linarith
    · rintro p ⟨hp,pass⟩; change distance K y x p ≤ ε/2
      have h := (abs_le.mp (err o x j good p hp)).1
      have u : (r o x j p)^2 ≤ 4*T := by linarith
      nlinarith [cs o x j p hp,mul_le_mul_of_nonneg_left u hd.le]
  obtain ⟨_,yes,no⟩ := resample w hw (passing Q T) A (ball K y ε) e oracle d size risk
  constructor
  · rintro ⟨p,hp,fit⟩; exact yes ⟨p,hp,fun x => ⟨hp,fit x⟩⟩
  · intro far; apply no; rintro ⟨p,hp,h⟩
    obtain ⟨x,hx⟩ := far p hp
    exact (show ε/2 < ε by linarith).not_ge (hx.trans (h x))

#print axioms quadratic_risk
#print axioms quadratic_search
end
end TransportGame.Categorical
