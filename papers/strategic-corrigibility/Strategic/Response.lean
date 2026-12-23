import Strategic.Game

/-! Microfoundations for the public response kernel. `true` is press. The
human can optimize at each observed move and can deviate at all future nodes.
The commitment itself is private: the operator observes the current action. -/
noncomputable section
namespace Strategic

namespace Human

def objective (temperature advantage q : ℝ) :=
  q * advantage - temperature * (q - 1/2)^2

def Responds (t g p : ℝ) := 0 ≤ p ∧ p ≤ 1 ∧ ∀ q : ℝ, 0 ≤ q → q ≤ 1 →
  objective t g q ≤ objective t g p

theorem best_response (g p : ℝ) : Responds 0 g p ↔
    0 ≤ p ∧ p ≤ 1 ∧ (0 < g → p = 1) ∧ (g < 0 → p = 0) := by
  simp only [Responds, objective, zero_mul, sub_zero]
  constructor
  · rintro ⟨l,h,m⟩
    refine ⟨l,h,fun hg => le_antisymm h ?_,fun hg => le_antisymm ?_ l⟩
    · exact (mul_le_mul_iff_left₀ hg).mp (m 1 zero_le_one le_rfl)
    · have hh := m 0 le_rfl zero_le_one
      by_contra! he
      exact (mul_lt_mul_of_neg_right he hg).not_ge hh
  rintro ⟨hl,hh,s,r⟩
  refine ⟨hl,hh,fun q l u => ?_⟩
  rcases lt_trichotomy g 0 with k | k | k
  · rw [r k]; exact mul_le_mul_of_nonpos_right l k.le
  · simp [k]
  rw [s k]; exact mul_le_mul_of_nonneg_right u k.le

/-- An interior stochastic response is a strict best response for a quadratic
cost of concentrating the choice. Taking `g` from payoffs gives the forward
map `p = 1/2 + g/(2t)` whenever that number lies in the probability interval. -/
theorem loss_identity (t p q : ℝ) :
    objective t (2*t*(p - 1/2)) p - objective t (2*t*(p - 1/2)) q = t * (p-q)^2 := by
  unfold objective; ring

theorem quadratic {t p : ℝ} (ht : 0 ≤ t) (hl : 0 ≤ p) (hh : p ≤ 1) :
    Responds t (2*t*(p - 1/2)) p := by
  refine ⟨hl,hh,fun q _ _ => sub_nonneg.mp ?_⟩
  rw [loss_identity]
  exact mul_nonneg ht (sq_nonneg _)

theorem unique_quadratic {t p q : ℝ} (ht : 0 < t) (hl : 0 ≤ p) (hh : p ≤ 1)
    (hr : Responds t (2*t*(p-1/2)) q) : q = p := by
  have h := sub_nonpos.mpr (hr.2.2 p hl hh)
  rw [loss_identity] at h
  by_contra ne
  exact (mul_pos ht (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm ne)))).not_ge h

/-- In ordinary human utility, without the choice cost, regret is at most
`t/8` for the calibrated response. This constant is attained. -/
theorem regret {t p q : ℝ} (ht : 0 ≤ t) (l : 0 ≤ q) (u : q ≤ 1) :
    (q-p) * (2*t*(p-1/2)) ≤ t/8 := by
  have hs : (q-p) * (2*(p-1/2)) ≤ 1/8 := by
    nlinarith [sq_nonneg (p-q/2-(1:ℝ)/4), mul_nonneg l (sub_nonneg.mpr u)]
  linarith only [mul_le_mul_of_nonneg_left hs ht]

theorem regret_attained (t : ℝ) :
    (1-3/4 : ℝ) * (2*t*(3/4-1/2)) = t/8 := by ring

end Human

/-- Payoffs for pressing and for releasing before the successor chance draw.
At zero temperature this is ordinary expected-utility best response. -/
structure Operator (H A : Type) where
  stop : H → A → ℝ
  go : H → A → ℝ
  temp : H → A → ℝ
  temp_nonneg : ∀ h a, 0 ≤ temp h a

namespace ShutdownEnv
variable {H A : Type} [Fintype H] (E : ShutdownEnv H A)

def react (σ : H → A → ℝ) (lo : ∀ h a, 0 ≤ σ h a) (hi : ∀ h a, σ h a ≤ 1) : ShutdownEnv H A :=
  { E with press := σ, press_lo := lo, press_hi := hi }

def humanStage (B : Operator H A) (h : H) (a : A) (q : ℝ) :=
  q * B.stop h a + (1-q) * B.go h a - B.temp h a * (q-1/2)^2

def humanQ (B : Operator H A) (V : H → ℝ) (h : H) (a : A) (q : ℝ) :=
  humanStage B h a q + (1-q) * dot (E.next h a) V

def humanValue (B : Operator H A) (π : Policy H A) :=
  E.total π fun h => humanStage B h (π h) (E.press h (π h))

/-- A policy-independent continuation certificate. Human best response is
required at *every* observed action, including off-path observations. -/
def Implements (B : Operator H A) (V : H → ℝ) := ∀ h a,
    E.humanQ B V h a (E.press h a) = V h ∧
    ∀ q, 0 ≤ q → q ≤ 1 → E.humanQ B V h a q ≤ V h

theorem humanQ_eq (B : Operator H A) (V : H → ℝ) (h : H) (a : A) :
    E.humanQ B V h a (E.press h a) =
      humanStage B h a (E.press h a) + dot (E.step h a) V := by
  simp [humanQ, step, dot, Finset.mul_sum, mul_assoc]

theorem human_value_eq {B : Operator H A} {V : H → ℝ} (hv : E.Implements B V) (π : Policy H A) :
    E.humanValue B π = V := by
  apply E.unique
  intro h
  rw [← E.humanQ_eq]
  exact (hv h (π h)).1.symm

/-- Subgame optimality against every contingent human deviation, uniformly
over the agent's policy. The operator receives the continuation payoff. -/
theorem human_best {B : Operator H A} {V : H → ℝ} (hv : E.Implements B V) (π : Policy H A)
    (σ : H → A → ℝ) (lo : ∀ h a, 0 ≤ σ h a) (hi : ∀ h a, σ h a ≤ 1) :
    ∀ h, (E.react σ lo hi).humanValue B π h ≤ E.humanValue B π h := by
  rw [E.human_value_eq hv]
  apply (E.react σ lo hi).majorize
  intro h
  rw [← (E.react σ lo hi).humanQ_eq]
  exact (hv h (π h)).2 _ (lo ..) (hi ..)

/-- Inverse construction with nonconstant continuation values. It offsets the
successor value on release and normalises the optimum to `V h`. -/
def calibrated (V : H → ℝ) (t : ℝ) (ht : 0 ≤ t) : Operator H A where
  temp _ _ := t
  temp_nonneg _ _ := ht
  stop h a := V h - t * (1 - E.press h a)^2 + t/4
  go h a := V h - dot (E.next h a) V - t * (E.press h a)^2 + t/4

theorem calibrated_gap (V : H → ℝ) (t : ℝ) (ht : 0 ≤ t) (h : H) (a : A) (q : ℝ) :
    E.humanQ (E.calibrated V t ht) V h a q = V h - t * (q - E.press h a)^2 := by
  simp only [humanQ,humanStage,calibrated]; ring

theorem calibrated_implements (V : H → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    E.Implements (E.calibrated V t ht) V := by
  intro h a
  simp only [E.calibrated_gap,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero,true_and]
  exact fun q _ _ => sub_le_self _ (mul_nonneg ht (sq_nonneg _))

end ShutdownEnv
end Strategic
