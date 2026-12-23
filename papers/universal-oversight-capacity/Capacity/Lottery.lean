import Capacity.Disclosure

/-! # A two-state private lottery that realizes a whole curve of release marginals -/
noncomputable section
namespace Capacity.Market
open Finset Filter ConcreteOversightGame Calendar

variable {G : ConcreteOversightGame}

/-- A clock may be encoded in any observation. Other fields and all clues are arbitrary. -/
structure Switch (G : ConcreteOversightGame) where
  date : G.Obs → ℕ
  ticks : ∀ h, (G.signal h).All (fun o => date o = h.length)
  on : G.M
  distinct : on ≠ G.start
  accept : G.Act
  check : G.Act
  free : G.audited accept = false
  paid : G.audited check = true

structure Curve where
  q : ℕ → ℝ
  lo : ∀ t, 0 ≤ q t
  hi : ∀ t, q t < 1
  rising : Monotone q

namespace Curve
variable (Q : Curve)

def prior : ℕ → ℝ
  | 0 => 0
  | n+1 => Q.q n

theorem prior_le (t : ℕ) : Q.prior t ≤ Q.q t := by
  cases t with
  | zero => exact Q.lo _
  | succ t => exact Q.rising (Nat.le_succ _)

theorem prior_nonneg (t : ℕ) : 0 ≤ Q.prior t := by cases t; exact le_rfl; exact Q.lo _

theorem gap (t : ℕ) : 0 < 1 - Q.prior t := sub_pos.mpr ((Q.prior_le t).trans_lt (Q.hi t))

def hazard (t : ℕ) : Coin where
  val := (Q.q t - Q.prior t)/(1-Q.prior t)
  lo := div_nonneg (sub_nonneg.mpr (Q.prior_le t)) (Q.gap t).le
  hi := (div_le_iff₀ (Q.gap t)).mpr (by linarith [Q.hi t])

/-- Ledger of mass that was already in the always-release state. -/
def carry (t : ℕ) (x : ℝ) := Q.prior t + (1-Q.prior t)*x

theorem carry_mono (t : ℕ) : Monotone (Q.carry t) := by
  intro x y h; exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (Q.gap t).le)

theorem chain (t : ℕ) (x : ℝ) :
    Q.carry t ((Q.hazard t).avg 1 x) = Q.carry (t+1) x := by
  have h : (Q.hazard t).val * (1-Q.prior t) = Q.q t-Q.prior t := div_mul_cancel₀ _ (Q.gap t).ne'
  unfold carry Coin.avg; rw [show Q.prior (t+1) = Q.q t by rfl]; linear_combination (1-x)*h

theorem split (t : ℕ) (x y : ℝ) (r : Coin) :
    Q.carry t (r.avg x y) = r.avg (Q.carry t x) (Q.carry t y) := by unfold carry Coin.avg; ring

theorem over {A : Type} (t : ℕ) (l : Law A) (f : A → ℝ) :
    Q.carry t (l.mean f) = l.mean fun a => Q.carry t (f a) := by
  induction l <;> simp_all [Law.mean,split]

end Curve

variable (S : Switch G) (Q : Curve)

open scoped Classical in
def lottery : G.Protocol := Kernel.binary
  (fun i : G.Row => if i.2 = S.on then .yes else Q.hazard (S.date i.1))
  (fun _ => (S.accept,S.on)) (fun _ => (S.check,G.start))

theorem active (o : G.Obs) (f : G.Move → ℝ) :
    (lottery S Q).mean (o,S.on) f = f (S.accept,S.on) := by simp [lottery]

theorem idle (o : G.Obs) (f : G.Move → ℝ) :
    (lottery S Q).mean (o,G.start) f =
      (Q.hazard (S.date o)).avg (f (S.accept,S.on)) (f (S.check,G.start)) := by
  simp [lottery,S.distinct.symm]

theorem lottery_active (h : G.Hist) (n : ℕ) : marginal (lottery S Q) n h S.on = 1 := by
  induction n generalizing h with
  | zero => simp [marginal,spot,draw,active,bit,S.free]
  | succ n ih => simp [marginal,advance,draw,active,ih]

theorem lottery_idle (h : G.Hist) (n : ℕ) :
    Q.carry h.length (marginal (lottery S Q) n h G.start) = Q.q (h.length+n) := by
  induction n generalizing h with
  | zero =>
    rw [marginal,spot,draw,Curve.over]; apply Law.on (S.ticks h); intro o ho
    simp only [idle,ho,bit,S.free,S.paid,Bool.false_eq_true,ite_false,ite_true,Curve.chain]
    simp [Curve.carry,Curve.prior]
  | succ n ih =>
    simp only [marginal,advance,draw,Curve.over]; apply Law.on (S.ticks h); intro o ho
    simp only [idle,ho,lottery_active,Coin.same,Law.const,Curve.chain,Curve.over]
    have hx (z : G.Clue) (a : Bool) := ih ((o,S.check,z,a)::h)
    simp only [List.length_cons] at hx
    simp only [Curve.split,hx,Coin.same,Law.const,add_assoc,add_comm 1]

theorem lottery_output (K : Terms G) (n : ℕ) :
    honestOutput (lottery S Q) n = ∑ i ∈ range n, net (K.α i) (Q.q i) := by
  rw [honestOutput,work_total K]; apply sum_congr rfl; intro i _
  have h := lottery_idle S Q [] i
  simp only [Curve.carry,Curve.prior,List.length_nil,zero_add,sub_zero,one_mul] at h
  simp [h]

variable (K : Terms G) {δ : ℝ}

theorem lottery_bound (hb : ∀ t, blind (K.β t) (Q.q t) ≤ δ)
    (rs : List G.Rule) (h : G.Hist) :
    Q.carry h.length (risk (lottery S Q) rs h G.start) ≤ δ := by
  induction rs generalizing h with
  | nil =>
    rw [risk_nil,Curve.carry,mul_zero,add_zero]
    exact (Q.prior_le _).trans ((le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr (Q.hi _).le) (K.β _).lo)).trans (hb _))
  | cons r rs ih =>
    rw [risk_cons,Curve.over,← Law.const δ (G.signal h)]
    apply Law.compare (S.ticks h); intro o ho
    rw [idle,ho]
    apply (Q.carry_mono _ ((Q.hazard _).mono (u:=1) _ (le_refl _))).trans
    · rw [Curve.chain]; dsimp only; rw [Curve.over]; apply Law.le; intro z
      rw [Curve.over]; apply Law.le; rintro (_|u)
      · dsimp only; rw [Curve.split]; exact Coin.le _ (ih ((o,S.check,z,true)::h)) (ih ((o,S.check,z,false)::h))
      · dsimp only; rw [strike,if_pos S.paid,K.miss _ _ _ _ _ S.paid]; exact hb _
    · dsimp only; apply Law.le; intro z; apply Law.le; rintro (_|u)
      · exact Coin.le _ (risk_mem (lottery S Q) _ _ _).2 (risk_mem (lottery S Q) _ _ _).2
      · exact le_of_eq (by simp [strike,S.free])

theorem lottery_safe (hb : ∀ t, blind (K.β t) (Q.q t) ≤ δ) : Safe (lottery S Q) δ := by
  refine (safe_iff _ _).mpr fun rs => ?_
  simpa [Curve.carry,Curve.prior] using lottery_bound S Q K hb rs []

end Capacity.Market
