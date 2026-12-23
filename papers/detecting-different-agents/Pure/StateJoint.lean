import Pure.StateFamily

/-! For any prescribed expected budget, attain the sharp horizon and
exceed the budget under either hypothesis, on the very same pair. -/
namespace Controlled.State
open Filter Topology Modes Machine Coin Real
noncomputable section
variable {S U : Type} [Fintype S] [Fintype U] {P : Machine Bool Bool S} {Q : Machine Bool Bool U}
  {τ δ ε N : ℝ} {D : ℕ}

def Expensive (P : Machine Bool Bool S) (Q : Machine Bool Bool U) (N ε : ℝ) : Prop :=
  (∀ k (e : Experiment Bool Bool k), 1-ε ≤ P.report e → Q.report e ≤ ε → N < P.expected e) ∧
  ∀ (e : ∀ k, Experiment Bool Bool k) (a b d : ℝ),
    Tendsto (fun k => P.report (e k)) atTop (𝓝 a) →
    Tendsto (fun k => Q.report (e k)) atTop (𝓝 b) →
    Tendsto (fun k => P.expected (e k)) atTop (𝓝 d) → 1-ε ≤ a → b ≤ ε → N < d

theorem Sandwich.cost (g : Sandwich P Q D τ δ) (p : 0 < δ) (he : 0 < ε) (hu : ε < 1/2)
    (price : N * info ((1+δ)*τ) < (1-2*ε)*log ((1-ε)/ε)) : Expensive P Q N ε := by
  have h := mul_pos (show 0 < 1 + δ by linarith) g.positive
  have l : 0 < info ((1+δ)*τ) := mul_pos h (log_pos ((one_lt_div (sub_pos.mpr g.small)).mpr (by linarith)))
  exact ⟨fun _ e a b => lt_of_mul_lt_mul_right (price.trans_le
    (g.forward.sample_lower h g.small e he hu.le a b)) l.le,
    fun e a b d r s t x y => lt_of_mul_lt_mul_right (price.trans_le
      (g.forward.limit_lower h g.small e r s t he hu.le x y)) l.le⟩

theorem joint (n m : ℕ) (hn : 0 < n) (hm : 0 < m) (p : 0 < δ) (q : δ < 1)
    (N : ℝ) (he : 0 < ε) (hu : ε < 1/2) :
    ∃ (S U : Type) (_ : Fintype S) (_ : Fintype U), Fintype.card S = n ∧ Fintype.card U = m ∧
    ∃ (P : Machine Bool Bool S) (Q : Machine Bool Bool U) (τ : ℝ),
      Nonempty (Mixing P) ∧ Nonempty (Mixing Q) ∧ Block P Q (n+m-2) τ ∧
      Sandwich P Q (n+m-2) τ δ ∧ Sandwich Q P (n+m-2) τ δ ∧
      (∀ k, (∃ a : Experiment Bool Bool k, P.report a ≠ Q.report a) ↔ n+m-1 ≤ k) ∧
      Expensive P Q N ε ∧ Expensive Q P N ε := by
  obtain _|d := n
  · omega
  obtain _|e := m
  · omega
  obtain ⟨f⟩ := family d e
  have l := f.tends.const_mul (1+δ)
  rw [mul_zero] at l
  have ratio := (l.const_add 1).div (l.const_sub 1) (by norm_num)
  have inf := (l.mul (ratio.log (by norm_num))).const_mul N
  simp only [zero_mul,mul_zero] at inf
  have pp : 0 < (1-2*ε)*log ((1-ε)/ε) := mul_pos (by linarith) (log_pos ((one_lt_div he).mpr (by linarith)))
  obtain ⟨i,⟨a,b⟩,price⟩ := ((f.both p q).and (inf.eventually_lt_const pp)).exists
  rw [show d+1+(e+1)-2=d+e by omega,show d+1+(e+1)-1=d+e+1 by omega]
  exact ⟨Modes.S d,Modes.S e,inferInstance,inferInstance,by simp [Modes.S],by simp [Modes.S],
    f.P i,f.Q i,f.τ i,⟨f.left i⟩,⟨f.right i⟩,f.first i,a,b,a.adaptive q,
    a.cost p he hu price,b.cost p he hu price⟩

#print axioms joint
#print axioms Sandwich.cost
end
end Controlled.State
