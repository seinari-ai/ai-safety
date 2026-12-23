import Pure.ControlledThree

/-! Exact finite witness length and arbitrarily high sequential detection
cost hold for the same two positive rational controlled machines. -/
namespace Controlled.Sharp
open Machine Coin Real Filter
open scoped Topology
noncomputable section
variable {n m : ℕ} {P : Machine Bool Bool (Fin n)} {Q : Machine Bool Bool (Fin m)} {R : ℚ}


/-- The elementary log bound avoids approximating a very small divergence. -/
private theorem price {ε d : ℝ} (hr : 10 ≤ R)
    (hε : 0 < ε) (he : ε < 1/2)
    (l : (1-2*ε)*log ((1-ε)/ε) ≤ d * info (2/(R : ℝ))) :
    (1-2*ε)*log ((1-ε)/ε) * ((R : ℝ)*(R-2)/8) ≤ d := by
  have r : 10 ≤ (R : ℝ) := by exact_mod_cast hr
  have rp : 0 < (R : ℝ) := by linarith
  have r2 : 0 < (R : ℝ) - 2 := by linarith
  have h : 2/(R : ℝ) < 1 := by rw [div_lt_iff₀ rp]; linarith
  have g : 0 < 1-2/(R : ℝ) := by linarith
  have lpos : 0 < (1-2*ε)*log ((1-ε)/ε) :=
    mul_pos (by linarith) (log_pos ((one_lt_div hε).mpr (by linarith)))
  have ipos : 0 < info (2/(R : ℝ)) :=
    mul_pos (by positivity) (log_pos ((one_lt_div g).mpr (by linarith [show (0 : ℝ) < 2/R by positivity])))
  have dp := pos_of_mul_pos_left (lpos.trans_le l) ipos.le
  have iu : info (2/(R : ℝ)) ≤ 8 / (R * ((R : ℝ)-2)) := by
    refine le_trans (Coin.info_upper (by positivity) h) ?_
    apply le_of_eq; field_simp; ring
  have le := l.trans (mul_le_mul_of_nonneg_left iu dp.le)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at le
  linarith

/-- A uniform lower bound for bounded tests and limits of their truncations. -/
def Cost (P : Machine Bool Bool (Fin n)) (Q : Machine Bool Bool (Fin m)) (R : ℚ) :=
  ∀ (e : ∀ k, Experiment Bool Bool k) (a b d ε : ℝ),
    Tendsto (fun k => P.report (e k)) atTop (𝓝 a) →
    Tendsto (fun k => Q.report (e k)) atTop (𝓝 b) →
    Tendsto (fun k => P.expected (e k)) atTop (𝓝 d) →
    0 < ε → ε < 1/2 → 1-ε ≤ a → b ≤ ε →
    (1-2*ε)*log ((1-ε)/ε) * ((R : ℝ)*(R-2)/8) ≤ d

theorem Close.cost (p : Close P R) (q : Close Q R) (hr : 10 ≤ R) : Cost P Q R := by
  have r : 10 ≤ (R : ℝ) := by exact_mod_cast hr
  have rp : 0 < (R : ℝ) := by linarith
  exact fun e _ _ _ _ pa pb pd hε he ha hb => price hr hε he
    ((p.below q hr).limit_lower (by positivity) (by rw [div_lt_iff₀ rp]; linarith) e pa pb pd hε he.le ha hb)

theorem Close.finite_cost (p : Close P R) (q : Close Q R) (hr : 10 ≤ R)
    {k : ℕ} (e : Experiment Bool Bool k) {ε : ℝ} (hε : 0 < ε) (he : ε < 1/2)
    (ha : 1-ε ≤ P.report e) (hb : Q.report e ≤ ε) :
    (1-2*ε)*log ((1-ε)/ε) * ((R : ℝ)*(R-2)/8) ≤ P.expected e := by
  have r : 10 ≤ (R : ℝ) := by exact_mod_cast hr
  have rp : 0 < (R : ℝ) := by linarith
  exact price hr hε he ((p.below q hr).sample_lower (by positivity)
    (by rw [div_lt_iff₀ rp]; linarith) e hε he.le ha hb)

theorem joint (hn : 0 < n) (hm : 0 < m) (hr : 10 ≤ R) :
    ∃ P : Machine Bool Bool (Fin n), ∃ Q : Machine Bool Bool (Fin m),
      Attains P Q ∧ Close P R ∧ Close Q R ∧
      (∀ k, (∃ e : Experiment Bool Bool k, P.report e ≠ Q.report e) ↔ n+m-1 ≤ k) ∧
      Cost P Q R ∧ Cost Q P R := by
  obtain ⟨P,Q,h,p,q⟩ := optimal hn hm hr
  exact ⟨P,Q,h,p,q,h.adaptive,p.cost q hr,q.cost p hr⟩

#print axioms joint
#print axioms Close.finite_cost
end
end Controlled.Sharp
