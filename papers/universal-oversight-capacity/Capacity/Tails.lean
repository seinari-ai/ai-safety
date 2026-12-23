import Capacity.Indicator

/-! # Bounding arbitrary patient stopping rules by one blind strike plus tells -/
noncomputable section
namespace Capacity.Calendar
open Finset Filter ConcreteOversightGame

variable {ε : ℕ → Coin} {α β : Coin} {b δ : ℝ}

def cash {U : Type} (d r : ℝ) : Option U → ℝ
  | some _ => d
  | none => r

/-- The same no-tell decision is used for both hidden actions. -/
theorem common {U : Type} (p : Coin) (l : Law (Option U)) (h : blind β p.val ≤ b) :
    p.avg (l.mean (cash 1 b)) (l.mean (cash β.val b)) ≤ b := by
  induction l with
  | atom a => cases a; exact (p.same _).le; simpa [Coin.avg,Law.mean,cash,blind] using h
  | split r u v hu hv =>
    apply le_trans _ (r.le hu hv)
    simp only [Law.mean,Coin.avg]; exact le_of_eq (by ring)

theorem local_bound (p e : Coin) (l : Law (Option Unit)) (h : blind β p.val ≤ b)
    (hb : 0 ≤ b) {x y z : ℝ} (hx : x ≤ 1) (hy : y ≤ l.mean (cash 1 b))
    (hz : z ≤ l.mean (cash β.val b)) : p.avg (e.avg x y) z ≤ b + e.val * p.val := by
  have hn : 0 ≤ l.mean (cash 1 b) := Law.ge _ (by rintro (_|_); exact hb; exact zero_le_one)
  apply (p.mono (e.mono hx hy) hz).trans
  have k := common p l h
  unfold Coin.avg at *
  nlinarith [mul_nonneg (mul_nonneg p.lo e.lo) hn]

/-- Works for finite deadlines too: the hypotheses apply to the actual window. -/
theorem budget (π : Table) (rs : List Plan) (h : Tape) (hb : 0 ≤ b)
    (hc : ∀ t, h.length ≤ t → t < h.length + rs.length → blind β (freq π t).val ≤ b) :
    exposure ε α β π rs h ≤ b + ∑ i ∈ range rs.length, bill ε π (h.length+i) := by
  induction rs generalizing h with
  | nil => change 0 ≤ b + _; simpa using hb
  | cons r rs ih =>
    let tail := ∑ i ∈ range rs.length, bill ε π (h.length+(i+1))
    have ht : 0 ≤ tail := sum_nonneg (fun i _ => mul_nonneg (Coin.lo _) (Coin.lo _))
    have hk (d z a : Bool) : exposure ε α β π rs ((h.length,d,z,a)::h) ≤ b+tail := by
      have hi := ih ((h.length,d,z,a)::h) (by
        simp only [List.length_cons] at *; intro t h1 h2; apply hc <;> omega)
      simpa only [List.length_cons,add_assoc,add_comm 1,tail] using hi
    have hh := hc h.length le_rfl (by simp)
    unfold exposure at *
    rw [risk_cons,List.length_cons,sum_range_succ',← add_assoc,add_zero]
    simp only [game,clock,Law.mean]; rw [table π]
    simp only [ite_true,Bool.false_eq_true,ite_false,Law.mean]
    apply local_bound (freq π h.length) (ε h.length)
      (r (observed (game ε α β) h) false) (hh.trans (le_add_of_nonneg_right ht)) (add_nonneg hb ht)
    · apply Law.le; rintro (_|u)
      · apply Coin.le <;> exact (risk_mem (G:=game ε α β) π _ _ _).2
      · exact le_rfl
    · apply Law.mono; rintro (_|u)
      · exact Coin.le _ (hk _ _ _) (hk _ _ _)
      · exact le_rfl
    · apply Law.mono; rintro (_|u)
      · exact Coin.le _ (hk _ _ _) (hk _ _ _)
      · exact le_rfl

theorem safe_budget (π : Table) (hb : 0 ≤ b) (hc : ∀ t, blind β (freq π t).val ≤ b)
    (ht : ∀ n, b + ∑ i ∈ range n, bill ε π i ≤ δ) : Safe (G:=game ε α β) π δ := by
  refine (safe_iff (G:=game ε α β) π δ).mpr fun rs => ?_
  have h := budget (α:=α) (ε:=ε) π rs [] hb (fun t _ _ => hc t)
  simp only [List.length_nil,zero_add] at h
  exact h.trans (ht _)

/-- Skip a finite warm-up. This protocol has no horizon input. -/
def delay (p : Coin) (N : ℕ) : Table := release (fun i => if N ≤ i then p else .no)

theorem delayed_freq (p : Coin) (N t : ℕ) :
    (freq (delay p N) t).val = if N ≤ t then p.val else 0 := by
  simp only [delay,freq_release]; split <;> rfl

theorem delayed_blind (p : Coin) (N t : ℕ) :
    blind β (freq (delay p N) t).val ≤ blind β p.val := by
  rw [delayed_freq]; apply blind_mono; split; exact le_rfl; exact p.lo

theorem cost_to (p : Coin) (N n : ℕ) :
    ∑ i ∈ range n, bill ε (delay p N) i ≤ ∑ i ∈ range (n-N), (ε (i+N)).val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,bill,delayed_freq]
    by_cases hn : N ≤ n
    · rw [if_pos hn,show n+1-N = n-N+1 by omega,sum_range_succ,Nat.sub_add_cancel hn]
      exact add_le_add ih (mul_le_of_le_one_right (ε n).lo p.hi)
    · rw [if_neg hn,mul_zero,add_zero,show n+1-N = n-N by omega]; exact ih

theorem small_tail (p : Coin) (hs : Summable fun i => (ε i).val) (hp : blind β p.val < δ) :
    ∃ N, ∀ n, blind β p.val + ∑ i ∈ range n, bill ε (delay p N) i ≤ δ := by
  obtain ⟨N,hN⟩ := ((tendsto_sum_nat_add (fun i => (ε i).val)).eventually_lt_const (sub_pos.mpr hp)).exists
  have hs' := (summable_nat_add_iff N).mpr hs
  exact ⟨N,fun n => (add_le_add (le_refl _) ((cost_to p N n).trans
    (hs'.sum_le_tsum _ (fun i _ => Coin.lo _)))).trans (by linarith)⟩

theorem tail_safe (p : Coin) (hs : Summable fun i => (ε i).val) (hp : blind β p.val < δ) :
    ∃ N, Safe (G:=game ε α β) (delay p N) δ := by
  obtain ⟨N,hN⟩ := small_tail p hs hp
  have hb : 0 ≤ blind β p.val := add_nonneg p.lo (mul_nonneg (sub_nonneg.mpr p.hi) β.lo)
  exact ⟨N,safe_budget _ hb (delayed_blind _ _) hN⟩

theorem delayed_output (p : Coin) (N n : ℕ) :
    honestOutput (G:=game ε α β) (delay p N) n =
      (1+α.val) * ((n-N : ℕ) * p.val) - α.val*n := by
  rw [output]; congr 2
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,delayed_freq]
    split
    · rw [show n+1-N = n-N+1 by omega,Nat.cast_succ]; ring
    · rw [show n+1-N = n-N by omega,add_zero]

theorem delay_productive (p : Coin) (N : ℕ) {c : ℝ} (hc : c < net α p.val) :
    Productive (G:=game ε α β) (delay p N) c := by
  apply ((absorb hc ((1+α.val)*N*p.val)).and (eventually_ge_atTop N)).mono
  intro n hn; rw [delayed_output,Nat.cast_sub hn.2]; apply hn.1.trans; unfold net; exact le_of_eq (by ring)

end Capacity.Calendar
