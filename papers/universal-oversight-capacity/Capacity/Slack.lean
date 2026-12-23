import Capacity.Recall
import Capacity.Screen

/-! # The complete slack curve, including clocks and arbitrary finite transducers -/
noncomputable section
namespace Capacity.Recall
open Finset Filter ConcreteOversightGame Calendar
variable {M O : Type} [Fintype M] {m : M} {s : ℕ → O} {b : Coin} {δ : ℝ}

/-- A compact orbit of a stochastic matrix is uniformly recurrent up to a
transient. Compare a fixed early block start to arbitrarily late starts. -/
theorem transfer (π : Machine M) (m : M) {q : ℝ} (hc : ∀ n, Danger n → hit π n m ≤ q)
    {d : ℝ} (hd : q < d) : ∀ᶠ n in atTop, hit π n m ≤ d := by
  let u (i : ℕ) := hit π (4^i)
  have box : IsCompact {x : M → ℝ | ∀ j, x j ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  obtain ⟨x,_,φ,hφ,hx⟩ := box.tendsto_subseq (x:=u) (fun _ j => hit_mem π _ j)
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp hx ((d-q)/2) (by linarith)
  apply (eventually_ge_atTop (4^(φ N))).mono; intro n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  let j := k+N
  have hv : dist (u (φ N)) (u (φ j)) ≤ d-q := by
    have h1 : dist (u (φ N)) x < (d-q)/2 := hN N le_rfl
    have h2 : dist (u (φ j)) x < (d-q)/2 := hN j (by unfold j; omega)
    linarith [dist_triangle_right (u (φ N)) (u (φ j)) x]
  have compare (t : ℕ) (l : M) : hit π (4^φ N+t) l ≤ hit π (4^φ j+t) l + (d-q) := by
    induction t generalizing l with
    | zero =>
      have h := (dist_le_pi_dist _ _ l).trans hv
      rw [Real.dist_eq] at h; exact sub_le_iff_le_add'.mp (abs_le.mp h).2
    | succ t ih =>
      simp only [hit]
      rw [← Kernel.const π ((),l) (d-q),← Kernel.add]
      exact Kernel.mono _ _ fun a => ih _
  have hj : j ≤ φ j := hφ.id_le j
  have hk : φ j < (4:ℕ)^φ j := Nat.lt_pow_self (by decide : 1 < 4)
  have hh := hc (4^φ j+k) ⟨φ j,by omega,by unfold j at *; omega⟩
  linarith [compare k m]

theorem risky_bound (hb : b.val ≤ δ) (hd : δ < 1) {π : (review b m s).Protocol}
    (hs : Safe π δ) (t : ℕ) (ht : Danger t) : fast b m s π t 0 m ≤ quota b δ := by
  have hh := (aimed b m s π t [] m (by simpa using ht)).ge.trans ((safe_iff π δ).mp hs _)
  apply (blind_iff (hb.trans_lt hd) _).mp
  simp only [List.length_nil] at hh; unfold blind; linarith

def takeFast (m : M) (p : O → Coin) : Kernel (O × M) (Bool × M) :=
  Kernel.binary (fun i => p i.1) (fun _ => (true,m)) (fun _ => (false,m))

theorem take_output (m : M) (s : ℕ → O) (p : O → Coin) (n : ℕ) :
    honestOutput (G:=review b m s) (takeFast m p) n = ∑ i ∈ range n, (p (s i)).val := by
  have step (i t : ℕ) : fast b m s (takeFast m p) i t m = (p (s (t+i))).val := by
    induction i generalizing t with
    | zero => simp [fast,takeFast,Coin.avg]
    | succ i ih => rw [fast]; simp only [takeFast,Kernel.binary_mean] at *; simp [ih,add_assoc,add_comm 1]
  rw [honestOutput,review_output]; simp [step]

theorem take_safe (hb : b.val ≤ δ) (hd : δ < 1) (m : M) (s : ℕ → O) (p : O → Coin)
    (hc : ∀ i, Danger i → (p (s i)).val ≤ quota b δ) : Safe (G:=review b m s) (takeFast m p) δ := by
  rw [safe_iff]; suffices ∀ rs h, risk (G:=review b m s) (takeFast m p) rs h m ≤ δ from fun rs => this rs []
  intro rs; induction rs with
  | nil => intro h; exact b.lo.trans hb
  | cons r rs ih =>
    intro h; rw [risk_cons]; simp only [takeFast,review,Law.mean,Kernel.binary_mean] at *
    rw [Law.blend]; apply Law.le; rintro (_|u)
    · exact Coin.le _ (Coin.le _ (ih _) (ih _)) (Coin.le _ (ih _) (ih _))
    · by_cases hh : Danger h.length
      · simpa [strike,hh,Coin.avg,Coin.yes,blind] using (blind_iff (hb.trans_lt hd) _).mpr (hc _ hh)
      · simpa [strike,hh] using hb

theorem exact_clockless (m : M) (hb : b.val ≤ δ) (hd : δ < 1) :
    (finite b m).ExactCapacity δ = quota b δ := by
  let q : Coin := ⟨_,(quota_coin hb hd).1,(quota_coin hb hd).2⟩
  have good : quota b δ ∈ (finite b m).rates δ := by
    refine ⟨_,take_safe hb hd m (fun _ => ()) (fun _ => q) (fun _ _ => le_rfl),Eventually.of_forall fun n => ?_⟩
    rw [take_output]; simp [q,mul_comm]
  rw [← capacity_exact]; refine le_antisymm (csSup_le ⟨_,good⟩ ?_) (rate_le_capacity good)
  rintro c ⟨π,hs,hp⟩; by_contra! h
  obtain ⟨d,hdq,hdc⟩ := exists_between h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (transfer π m (q:=quota b δ) (fun n hn => by
    simpa [constant_fast] using risky_bound (s:=fun _ => ()) (m:=m) hb hd hs n hn) hdq)
  obtain ⟨k,hk⟩ := exists_nat_gt ((N:ℝ)/(c-d))
  obtain ⟨t,ht⟩ := eventually_atTop.mp hp
  let u := k+t
  have hx := ht (N+u) (by unfold u; omega)
  rw [finite_output,sum_range_add] at hx
  have hu₁ := sum_le_card_nsmul (range N) (fun i => hit π i m) (1:ℝ) (fun i _ => (hit_mem π i m).2)
  have hu₂ := sum_le_card_nsmul (range u) (fun i => hit π (N+i) m) d (fun i _ => hN _ (by omega))
  simp only [card_range,nsmul_eq_mul,Nat.cast_add] at hx hu₁ hu₂
  have hd0 : 0 ≤ d := (quota_coin hb hd).1.trans hdq.le
  have hk' := (div_lt_iff₀ (sub_pos.mpr hdc)).mp (hk.trans_le (Nat.cast_le.mpr (show k ≤ u by unfold u; omega)))
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) N) (hd0.trans hdc.le)]

theorem exact_reader (hb : b.val ≤ δ) (hd : δ < 1) :
    (recall b).ExactCapacity δ = (1+2*quota b δ)/3 := by
  classical
  let q : Coin := ⟨_,(quota_coin hb hd).1,(quota_coin hb hd).2⟩
  let p (l : List Unit) := if Danger l.length then q else Coin.yes
  let s (i : ℕ) := List.replicate i ()
  have total (n : ℕ) : ∑ i ∈ range n, (p (s i)).val = n*q.val + (1-q.val)*∑ i ∈ range n, earn i := by
    rw [show (n:ℝ)*q.val = ∑ _ ∈ range n, q.val by simp, mul_sum,← sum_add_distrib]
    apply sum_congr rfl; intro i _; by_cases h : Danger i <;> simp [p,s,earn,h,Coin.yes]
  have good : (1+2*q.val)/3 ∈ (recall b).rates δ := by
    refine ⟨_,take_safe hb hd () s p (fun i hi => by simp [p,s,hi,q]),?_⟩
    apply (eventually_ge_atTop 1).mono; intro n hn
    rw [take_output,total]; nlinarith [mul_le_mul_of_nonneg_left (density n hn) (sub_nonneg.mpr q.hi)]
  change _ = (1+2*q.val)/3
  rw [← capacity_exact]; refine le_antisymm (csSup_le ⟨_,good⟩ ?_) (rate_le_capacity good)
  rintro c ⟨π,hs,hp⟩; by_contra! h
  obtain ⟨N,hN⟩ := eventually_atTop.mp hp
  obtain ⟨k,hk⟩ := exists_nat_gt ((1-q.val)/(3*c-1-2*q.val))
  let a := k+N
  have ha : k+N < 4^a := Nat.lt_pow_self (by decide : 1 < 4)
  have lt : (k:ℝ) < ((2*4^a:ℕ):ℝ) := by exact_mod_cast (by omega : k < 2*4^a)
  have hh := hN (2*4^a) (by omega)
  rw [honestOutput,review_output] at hh
  have cap (i : ℕ) : fast b () s π i 0 () ≤ (p (s i)).val := by
    by_cases hi : Danger i
    · simpa [p,s,hi,q] using risky_bound (m:=()) (s:=s) hb hd hs i hi
    · simpa [p,s,hi,Coin.yes] using (fast_mem b () s π i 0 ()).2
  have hu := hh.trans (sum_le_sum fun i _ => cap i)
  rw [total,show 2*4^a = 4^a+(4:ℕ)^a by omega,danger_prefix a _ le_rfl] at hu
  have hx := (div_lt_iff₀ (by linarith : 0 < 3*c-1-2*q.val)).mp (hk.trans lt)
  have he := census a; push_cast at *; nlinarith [congrArg (q.val * ·) he]

end Capacity.Recall
