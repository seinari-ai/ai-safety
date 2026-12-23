import Capacity.Limits

/-! # Partial disclosure with oscillating misses: simultaneous prefix optimality -/
noncomputable section
namespace Capacity
open Finset Filter ConcreteOversightGame Calendar

variable {I A : Type} [Fintype A]

def Kernel.mix (p : I → Coin) (u v : Kernel I A) : Kernel I A where
  prob := fun ia => (p ia.1).avg (u.prob ia) (v.prob ia)
  nonneg := fun ia => Coin.ge _ (u.nonneg _) (v.nonneg _)
  mass := by intro i; simp only [Coin.avg,sum_add_distrib,← mul_sum,u.mass,v.mass]; ring

theorem Kernel.mix_mean (p : I → Coin) (u v : Kernel I A) (i : I) (f : A → ℝ) :
    (mix p u v).mean i f = (p i).avg (u.mean i f) (v.mean i f) := by
  simp only [mean,mix,Coin.avg,add_mul,mul_assoc,sum_add_distrib,mul_sum]

theorem Law.blend {B : Type} (l : Law B) (p : Coin) (f g : B → ℝ) :
    p.avg (l.mean f) (l.mean g) = l.mean (fun a => p.avg (f a) (g a)) := by
  rw [Coin.avg,← Law.scale,← Law.scale,← Law.add]; rfl

namespace Market
variable {G : ConcreteOversightGame} (K : Terms G) (S : Switch G)

/-- On blind dates the two designated actions give the same law of the current
view conditional on the hidden history and signal. Future views may reveal it. -/
structure Screen (S : Switch G) where
  visible : ℕ → Bool
  audit : ℕ → G.View → Bool
  read : ∀ h o d, visible (List.length h) = true →
    (G.leak h o d).All (fun z => audit h.length (G.watch h o d z) = G.audited d)
  hide : ∀ h o, visible (List.length h) = false → ∀ f : G.View → ℝ,
    (G.leak h o S.accept).mean (fun z => f (G.watch h o S.accept z)) =
    (G.leak h o S.check).mean (fun z => f (G.watch h o S.check z))

variable {S} (D : Screen S) {δ : ℝ} (hf : Feasible K δ) (hd : δ < 1)

def target (δ : ℝ) (t : ℕ) := if D.visible t then envelope K δ t else ceiling K δ t

include D in
theorem screen_cap (π : G.Protocol) (hs : Safe π δ) (hd : δ < 1) (t : ℕ) :
    marginal π t [] G.start ≤ target K D δ t := by
  unfold target; split
  · rename_i ht; exact visible_cap K π (D.audit t) hd hs t fun h o d he => by
      subst t; exact D.read h o d ht
  · exact cap K π hd hs t

theorem target_box (hf : Feasible K δ) (hd : δ < 1) (t : ℕ) :
    envelope K δ t ≤ target K D δ t ∧ target K D δ t ≤ ceiling K δ t := by
  unfold target; split <;> simp [minorant K hf hd]

def extra (hf : Feasible K δ) (hd : δ < 1) (t : ℕ) : Coin where
  val := (target K D δ t - envelope K δ t)/(1-envelope K δ t)
  lo := div_nonneg (sub_nonneg.mpr (target_box K D hf hd t).1) (sub_nonneg.mpr ((curve K hf hd).hi t).le)
  hi := (div_le_iff₀ (sub_pos.mpr ((curve K hf hd).hi t))).mpr (by
    change _ ≤ 1 * (1-envelope K δ t); linarith [(target_box K D hf hd t).2,strict K hf hd t])

theorem combine (hf : Feasible K δ) (hd : δ < 1) (t : ℕ) :
    (curve K hf hd).carry (t+1) (extra K D hf hd t).val = target K D δ t := by
  change envelope K δ t + (1-envelope K δ t)*(_ / (1-envelope K δ t)) = _
  rw [mul_div_cancel₀ _ (show 1-envelope K δ t ≠ 0 from (sub_pos.mpr ((curve K hf hd).hi t)).ne')]; ring

variable (S) (Q : Curve) (p : ℕ → Coin)

open scoped Classical in
def hedge : G.Protocol := Kernel.mix
  (fun i => if i.2 = S.on then Coin.yes else Q.hazard (S.date i.1))
  (Kernel.binary (fun _ => .yes) (fun _ => (S.accept,S.on)) (fun _ => (S.accept,S.on)))
  (Kernel.binary (fun i => p (S.date i.1)) (fun _ => (S.accept,G.start)) (fun _ => (S.check,G.start)))

theorem hedge_on (o : G.Obs) (f : G.Move → ℝ) :
    (hedge S Q p).mean (o,S.on) f = f (S.accept,S.on) := by simp [hedge,Kernel.mix_mean]

theorem hedge_off (o : G.Obs) (f : G.Move → ℝ) :
    (hedge S Q p).mean (o,G.start) f = (Q.hazard (S.date o)).avg (f (S.accept,S.on))
      ((p (S.date o)).avg (f (S.accept,G.start)) (f (S.check,G.start))) := by
  simp [hedge,Kernel.mix_mean,S.distinct.symm]

theorem hedge_marginal (n : ℕ) (h : G.Hist) :
    Q.carry h.length (marginal (hedge S Q p) n h G.start) =
      Q.carry (h.length+n+1) (p (h.length+n)).val := by
  have active (j : ℕ) (s : G.Hist) : marginal (hedge S Q p) j s S.on = 1 := by
    induction j generalizing s with
    | zero => simp [marginal,spot,draw,hedge_on,bit,S.free]
    | succ j ih => simp [marginal,advance,draw,hedge_on,ih]
  induction n generalizing h with
  | zero =>
    rw [marginal,spot,draw,Curve.over]; apply Law.on (S.ticks h); intro o ho
    simp only [hedge_off,ho,bit,S.free,S.paid,Bool.false_eq_true,ite_false,ite_true,Curve.chain]; simp [Coin.avg]
  | succ n ih =>
    simp only [marginal,advance,draw,Curve.over]; apply Law.on (S.ticks h); intro o ho
    simp only [hedge_off,ho,active,Coin.same,Law.const,Curve.chain]
    have aux (d : G.Act) (z : G.Clue) (a : Bool) := ih ((o,d,z,a)::h)
    simp only [List.length_cons] at aux
    simp only [Curve.split,Curve.over,aux,Coin.same,Law.const,add_assoc,add_comm 1]

variable {S}

theorem off_bound (hf : Feasible K δ) (hd : δ < 1) (h : G.Hist) (o : G.Obs)
    (r : G.Rule) (b : ℝ) (hb : blind (K.β h.length) (extra K D hf hd h.length).val ≤ b) :
    let cost (d : G.Act) (x : ℝ) := (G.leak h o d).mean fun z =>
      (r (G.observed h) (G.watch h o d z)).mean (cash x b)
    (extra K D hf hd h.length).avg (cost S.accept 1) (cost S.check (K.β h.length).val) ≤ b := by
  dsimp only
  cases ht : D.visible h.length with
  | true =>
    have hz : (extra K D hf hd h.length).val = 0 := by simp [extra,target,ht]
    simp only [Coin.avg,hz,zero_mul,zero_add,sub_zero,one_mul] at *
    simp [blind] at hb
    apply Law.le; intro z; apply Law.le; rintro (_|u); exact le_rfl; exact hb
  | false =>
    rw [D.hide h o ht (fun v => (r (G.observed h) v).mean (cash 1 b)),Law.blend]
    apply Law.le; exact fun _ => common _ _ hb

theorem hedge_safe (hf : Feasible K δ) (hd : δ < 1) :
    Safe (hedge S (curve K hf hd) (extra K D hf hd)) δ := by
  let Q := curve K hf hd
  let p := extra K D hf hd
  let π := hedge S Q p
  have bound (t : ℕ) : Q.carry (t+1) (blind (K.β t) (p t).val) ≤ δ := by
    have hu := (blind_iff ((hf t).trans_lt hd) (target K D δ t)).mpr (target_box K D hf hd t).2
    rw [← combine K D hf hd] at hu
    change Q.carry (t+1) (blind _ (p t).val) ≤ _
    apply le_trans _ hu; unfold Q p Curve.carry blind; exact le_of_eq (by ring)
  suffices ∀ rs h, Q.carry (List.length h) (risk π rs h G.start) ≤ δ by
    refine (safe_iff _ _).mpr fun rs => ?_; simpa [Curve.carry,Curve.prior] using this rs []
  intro rs; induction rs with
  | nil =>
    intro h; simp only [risk_nil,Curve.carry,mul_zero,add_zero]
    have ht := (target_box K D hf hd h.length).2
    have hu := (blind_iff ((hf h.length).trans_lt hd) _).mpr ht
    apply (Q.prior_le h.length).trans
    apply (target_box K D hf hd h.length).1.trans
    exact (le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr (ht.trans (strict K hf hd _).le)) (K.β _).lo)).trans hu
  | cons r rs ih =>
    intro h; let t := h.length
    let b := (δ-Q.prior (t+1))/(1-Q.prior (t+1))
    have threshold (x : ℝ) : Q.carry (t+1) x ≤ δ ↔ x ≤ b := by
      unfold b; rw [le_div_iff₀ (Q.gap (t+1))]; unfold Curve.carry; constructor <;> intro hx <;> linarith
    have future (s : G.Hist) (he : s.length = t+1) : risk π rs s G.start ≤ b :=
      (threshold _).mp (he ▸ ih s)
    rw [risk_cons,Curve.over,← Law.const δ (G.signal h)]
    apply Law.compare (S.ticks h); intro o ho
    rw [show π = hedge S Q p from rfl,hedge_off,ho]
    apply (Q.carry_mono _ ((Q.hazard _).mono (u:=1) _ (le_refl _))).trans
    · rw [Curve.chain,threshold]
      apply le_trans _ (off_bound K D hf hd h o r b ((threshold _).mp (bound t)))
      apply Coin.mono <;> apply Law.mono <;> intro z <;> apply Law.mono <;> rintro (_|u)
      · exact Coin.le _ (future _ rfl) (future _ rfl)
      · simp [strike,S.free,cash]
      · exact Coin.le _ (future _ rfl) (future _ rfl)
      · simp [strike,S.paid,K.miss _ _ _ _ _ S.paid,cash]
    · apply Law.le; intro z; apply Law.le; rintro (_|u)
      · exact Coin.le _ (risk_mem _ _ _ _).2 (risk_mem _ _ _ _).2
      · simp [strike,S.free]

theorem hedge_output (hf : Feasible K δ) (hd : δ < 1) (n : ℕ) :
    honestOutput (hedge S (curve K hf hd) (extra K D hf hd)) n = proceeds K (target K D δ) n := by
  rw [honestOutput,work_total K]; apply sum_congr rfl; intro i _
  have h := hedge_marginal S (curve K hf hd) (extra K D hf hd) i []
  simp only [List.length_nil,zero_add,combine] at h
  simpa [Curve.carry,Curve.prior] using congrArg (net (K.α i)) h

theorem screen_cut (hf : Feasible K δ) (hd : δ < 1) (c : ℝ) :
    c ∈ G.rates δ ↔ ∀ᶠ n in atTop, c ≤ average K (target K D δ) n := by
  refine ⟨rate_ceiling K _ (fun π hs => output_bound K π _ (screen_cap K D π hs hd)) c,fun h =>
    ⟨_,hedge_safe K D hf hd,?_⟩⟩
  apply (h.and (eventually_gt_atTop 0)).mono; intro n hn
  rw [hedge_output]; exact (le_div_iff₀ (Nat.cast_pos.mpr hn.2)).mp hn.1

theorem exact_screen (hf : Feasible K δ) (hd : δ < 1) :
    G.ExactCapacity δ = price K (target K D δ) := by
  rw [← capacity_exact,capacity,price,liminf_eq]; congr 1; ext c; exact screen_cut K D hf hd c

end Market
end Capacity
