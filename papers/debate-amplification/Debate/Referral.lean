import Debate.Uniform

/-!
# Optimal selective decisions with unequal error budgets

Eliminate even the two-world strategies from the reduction. Each price is
the integral of an optimal terminal decision under unnormalized masses. A
review can be useful *after some transcripts* even when its cost exceeds
the overall error of a forced decision. The recursion captures this effect.
-/
noncomputable section
namespace Debate
open Arena Block Finset
variable {W Q : Type} {G : Arena W} {x y : W} {t u : ℝ}

/-- Pair separation by two nonnegative prices, including unattainable
boundary points. All other worlds have the trivial upper budget one. -/
theorem Pair.priced [Fintype W] (hxy : x ≠ y) : Pair x y G t u ↔
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → ∃ s : Plan G,
      a*risk s x + b*risk s y ≤ a*t + b*u := by
  classical
  constructor
  · rintro ⟨s,hs,ht⟩ a b ha hb
    exact ⟨s,add_le_add (mul_le_mul_of_nonneg_left hs ha) (mul_le_mul_of_nonneg_left ht hb)⟩
  intro h
  let v : Vec W := fun w => if w = x then t else if w = y then u else 1
  have he : G.Meets v := by
    rw [price_iff]
    intro m hm
    obtain ⟨s,hs⟩ := h _ _ (hm x) (hm y)
    apply (value_le m (in_region s)).trans
    rw [← sub_nonpos]; unfold cost; rw [← sum_sub_distrib]
    have hh (w : W) : m w * risk s w - m w * v w ≤
        (if w = x then m w * (risk s w - t) else 0) +
        (if w = y then m w * (risk s w - u) else 0) := by
      by_cases hx : w = x
      · subst w; simp [v,hxy,mul_sub]
      by_cases hy : w = y
      · subst w; simp [v,hx,mul_sub]
      simp only [v,hx,hy,↓reduceIte,mul_one,add_zero]
      exact sub_nonpos.mpr (mul_le_of_le_one_right (hm w) (risk_bounds s w).2)
    apply (sum_le_sum fun w _ => hh w).trans
    rw [sum_add_distrib,sum_ite_eq',sum_ite_eq',if_pos (mem_univ _),if_pos (mem_univ _)]
    linarith
  obtain ⟨s,hs⟩ := (meets_iff _ _).mp he
  exact ⟨s,by simpa [v] using hs x,by simpa [v,hxy.symm] using hs y⟩

/-- Minimum integrated risk with rejection charges c,d, recursively splitting
on each possible comparison answer. -/
def tariff (p c d : ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0,a,b => min (min a b) (a*c+b*d)
  | n+1,a,b => tariff p c d n (a*p) (b*(1-p)) + tariff p c d n (a*(1-p)) (b*p)

/-- Primal and dual witnesses at the same value. -/
def Priced (G : Arena W) (x y : W) (a b r : ℝ) :=
  (∀ s : Plan G, r ≤ a*risk s x+b*risk s y) ∧ ∃ s : Plan G, a*risk s x+b*risk s y = r

namespace Priced
variable {a b c d : ℝ} {K : Arena W}

lemma pay (f : W → Coin) : Priced (.pay f) x y a b (a*(f x).val+b*(f y).val) := by
  exact ⟨fun s => by cases s; exact le_rfl, .done, rfl⟩

lemma pick (hg : Priced G x y a b c) (hk : Priced K x y a b d) :
    Priced (.pick G K) x y a b (min c d) := by
  constructor
  · intro s; cases s with | mix p u v =>
    have h := avg_mono p.2 ((min_le_left c d).trans (hg.1 u)) ((min_le_right c d).trans (hk.1 v))
    rw [avg_same] at h
    exact h.trans_eq (by rw [risk,risk]; unfold avg; ring)
  obtain ⟨u,hu⟩ := hg.2
  obtain ⟨v,hv⟩ := hk.2
  rcases le_total c d with h|h
  · exact ⟨.mix one u v,by simpa [risk,one,avg,min_eq_left h] using hu⟩
  · exact ⟨.mix zero u v,by simpa [risk,zero,avg,min_eq_right h] using hv⟩

lemma bit (I : W → Band) (p q : Coin) (hx : I x = Band.fixed p) (hy : I y = Band.fixed q)
    (hg : Priced G x y (a*p) (b*q) c) (hk : Priced K x y (a*(1-p)) (b*(1-q)) d) :
    Priced (.hear I G K) x y a b (c+d) := by
  have eq (s : Plan G) (t : Plan K) :
      a * risk (.follow (I := I) s t) x + b * risk (.follow (I := I) s t) y =
      (a * p * risk s x + b * q * risk s y) + (a*(1-p)*risk t x + b*(1-q)*risk t y) := by
    simp only [risk,hx,hy,Band.worst,Band.fixed,max_self,avg]; ring
  constructor
  · intro s; cases s with | follow u v => rw [eq]; exact add_le_add (hg.1 u) (hk.1 v)
  obtain ⟨u,hu⟩ := hg.2
  obtain ⟨v,hv⟩ := hk.2
  exact ⟨.follow u v,by rw [eq,hu,hv]⟩

end Priced

namespace Dispute
variable {D : Dispute W Q} {i j : W} {n m : ℕ}

theorem select_price (hx : D.root x = true) (hy : D.root y = false) (r : Coin) (k : W → Coin)
    (n : ℕ) (a b : ℝ) : Priced (repeats (D.referenceLaw r) n (Arena.review D.root k)) x y a b
      (tariff r (k x) (k y) n a b) := by
  induction n generalizing a b with
  | zero =>
    rw [repeats,Arena.review,Arena.decide,tariff]
    rw [min_comm a b]
    refine Priced.pick (Priced.pick ?_ ?_) (Priced.pay _)
    · simpa [hx,hy,zero,one] using (Priced.pay (x := x) (y := y) (a := a) (b := b)
        (fun w => if D.root w then zero else one))
    · simpa [hx,hy,zero,one] using (Priced.pay (x := x) (y := y) (a := a) (b := b)
        (fun w => if D.root w then one else zero))
  | succ n ih =>
    let q : Coin := ⟨1-r.val,sub_nonneg.mpr r.2.2,sub_le_self _ r.2.1⟩
    rw [repeats,tariff]
    exact Priced.bit _ r q (by simp [referenceLaw,hx]) (by simp [referenceLaw,hy,q])
      (ih _ _) (by simpa only [q,sub_sub_cancel] using ih (a*(1-r)) (b*r))

variable [Fintype W]

lemma pair_select (hx : D.root x = true) (hy : D.root y = false) (r : Coin) (k : W → Coin)
    (n : ℕ) : Pair x y (repeats (D.referenceLaw r) n (Arena.review D.root k)) t u ↔
    ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → tariff r (k x) (k y) n a b ≤ a*t+b*u := by
  rw [Pair.priced (by intro e; rw [e,hy] at hx; contradiction)]
  constructor
  · intro h a b ha hb; obtain ⟨s,hs⟩ := h a b ha hb
    exact ((select_price hx hy r k n a b).1 s).trans hs
  · intro h a b ha hb; obtain ⟨s,hs⟩ := (select_price hx hy r k n a b).2
    exact ⟨s,hs.trans_le (h a b ha hb)⟩

/-- Full selective-verdict frontier with arbitrary true/false service budgets
and arbitrary world-dependent referral charges. No strategy quantifier on
the right. Equality is attainable. -/
theorem selective (hi : D.root i = true) (hj : D.root j = false) (hm : 2*bits W+n ≤ m)
    (p : Coin) (k : W → Coin) (v : Vec W) :
    (∃ T, D.Access p n T ∧ T.turns ≤ m ∧ (T.thenPlay (Arena.review D.root k)).Meets v) ↔
      ∀ x y, D.root x = true → D.root y = false → ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
        tariff (D.strength p x y) (k x) (k y) n a b ≤ a*v x+b*v y := by
  rw [reduction hi hj hm]
  exact forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun hx => forall_congr' fun hy =>
    pair_select hx hy _ _ _

end Dispute
end Debate
