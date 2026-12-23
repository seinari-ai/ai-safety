import Pure.StateCompare

/-! Exact coin comparisons, one per response, with arbitrarily small
relative slack against the first-block gap. -/
namespace Controlled.State
open Sharp Filter Topology Modes Machine Coin
noncomputable section
variable {S U : Type} [Fintype S] [Fintype U] {P : Machine Bool Bool S} {Q : Machine Bool Bool U}
  {D : ℕ} {τ δ : ℝ}

structure Sandwich (P : Machine Bool Bool S) (Q : Machine Bool Bool U) (D : ℕ) (τ δ : ℝ) : Prop where
  positive : 0 < τ
  small : (1+δ)*τ < 1
  match_before : ∀ w : Word, w.length ≤ D → P.law w = Q.law w
  gap : ∀ w : Word, D ≤ w.length → ∀ x,
    (1-δ)*τ ≤ |P.chance w x - Q.chance w x| ∧ |P.chance w x - Q.chance w x| ≤ (1+δ)*τ
  forward : P.Below Q ((1+δ)*τ)
  reverse : ∀ w : Word, D ≤ w.length → P.Extracts Q w (high ((1-δ)*τ)) (low ((1-δ)*τ))

private theorem coin_pair {p q : ℝ} (hp : |p-1/2| < δ/8) (hq : |q-1/2| < δ/8)
    (hτ : 0 < τ) (hδ : 0 < δ) (hd : δ < 1) (g : |(|p-q|/τ-1)| < δ/8) :
    (1-δ)*τ ≤ |p-q| ∧ |p-q| ≤ (1+δ)*τ ∧ Channel ((1+δ)*τ) p q ∧
    ∃ x y, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧ mix p x y = high ((1-δ)*τ) ∧ mix q x y = low ((1-δ)*τ) := by
  obtain ⟨a,b⟩ := abs_lt.mp hp
  obtain ⟨c,d⟩ := abs_lt.mp hq
  obtain ⟨u,v⟩ := abs_lt.mp g
  have lo := (lt_div_iff₀ hτ).mp (show 1-δ/8 < |p-q|/τ by linarith)
  have hi := (div_lt_iff₀ hτ).mp (show |p-q|/τ < 1+δ/8 by linarith)
  have L := mul_pos (show 0 < 1-δ by linarith) hτ
  have H := mul_pos (show 0 < 1+δ by linarith) hτ
  have g1 : (1-δ)*τ ≤ |p-q| := le_trans (mul_le_mul_of_nonneg_right (by linarith) hτ.le) lo.le
  refine ⟨g1,hi.le.trans (mul_le_mul_of_nonneg_right (by linarith) hτ.le),(channel_iff H).mpr ⟨?_,?_⟩,
    extract (sub_ne_zero.mp (abs_pos.mp (L.trans_le g1))) L.le (by linarith) (by linarith) ?_ ?_⟩
  · apply hi.le.trans; rw [mul_right_comm]; apply mul_le_mul_of_nonneg_right _ hτ.le
    nlinarith [mul_nonneg hδ.le (show 0 ≤ p+q-(1-δ/4) by linarith)]
  · apply hi.le.trans; rw [mul_right_comm]; apply mul_le_mul_of_nonneg_right _ hτ.le
    nlinarith [mul_nonneg hδ.le (show 0 ≤ 2-p-q-(1-δ/4) by linarith)]
  · apply le_trans _ lo.le; rw [mul_right_comm]; apply mul_le_mul_of_nonneg_right _ hτ.le
    nlinarith [mul_nonneg (show 0 ≤ 1-δ by linarith) (show 0 ≤ 1+δ/4-(p+q) by linarith)]
  · apply le_trans _ lo.le; rw [mul_right_comm]; apply mul_le_mul_of_nonneg_right _ hτ.le
    nlinarith [mul_nonneg (show 0 ≤ 1-δ by linarith) (show 0 ≤ 1+δ/4-(2-p-q) by linarith)]

theorem compare (pt : 0 < τ) (sm : (1+δ)*τ < 1) (hδ : 0 < δ) (hd : δ < 1)
    (p : ∀ w, 0 < P.law w) (q : ∀ w, 0 < Q.law w)
    (m : ∀ w : Word, w.length ≤ D → P.law w = Q.law w)
    (f : ∀ w x, |P.chance w x-1/2| < δ/8) (g : ∀ w x, |Q.chance w x-1/2| < δ/8)
    (e : ∀ w : Word, D ≤ w.length → ∀ x, |(|P.chance w x - Q.chance w x| / τ - 1)| < δ/8) :
    Sandwich P Q D τ δ := by
  have z (w) (h : D ≤ List.length w) x := coin_pair (f w x) (g w x) pt hδ hd (e w h x)
  refine ⟨pt,sm,m,fun w h x => ⟨(z w h x).1,(z w h x).2.1⟩,⟨p,q,?_⟩,?_⟩
  · intro w x
    by_cases h : D ≤ w.length
    · exact (z w h x).2.2.1
    have a := abs_lt.mp (g w x)
    have eq : P.chance w x = Q.chance w x := by unfold Machine.chance; rw [m _ (by simp; omega),m _ (by omega)]
    rw [eq,channel_iff (by positivity),sub_self,abs_zero]
    exact ⟨mul_nonneg (by positivity) (by linarith),mul_nonneg (by positivity) (by linarith)⟩
  · intro w h v hv; exact ⟨false,(z v (h.trans hv.length_le) false).2.2.2⟩

theorem Sandwich.adaptive (z : Sandwich P Q D τ δ) (hd : δ < 1) (k : ℕ) :
    (∃ a : Experiment Bool Bool k, P.report a ≠ Q.report a) ↔ D+1 ≤ k := by
  rw [adaptive_iff]
  constructor
  · rintro ⟨w,hw,ne⟩; by_contra h; exact ne (z.match_before w (by omega))
  · intro h
    let w : Word := List.replicate D (false,false)
    have len : w.length = D := by simp [w]
    have diff := (mul_pos (sub_pos.mpr hd) z.positive).trans_le (z.gap w len.ge false).1
    refine ⟨w++[(false,true)],by simp [len,h],fun eq => ?_⟩
    rw [Machine.chance,Machine.chance,z.match_before w len.le,eq,sub_self,abs_zero] at diff
    exact lt_irrefl _ diff

variable {I : Type} {l : Filter I} {scale : I → ℚ} {d e : ℕ} {a : Modes d} {b : Modes e}

theorem sandwich (ht : Tendsto (fun i => (scale i : ℝ)) l (𝓝 0))
    (A : ∀ i, a.Run (scale i)) (B : ∀ i, b.Run (scale i))
    (same : ∀ j, 0 < j → j < D → a.lag j = b.lag j)
    (g : |a.lag D - b.lag D| = (D.factorial:ℚ)) (hD : 0 < D) (p : 0 < δ) (u : δ < 1) :
    ∀ᶠ i in l, Sandwich (A i).P (B i).P D (tv D (scale i)) δ := by
  have f := ((ht.pow (D+2)).const_mul (2*(D.factorial:ℝ))).const_mul (1+δ)
  simp only [zero_pow (show D+2 ≠ 0 by omega),mul_zero] at f
  have h : 0 < δ/8 := by positivity
  filter_upwards [fair_all ht A h,fair_all ht B h,relative ht A B same g hD h,
    f.eventually_lt_const (by norm_num : (0:ℝ) < 1)] with i fa fb r sm
  exact compare (tv_pos _ (A i).ht) sm p u (A i).pos (B i).pos (short _ _ same) fa fb r

#print axioms sandwich
#print axioms Sandwich.adaptive
end
end Controlled.State
