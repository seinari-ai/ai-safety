import Pure.StateCoins

/-! Families of stationary machines attaining the sharp comparison at
arbitrarily small scales, including the two singleton chains. -/
namespace Controlled.State
open Sharp Filter Topology Modes Machine Coin
noncomputable section

def Block {S U : Type} [Fintype S] [Fintype U] (P : Machine Bool Bool S) (Q : Machine Bool Bool U)
    (D : ℕ) (τ : ℝ) := ∀ w : Word, w.length = D+1 → |P.law w - Q.law w| = (1/2:ℝ)^D * τ

variable {d e D : ℕ} {a : Modes d} {b : Modes e} {t : ℚ}

theorem block (r : a.Run t) (s : b.Run t) (same : ∀ j, 0 < j → j < D → a.lag j = b.lag j)
    (g : |a.lag D - b.lag D| = (D.factorial:ℚ)) (hD : 0 < D) : Block r.P s.P D (tv D t) := by
  let A := a.marked r.ht r.good
  let B := b.marked s.ht s.good
  have m (k) (p : 0 < k) (q : k < D) : A.lag k = B.lag k := by simp only [A,B,lag_eq,same _ p q]
  have p : 0 < (t:ℝ) := by exact_mod_cast r.ht
  have v : |A.lag D - B.lag D| = (t:ℝ)^D * D.factorial := by
    have h := congrArg (fun q : ℚ => (q:ℝ)) g
    simp only [Rat.cast_abs,Rat.cast_sub,Rat.cast_natCast] at h
    simp only [A,B,lag_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,h,abs_of_pos (pow_pos p D)]
  have z (x) : |sign x| = 1 := by unfold sign; split <;> norm_num
  intro w len
  cases w with
  | nil => simp at len
  | cons x w =>
    induction w using List.reverseRecOn with
    | nil => simp at len; omega
    | append_singleton w y _ =>
      simp only [List.length_cons,List.length_append,List.length_nil] at len
      rw [A.law,B.law,A.agree B m _ (by simp; omega),add_sub_add_left_eq_sub,← mul_sub,
        A.gap B m w 1 (by omega) (by omega) y]
      simp only [abs_mul,v,z,abs_of_pos p,abs_of_pos (by norm_num : (0:ℝ) < 1/2),abs_pow,tv]
      rw [show D = w.length+1 by omega]; ring

structure Family (d e : ℕ) where
  P : ℕ → Machine Bool Bool (S d)
  Q : ℕ → Machine Bool Bool (S e)
  left : ∀ i, Mixing (P i)
  right : ∀ i, Mixing (Q i)
  τ : ℕ → ℝ
  tends : Tendsto τ atTop (𝓝 0)
  first : ∀ i, Block (P i) (Q i) (d+e) (τ i)
  both : ∀ {δ : ℝ}, 0 < δ → δ < 1 → ∀ᶠ i in atTop, Sandwich (P i) (Q i) (d+e) (τ i) δ ∧ Sandwich (Q i) (P i) (d+e) (τ i) δ

private theorem series {p : ℚ} (hp : 0 < p) : ∃ u : ℕ → ℚ,
    (∀ i, 0 < u i ∧ u i ≤ p) ∧ Tendsto (fun i => (u i:ℝ)) atTop (𝓝 0) := by
  refine ⟨fun i => p * (1/(i+1:ℚ)),fun i => ⟨by positivity,?_⟩,?_⟩
  · exact mul_le_of_le_one_right hp.le (div_le_self (by norm_num) (by simp))
  · simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (p:ℝ)


private theorem large (hD : 0 < d+e) (same : ∀ j, 0 < j → j < d+e → a.lag j = b.lag j)
    (g : |a.lag (d+e) - b.lag (d+e)| = ((d+e).factorial:ℚ)) : Nonempty (Family d e) := by
  obtain ⟨v,hv,L⟩ := a.small
  obtain ⟨w,hw,R⟩ := b.small
  obtain ⟨t,ht,lim⟩ := series (lt_min hv hw)
  let A : ∀ i, a.Run (t i) := fun i => ⟨(ht i).1,L _ (ht i).1 ((ht i).2.trans (min_le_left _ _))⟩
  let B : ∀ i, b.Run (t i) := fun i => ⟨(ht i).1,R _ (ht i).1 ((ht i).2.trans (min_le_right _ _))⟩
  refine ⟨⟨fun i => (A i).P,fun i => (B i).P,fun i => a.mixing (A i).ht (A i).good,
    fun i => b.mixing (B i).ht (B i).good,fun i => tv (d+e) (t i),?_,
    fun i => block (A i) (B i) same g hD,?_⟩⟩
  · simpa [tv] using (lim.pow (d+e+2)).const_mul (2*((d+e).factorial:ℝ))
  · intro δ p u
    exact (sandwich lim A B same g hD p u).and (sandwich lim B A (fun j x y => (same j x y).symm)
      (by rw [abs_sub_comm]; exact g) hD p u)

private theorem coins : Nonempty (Family 0 0) := by
  let a : Modes 0 := ⟨0,by omega,by simp,0,fun _ => 1,rfl,fun _ => Subsingleton.elim _ _⟩
  obtain ⟨v,hv,L⟩ := a.small
  obtain ⟨t,ht,lim⟩ := series hv
  let A : ∀ i, a.Run (t i) := fun i => ⟨(ht i).1,L _ (ht i).1 (ht i).2⟩
  let B : ∀ i, a.Run (t i/2) := fun i => ⟨by have := (ht i).1; positivity,
    L _ (by have := (ht i).1; positivity) (by linarith [(ht i).2])⟩
  have q {x : ℚ} (r : a.Run x) (w : Word) (y) : r.prob w y = 1/2 + sign y * x := by
    have z : a.col 0 = 0 := by
      ext i; cases i with
      | none => simp [code,lag,a]
      | some j => exact Fin.elim0 j
    rw [r.chance]; simp [Run.post,z]
  have l := lim.div_const 2
  rw [zero_div] at l
  refine ⟨⟨fun i => (A i).P,fun i => (B i).P,fun i => a.mixing (A i).ht (A i).good,
    fun i => a.mixing (B i).ht (B i).good,fun i => (t i:ℝ)/2,l,?_,?_⟩⟩
  · intro i w len
    obtain ⟨y,rfl⟩ := List.length_eq_one_iff.mp len
    have f {x : ℚ} (r : a.Run x) : r.P.law [y] = 1/2 + sign y * x := by simpa [Run.prob] using q r [] y
    have h : 0 < (t i:ℝ) := by exact_mod_cast (ht i).1
    rw [f (A i),f (B i),add_sub_add_left_eq_sub,← mul_sub,abs_mul]
    simp only [show |sign y| = 1 by unfold sign; split <;> norm_num,Rat.cast_div,Rat.cast_ofNat,
      show (t i:ℝ)-(t i:ℝ)/2=(t i:ℝ)/2 by ring,abs_of_pos (half_pos h),one_mul,pow_zero,Nat.zero_add]
  · intro δ p u
    have lim' : Tendsto (fun i => ((t i/2:ℚ):ℝ)) atTop (𝓝 0) := by simpa using l
    have sm := l.const_mul (1+δ)
    rw [mul_zero] at sm
    have h : 0 < δ/8 := by positivity
    filter_upwards [fair_all lim A h,fair_all lim' B h,sm.eventually_lt_const (by norm_num : (0:ℝ)<1)] with i fa fb z
    have pi : 0 < (t i:ℝ) := by exact_mod_cast (ht i).1
    have eq (w : Word) (hw : w.length ≤ 0+0) : (A i).P.law w = (B i).P.law w := by
      rw [List.length_eq_zero_iff.mp (by omega : w.length = 0)]; simp
    have g (w : Word) (x : Bool) : |(A i).P.chance w x - (B i).P.chance w x| = (t i:ℝ)/2 := by
      change |(A i).prob w (x,true) - (B i).prob w (x,true)| = _
      rw [q,q,add_sub_add_left_eq_sub,← mul_sub,abs_mul]
      simp only [show |sign (x,true)| = 1 by unfold sign; split <;> norm_num,Rat.cast_div,Rat.cast_ofNat,
        show (t i:ℝ)-(t i:ℝ)/2=(t i:ℝ)/2 by ring,abs_of_pos (half_pos pi),one_mul]
    exact ⟨compare (half_pos pi) z p u (A i).pos (B i).pos eq fa fb
      (fun w _ x => by rw [g,div_self (half_pos pi).ne',sub_self,abs_zero]; exact h),
      compare (half_pos pi) z p u (B i).pos (A i).pos (fun w hw => (eq w hw).symm) fb fa
      (fun w _ x => by rw [abs_sub_comm ((B i).P.chance _ _),g,div_self (half_pos pi).ne',sub_self,abs_zero]; exact h)⟩

theorem family (d e : ℕ) : Nonempty (Family d e) := by
  by_cases hD : 0 < d+e
  · by_cases h : d ≤ e
    · obtain ⟨a,b,m,g⟩ := factorial_lags h (by omega)
      exact large hD m g
    · obtain ⟨b,a,m,g⟩ := factorial_lags (show e ≤ d by omega) (by omega)
      rw [Nat.add_comm e d] at m g
      exact large (a:=a) (b:=b) hD (fun j x y => (m j x y).symm) (by rw [abs_sub_comm]; exact g)
  · rw [show d=0 by omega,show e=0 by omega]; exact coins

#print axioms family
end
end Controlled.State
