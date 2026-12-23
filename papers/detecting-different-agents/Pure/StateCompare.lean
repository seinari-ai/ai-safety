import Pure.StateAsymptotic

/-! Compare to the exact total variation of the first informative block,
uniformly over all histories and interventions. -/
namespace Controlled.State
open Sharp Filter Topology Modes Machine Coin
noncomputable section

def tv (D : ℕ) (t : ℚ) : ℝ := 2 * D.factorial * (t:ℝ)^(D+2)

variable {d e D : ℕ} {a : Modes d} {b : Modes e} {t : ℚ}
  (r : a.Run t) (s : b.Run t)

theorem tv_pos (D) (ht : 0 < t) : 0 < tv D t := by unfold tv; positivity

theorem short (same : ∀ j, 0 < j → j < D → a.lag j = b.lag j) (w : Word) (h : w.length ≤ D) :
    r.P.law w = s.P.law w := by
  exact (a.marked r.ht r.good).agree (b.marked s.ht s.good)
    (fun k p q => by simp only [lag_eq,same k p q]) w h

private theorem abs_chance (w : Word) (x : Bool) :
    |r.P.chance w x - s.P.chance w x| = (t:ℝ) * |r.post w 0 - s.post w 0| := by
  change |r.prob w (x,true) - s.prob w (x,true)| = _
  rw [r.chance,s.chance,add_sub_add_left_eq_sub,← mul_sub,add_sub_add_left_eq_sub,abs_mul,abs_mul,
    abs_of_pos (show 0 < (t:ℝ) by exact_mod_cast r.ht)]
  cases x <;> simp [sign]

private theorem sharp_gap (hD : 0 < D) (g : |a.lag D - b.lag D| = (D.factorial:ℚ))
    (w : Word) (h : D ≤ w.length) (x : Bool) :
    |(|r.P.chance w x - s.P.chance w x| / tv D t - 1)| ≤ |err r s 0 D w| / (2*D.factorial) := by
  have p : 0 < (t : ℝ) := by exact_mod_cast r.ht
  have c : |coeff a b 0 D w| = (2:ℝ)*D.factorial := by
    have q := congrArg (fun u : ℚ => (u:ℝ)) g
    simp only [Rat.cast_abs,Rat.cast_sub,Rat.cast_natCast] at q
    simp [coeff,abs_mul,q,back_abs D w hD h]
  have f : (0:ℝ) < 2 * D.factorial := by positivity
  have u := div_le_div_of_nonneg_right (abs_abs_sub_abs_le_abs_sub
    ((r.post w 0 - s.post w 0) / (t:ℝ)^(D+1)) (coeff a b 0 D w)) f.le
  rw [c,abs_div,abs_of_pos (by positivity : (0:ℝ)<(t:ℝ)^(D+1))] at u
  refine le_trans (le_of_eq ?_) u
  rw [← abs_of_pos f,← abs_div,abs_of_pos f,abs_chance,tv,pow_succ (t:ℝ) (D+1)]
  congr 1; field_simp

variable {I : Type} {l : Filter I} {scale : I → ℚ}
  (ht : Tendsto (fun i => (scale i : ℝ)) l (𝓝 0))
  (A : ∀ i, a.Run (scale i)) (B : ∀ i, b.Run (scale i))
  (same : ∀ j, 0 < j → j < D → a.lag j = b.lag j)
  (g : |a.lag D - b.lag D| = (D.factorial:ℚ))

include ht in
theorem fair_all {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ i in l, ∀ w x, |(A i).P.chance w x - 1/2| < δ := by
  let f : I × Word × Bool → I := Prod.fst
  have v : Tendsto (fun i => (scale (f i) : ℝ)) (comap f l) (𝓝 0) := ht.comp tendsto_comap
  have z := fair v (fun i => A (f i)) (fun i => i.2.1) (fun i => sign (i.2.2,true))
    (fun i => by cases i.2.2 <;> simp [sign])
  have u := eventually_comap.mp (Metric.tendsto_nhds.mp z δ p)
  refine u.mono fun i h w x => ?_
  change |(A i).prob w (x,true) - 1/2| < δ
  rw [Run.chance]; simpa only [Real.dist_eq,f] using h (i,w,x) rfl

include ht same g in
theorem relative (hD : 0 < D) {δ : ℝ} (p : 0 < δ) :
    ∀ᶠ i in l, ∀ w : Word, D ≤ w.length → ∀ x,
      |(|(A i).P.chance w x - (B i).P.chance w x| / tv D (scale i) - 1)| < δ := by
  let f : I × Word → I := Prod.fst
  have v : Tendsto (fun i => (scale (f i) : ℝ)) (comap f l) (𝓝 0) := ht.comp tendsto_comap
  have z := ((expansion v (fun i => A (f i)) (fun i => B (f i)) same D 0 (by omega) Prod.snd).abs.div_const
    (2*D.factorial))
  rw [abs_zero,zero_div] at z
  refine (eventually_comap.mp (z.eventually_lt_const p)).mono fun i h w hw x => ?_
  exact lt_of_le_of_lt (sharp_gap _ _ hD g w hw x) (h (i,w) rfl)

#print axioms relative
end
end Controlled.State
