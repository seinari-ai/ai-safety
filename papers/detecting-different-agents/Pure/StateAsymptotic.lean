import Pure.StateUniform

/-! Induct on the order of cancellation, not the history. After each
shift the normalization feedback carries an extra vanishing factor. -/
namespace Controlled.State
open Sharp Filter Topology Modes
noncomputable section
variable {d e : ℕ} {a : Modes d} {b : Modes e}

def coeff (a : Modes d) (b : Modes e) (j k : ℕ) (w : Word) :=
  2 * ((a.lag (j+k) : ℝ) - b.lag (j+k)) * back k w

def err {t : ℚ} (r : a.Run t) (s : b.Run t) (j k : ℕ) (w : Word) :=
  (r.post w j - s.post w j) / (t:ℝ)^(k+1) - coeff a b j k w

private theorem back_bound (k : ℕ) (w : Word) : |back (k+1) w| ≤ 1 := by
  induction k generalizing w with
  | zero => exact last_abs w
  | succ n ih => exact ih (prev w)

private theorem balance {t : ℚ} (r : a.Run t) (s : b.Run t) (j k : ℕ) (w : Word)
    (h : k ≠ 0 → a.lag (j+1) = b.lag (j+1)) :
    r.den w * err r s j (k+1) w = err r s (j+1) k (prev w)/2 +
      (if k=0 then last w * r.post (prev w) 0 * ((a.lag (j+1):ℝ)-b.lag (j+1)) else 0) +
      ((r.post (prev w) 0 - s.post (prev w) 0) / (t:ℝ)^(k+1)) *
        (last w * ((t:ℝ) * b.lag (j+1) - s.post w j)) -
      (r.den w - 1/2) * coeff a b j (k+1) w := by
  have p : 0 < (t:ℝ) := by exact_mod_cast r.ht
  have g : r.den w * (r.post w j - s.post w j) =
      (t:ℝ)/2 * (r.post (prev w) (j+1) - s.post (prev w) (j+1)) +
      last w * (t:ℝ)^2 * (1 + r.post (prev w) 0) * ((a.lag (j+1):ℝ)-b.lag (j+1)) +
      last w * (t:ℝ) * (r.post (prev w) 0 - s.post (prev w) 0) *
        ((t:ℝ) * b.lag (j+1) - s.post w j) := by
    rw [mul_sub,r.shift_post,show r.den w * s.post w j = s.den w * s.post w j +
      (r.den w - s.den w) * s.post w j by ring,s.shift_post]
    unfold Run.den; ring
  unfold err
  rw [mul_sub,← mul_div_assoc,g]
  cases k with
  | zero => simp only [coeff,back,if_true,Nat.add_zero]; field_simp; ring
  | succ k =>
    rw [h (by omega),sub_self]
    simp only [coeff,back,if_neg (Nat.succ_ne_zero _),show j+1+(k+1) = j+(k+1+1) by omega]
    rw [pow_succ (t:ℝ) (k+1+1)]; field_simp; ring

variable {I : Type} {l : Filter I} {t : I → ℚ}
  (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 0)) (r : ∀ i, a.Run (t i)) (s : ∀ i, b.Run (t i))
  {D : ℕ} (same : ∀ j, 0 < j → j < D → a.lag j = b.lag j)
include ht same

theorem expansion (k j : ℕ) (h : j+k ≤ D) (w : I → Word) :
    Tendsto (fun i => err (r i) (s i) j k (w i)) l (𝓝 0) := by
  induction k generalizing j w with
  | zero =>
    simpa [err,coeff,back,sub_div] using (base ht r w j).sub (base ht s w j)
  | succ k ih =>
    have next := ih (j+1) (by omega) (prev ∘ w)
    have first := ih 0 (by omega) (prev ∘ w)
    have h0 : ∀ v, coeff a b 0 k v = 0 := by
      intro v; cases k with
      | zero => simp [coeff,back]
      | succ n => simp [coeff,same (n+1) (by omega) (by omega)]
    simp only [err,h0,sub_zero] at first
    have sm := small_post ht s w j
    have f := (ht.mul_const (b.lag (j+1):ℝ)).sub sm
    simp only [zero_mul,sub_zero] at f
    have mult := vanish f (fun i => last_abs (w i))
    have z := (vanish (small_post ht r (prev ∘ w) 0) (fun i => last_abs (w i))).mul_const
      ((a.lag (j+1):ℝ)-b.lag (j+1))
    have u : Tendsto (fun i => if k=0 then last (w i) * (r i).post (prev (w i)) 0 *
        ((a.lag (j+1):ℝ)-b.lag (j+1)) else 0) l (𝓝 0) := by
      split_ifs with hk
      · simpa [mul_comm,Function.comp_def] using z
      · exact tendsto_const_nhds
    have bd := back_bound k
    have g := (den_limit ht r w).sub_const (1/2:ℝ)
    rw [sub_self] at g
    have tail := (vanish g (fun i => bd (w i))).mul_const
      (2*((a.lag (j+(k+1)) : ℝ) - b.lag (j+(k+1))))
    have m := ((((next.div_const 2).add u).add (first.mul mult)).sub tail).div (den_limit ht r w) (by norm_num)
    simp only [zero_mul,zero_div,zero_add,sub_zero] at m
    refine m.congr' (Eventually.of_forall fun i => ?_)
    simp only [Pi.div_apply,Function.comp_apply]
    rw [div_eq_iff ((r i).den_pos _).ne',mul_comm (err _ _ _ _ _),balance _ _ _ _ _ (fun _ => same _ (by omega) (by omega))]
    unfold coeff; ring

#print axioms expansion
end
end Controlled.State
