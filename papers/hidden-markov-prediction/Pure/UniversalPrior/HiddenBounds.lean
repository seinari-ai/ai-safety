import Pure.UniversalPrior.HiddenFrom
import Pure.UniversalPrior.WeakGuard

/-! At every latent state reachable inside a stochastic terminal class,
two positive output words exclude one another. A common finite depth
therefore contracts every posterior, with no observability assumption. -/
namespace UniversalPrior.Hidden
open Filter Finset Weak MeasureTheory
open scoped Topology Classical
variable {S : Type} [Fintype S] [Primcodable S] (c : Chain S)

theorem min_step : ∃ L : ℕ, ∀ s b t, 0 < c.step s b t → 1/(2:ℝ)^L ≤ c.step s b t := by
  have hv : Tendsto (fun n : ℕ => 1/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa only [div_pow,one_pow] using
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  apply Eventually.exists (f := atTop)
  refine eventually_all.mpr fun s => eventually_all.mpr fun b => eventually_all.mpr fun t => ?_
  by_cases h : 0 < c.step s b t
  · exact (hv.eventually_lt_const h).mono fun _ hn _ => hn.le
  · exact Eventually.of_forall fun _ hp => (h hp).elim

theorem lower {L : ℕ} (hb : ∀ s b t, 0 < c.step s b t → 1/(2:ℝ)^L ≤ c.step s b t)
    (s : S) (x : Word) (hp : 0 < future c s x) : 1/(2:ℝ)^(L*x.length) ≤ future c s x := by
  induction x generalizing s with
  | nil => simp
  | cons b x ih =>
    rw [future_cons] at hp ⊢
    have nn := fun t (_ : t ∈ (univ : Finset S)) => mul_nonneg (step_nonneg c s b t) (future_nonneg c t x)
    obtain ⟨t,ht,h⟩ := (sum_pos_iff_of_nonneg nn).mp hp
    have he := pos_of_mul_pos_left h (future_nonneg _ _ _)
    have hf := pos_of_mul_pos_right h (step_nonneg _ _ _ _)
    rw [List.length_cons,Nat.mul_succ,add_comm,pow_add,← one_div_mul_one_div]
    exact (mul_le_mul (hb _ _ _ he) (ih t hf) (by positivity) he.le).trans (single_le_sum nn ht)

theorem split_pull {s t : S} (ht : Reach c t s) (hs : Split c s) : Split c t := by
  obtain ⟨u,hu⟩ := ht
  obtain ⟨x,y,hxy,hne,hx,hy⟩ := hs
  have push (z) (hz : 0 < future c s z) : 0 < future c t (u++z) := by
    rw [future_append]
    exact (mul_pos hu hz).trans_le (single_le_sum (f := fun a => kernel c t u a * future c a z)
      (fun _ _ => mul_nonneg (kernel_nonneg _ _ _ _) (future_nonneg _ _ _)) (mem_univ s))
  exact ⟨u++x,u++y,by simp [hxy],by simp [hne],push x hx,push y hy⟩

private theorem shrink {s : S} (hc : Closed c s) (hs : Split c s) :
    ∃ K : ℕ, 0 < K ∧ ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ t, Reach c s t → ∀ x : Word, K ≤ x.length → future c t x ≤ q := by
  let R := {t : S // Reach c s t}
  have ne : Nonempty R := ⟨⟨s,[],by simp⟩⟩
  let _ := Fintype.ofFinite R
  choose a b e using fun t : R => split_pull c (hc _ t.property) hs
  obtain ⟨M,hM⟩ := Finite.exists_le fun t => (a t).length
  let p (t : R) := min (future c t.val (a t)) (future c t.val (b t))
  obtain ⟨t,_,ht⟩ := exists_min_image univ p univ_nonempty
  have hp : 0 < p t := lt_min (e t).2.2.1 (e t).2.2.2
  have bound (t : R) (x) : future c t.val x ≤ 1 := by
    rw [← law_from,← cyl_mass]; exact measureReal_le_one
  refine ⟨M+1,by omega,1-p t,sub_nonneg.mpr ((min_le_left _ _).trans (bound _ _)),sub_lt_self _ hp,?_⟩
  intro u hu x hx
  let r : R := ⟨u,hu⟩
  have alt : ∃ z, ¬ z <+: x ∧ z.length ≤ x.length ∧ p t ≤ future c u z := by
    by_cases ha : a r <+: x
    · refine ⟨b r,fun hb => (e r).2.1 ?_,by rw [← (e r).1]; exact (hM r).trans (by omega),(ht r (mem_univ _)).trans (min_le_right _ _)⟩
      rcases List.prefix_or_prefix_of_prefix ha hb with h|h
      · exact h.eq_of_length (e r).1
      · exact (h.eq_of_length (e r).1.symm).symm
    · exact ⟨a r,ha,(hM r).trans (by omega),(ht r (mem_univ _)).trans (min_le_left _ _)⟩
  obtain ⟨z,hz,hlen,hp'⟩ := alt
  have dis : Disjoint (Weak.cyl z) (Weak.cyl x) := by
    refine Set.disjoint_left.mpr fun α h h' => hz ?_
    exact common_cyl_prefix h h' hlen
  have h := measureReal_le_one (μ := coin (fromState c u)) (s := Weak.cyl z ∪ Weak.cyl x)
  rw [measureReal_union dis (cyl_clopen _).isOpen.measurableSet,cyl_mass,cyl_mass,law_from,law_from] at h
  linarith only [hp',h]

private theorem reach_step {s t u : S} {x : Word} (ht : Reach c s t) (hu : 0 < kernel c t x u) : Reach c s u := by
  obtain ⟨w,hw⟩ := ht
  refine ⟨w++x,?_⟩; rw [kernel_append]
  exact (mul_pos hw hu).trans_le (single_le_sum (f := fun v => kernel c s w v * kernel c v x u)
    (fun _ _ => mul_nonneg (kernel_nonneg _ _ _ _) (kernel_nonneg _ _ _ _)) (mem_univ t))

private theorem decay {s : S} {K : ℕ} {q : ℝ} (hq : 0 ≤ q)
    (h : ∀ t, Reach c s t → ∀ x : Word, K ≤ x.length → future c t x ≤ q)
    (n : ℕ) (t : S) (ht : Reach c s t) (x : Word) (hx : K*n ≤ x.length) : future c t x ≤ q^n := by
  induction n generalizing x with
  | zero => rw [pow_zero,← law_from,← cyl_mass]; exact measureReal_le_one
  | succ n ih =>
    let y := x.take (K*n)
    let z := x.drop (K*n)
    rw [Nat.mul_succ] at hx
    have hy : K*n ≤ y.length := by simp [y]; omega
    have hz : K ≤ z.length := by simp [z]; omega
    rw [← show y++z = x from List.take_append_drop _ _,future_append,pow_succ]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih y hy) hq)
    rw [future,Finset.sum_mul]
    refine sum_le_sum fun u _ => ?_
    by_cases hu : 0 < kernel c t y u
    · exact mul_le_mul_of_nonneg_left (h _ (reach_step c ht hu) _ hz) hu.le
    · rw [le_antisymm (le_of_not_gt hu) (kernel_nonneg _ _ _ _),zero_mul,zero_mul]

theorem bounds {s : S} (hc : Closed c s) (hs : Split c s) (m : ℕ) : ∃ L : ℕ, m < L ∧
    (∀ s b t, 0 < c.step s b t → 1/(2:ℝ)^L ≤ c.step s b t) ∧
    ∀ t, Reach c s t → ∀ x y : Word, ∀ d : ℕ, L*d ≤ y.length →
      future c t (x++y) ≤ 1/(2:ℝ)^d * future c t x := by
  obtain ⟨N,hn⟩ := min_step c
  obtain ⟨K,hK,q,hq,hq',h⟩ := shrink c hc hs
  obtain ⟨k,hk,hpow⟩ := ((eventually_ge_atTop (N+m+1)).and
    ((tendsto_pow_atTop_nhds_zero_of_lt_one hq hq').eventually_lt_const (show (0:ℝ) < 1/2 by norm_num))).exists
  have hl := hk.trans (Nat.le_mul_of_pos_left k hK)
  refine ⟨K*k,by omega,fun s b t hp => (one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show N ≤ K*k by omega))).trans (hn _ _ _ hp),?_⟩
  intro t ht x y d hd
  rw [Nat.mul_assoc] at hd
  rw [future_append,future,Finset.mul_sum]
  refine sum_le_sum fun u _ => ?_
  rw [mul_comm (1 / _)]
  by_cases hu : 0 < kernel c t x u
  · refine mul_le_mul_of_nonneg_left ((decay c hq h _ _ (reach_step c ht hu) y hd).trans ?_) hu.le
    rw [pow_mul,← one_pow d (M := ℝ),← div_pow]
    exact pow_le_pow_left₀ (pow_nonneg hq _) hpow.le _
  · rw [le_antisymm (le_of_not_gt hu) (kernel_nonneg _ _ _ _),zero_mul,zero_mul]

#print axioms lower
#print axioms bounds
end UniversalPrior.Hidden
