import Pure.TransportMinimum

/-! Boundary points cannot minimize: on the segment to the uniform start,
a zero coordinate contributes a strictly negative first-order term in √t.
In the interior use the ordinary chord slope in t for every comparator. -/
namespace TransportGame.Mirror.Domain
open Real Finset Filter
open scoped Topology Classical
noncomputable section
variable {A : Type} [Fintype A] [Nonempty A] (D : Domain A)

private def chord (q u : A → ℝ) (t : ℝ) (i : A) := (1-t)*q i + t*u i

private theorem allowed {q u : A → ℝ} (hq : q ∈ D.carrier) (hu : u ∈ D.carrier) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) : chord q u t ∈ D.carrier :=
  D.convex hq hu (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

omit [Fintype A] [Nonempty A] in
private theorem chord_lim (q u : A → ℝ) (i : A) {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝 0)) :
    Tendsto (fun t => √(chord q u (f t) i) + √(q i)) (𝓝[>] 0) (𝓝 (√(q i)+√(q i))) := by
  simpa only [chord,sub_zero,one_mul,zero_mul,add_zero] using
    ((((hf.const_sub 1).mul_const (q i)).add (hf.mul_const (u i))).sqrt.add_const (√(q i)))

private def slope (v q u : A → ℝ) (t : ℝ) (i : A) :=
  (v i - 2 / (√(chord q u t i) + √(q i))) * (u i-q i)

omit [Fintype A] [Nonempty A] in
private theorem secant {q u v : A → ℝ} {t : ℝ} {i : A} (hq : 0 < q i)
    (hc : 0 ≤ chord q u t i) :
    (v i*chord q u t i-2*√(chord q u t i)) - (v i*q i-2*√(q i)) = t * slope v q u t i := by
  have hd : 0 < √(chord q u t i) + √(q i) := by positivity
  have e : √(chord q u t i) - √(q i) = t*(u i-q i)/(√(chord q u t i) + √(q i)) := by
    rw [eq_div_iff hd.ne',mul_comm,← sq_sub_sq, sq_sqrt hc,sq_sqrt hq.le]; unfold chord; ring
  have c : chord q u t i = q i + t*(u i-q i) := by unfold chord; ring
  unfold slope; rw [div_eq_mul_inv] at e ⊢; linarith only [e,congrArg (fun x => v i*x) c]

private theorem minimum_pos {q v : A → ℝ} (hq : q ∈ D.carrier) (h : IsMinOn (objective v) D.carrier q) :
    interior q := by
  have sq := D.simplex hq
  let u : A → ℝ := uniform
  have pos : ∀ i, 0 < u i := uniform_mem.2
  let F (t : ℝ) (i : A) := if q i = 0 then t*(v i*u i)-2*√(u i) else t*slope v q u (t^2) i
  let L (i) := if q i = 0 then -2*√(u i) else 0
  have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim (i) : Tendsto (fun t => F t i) (𝓝[>] 0) (𝓝 (L i)) := by
    by_cases e : q i = 0
    · simpa [F,L,e] using (id0.mul_const (v i*u i)).sub_const (2*√(u i))
    have h0 : 0 < q i := lt_of_le_of_ne (sq.1 i) (Ne.symm e)
    have d := chord_lim q u i (f := fun t => t^2) (by simpa using id0.pow 2)
    have b := tendsto_const_nhds (x := (2:ℝ)) |>.div d (by positivity)
    simpa [F,L,e,slope] using id0.mul ((b.const_sub (v i)).mul_const (u i-q i))
  have nn : 0 ≤ ∑ i, L i := by
    refine ge_of_tendsto (tendsto_finsetSum univ (fun i _ => lim i)) ?_
    filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
    have ht0 := ht.1
    have m := D.allowed hq D.start (t := t^2) ⟨sq_nonneg _,by nlinarith [ht.2]⟩
    have l : 0 ≤ objective v (chord q u (t^2)) - objective v q := sub_nonneg.mpr (h m)
    unfold objective at l; rw [← sum_sub_distrib] at l
    apply nonneg_of_mul_nonneg_right _ ht0
    rw [mul_sum]; refine l.trans_eq (sum_congr rfl fun i _ => ?_)
    by_cases e : q i = 0
    · simp only [F,e,if_true,chord,mul_zero,zero_add,sqrt_zero,sqrt_mul (sq_nonneg _),sqrt_sq ht0.le]; ring
    · rw [secant (lt_of_le_of_ne (sq.1 i) (Ne.symm e)) (D.simplex m |>.1 i)]
      simp only [F,e,if_false]; ring
  refine ⟨sq,fun i => ?_⟩
  by_contra! b; have e := le_antisymm b (sq.1 i)
  have hi : L i < 0 := by simp only [L,e,if_true]; have := sqrt_pos_of_pos (pos i); linarith
  exact (not_lt_of_ge nn) (sum_neg' (fun j _ => by unfold L; split <;> first | exact le_rfl | nlinarith [sqrt_nonneg (u j)])
    ⟨i,mem_univ _,hi⟩)

theorem step_mem (η : ℝ) (p l : A → ℝ) : D.step η p l ∈ D.carrier ∧ interior (D.step η p l) :=
  ⟨(D.step_min η p l).1,D.minimum_pos (D.step_min η p l).1 (D.step_min η p l).2⟩

theorem variational {q v u : A → ℝ} (hq : q ∈ D.carrier) (h : IsMinOn (objective v) D.carrier q)
    (hu : u ∈ D.carrier) : ∑ i, (1/√(q i) - v i)*(u i-q i) ≤ 0 := by
  have pos := (D.minimum_pos hq h).2
  have id0 : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have lim (i) : Tendsto (fun t => -slope v q u t i) (𝓝[>] 0) (𝓝 ((1/√(q i)-v i)*(u i-q i))) := by
    have := pos i
    have d := tendsto_const_nhds (x := (2:ℝ)) |>.div (chord_lim q u i id0) (by positivity)
    have e : 2/(√(q i)+√(q i)) = 1/√(q i) := by field_simp; ring
    rw [e] at d; simpa only [Pi.div_apply,slope,← neg_mul,neg_sub] using ((d.const_sub (v i)).mul_const (u i-q i)).neg
  refine le_of_tendsto (tendsto_finsetSum univ (fun i _ => lim i)) ?_
  filter_upwards [Ioc_mem_nhdsGT (show (0:ℝ) < 1 from zero_lt_one)] with t ht
  have m := D.allowed hq hu (t := t) ⟨ht.1.le,ht.2⟩
  rw [sum_neg_distrib,neg_nonpos]; apply nonneg_of_mul_nonneg_right _ ht.1
  have l : 0 ≤ objective v (chord q u t) - objective v q := sub_nonneg.mpr (h m); unfold objective at l; rw [← sum_sub_distrib] at l
  rw [mul_sum]; exact l.trans_eq (sum_congr rfl fun i _ => secant (pos i) ((D.simplex m).1 i))

theorem step_bound {η : ℝ} {p u l : A → ℝ} (hp : interior p) (hu : u ∈ D.carrier) (he : 0 < η)
    (hl : ∀ i, 0 ≤ l i) :
    η * (∑ i, (p i-u i)*l i) ≤ potential u p - potential u (D.step η p l) +
      η^2 * ∑ i, p i * √(p i) * (l i)^2 := by
  let q := D.step η p l
  have hq := (D.step_mem η p l).2
  let c := fun i => 1/√(q i) - (1/√(p i)+η*l i)
  have vi : ∑ i, c i*(u i-q i) ≤ 0 := D.variational (D.step_min η p l).1 (D.step_min η p l).2 hu
  have b (i : A) : η*((p i-u i)*l i) ≤
      (u i / √(p i) + √(p i) - 2 * √(u i)) - (u i / √(q i) + √(q i) - 2 * √(u i)) +
      η^2 * (p i * √(p i) * (l i)^2) + c i*(u i-q i) := by
    have h := scalar (u := u i) (c := c i) (sqrt_pos_of_pos (hp.2 i)) (sqrt_pos_of_pos (hq.2 i))
      (mul_nonneg he.le (hl i)) (by unfold c q; ring)
    rw [pow_succ (√(p i)) 2,sq_sqrt (hp.1.1 i),sq_sqrt (hq.1.1 i)] at h
    unfold q; linarith
  have s := sum_le_sum (s := univ) fun i _ => b i
  rw [sum_add_distrib,sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum] at s
  exact s.trans (add_le_of_nonpos_right vi)

#print axioms step_mem
#print axioms variational
#print axioms step_bound
end
end TransportGame.Mirror.Domain
