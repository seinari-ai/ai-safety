import ConvexReports.Probe

/-!
# Regret certificates for the signed-probe loss

No discretization of the report space or limiting argument. At every report
we lower-bound excess risk by the improvement from a particular move.
-/

noncomputable section
open Set
open scoped Classical
namespace ConvexReports.Probe
variable {Y : Type*} [Fintype Y]

structure Law (Y : Type*) [Fintype Y] where
  p : Vector Y
  pos : ∀ i, 0 ≤ p i
  total : ∑ i, p i = 1

variable (p : Law Y)

theorem single (i : Y) : p.p i ≤ 1 := by
  rw [← p.total]
  exact Finset.single_le_sum (fun j _ => p.pos j) (Finset.mem_univ i)

theorem pair {i j : Y} (hne : i ≠ j) : p.p i + p.p j ≤ 1 := by
  rw [← p.total,← Finset.sum_pair hne]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ => p.pos x

/-- A common gain and a one-exception gain for moving from z to w. -/
theorem improvement {L : Loss Y Report} {z w : Report} {c : ℝ}
    (h : ∀ j, L j w ≤ L j z - c) : risk L p.p w + c ≤ risk L p.p z := by
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
    mul_le_mul_of_nonneg_left (h j) (p.pos j))
  simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,p.total,one_mul] at hh
  exact le_sub_iff_add_le.mp hh

theorem special {L : Loss Y Report} {z w : Report} (i : Y) {c : ℝ}
    (hi : L i w ≤ L i z - c) (ho : ∀ j, j ≠ i → L j w ≤ L j z + c) :
    risk L p.p w + c*(2*p.p i-1) ≤ risk L p.p z := by
  have h (j : Y) : p.p j * L j w ≤
      p.p j * L j z + p.p j * c - (if j = i then 2*c*p.p j else 0) := by
    by_cases he : j = i
    · subst j; rw [if_pos rfl]; linarith [mul_le_mul_of_nonneg_left hi (p.pos i)]
    · rw [if_neg he]; linarith [mul_le_mul_of_nonneg_left (ho j he) (p.pos j)]
  have hh := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h j)
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.sum_mul,
    Fintype.sum_ite_eq',p.total] at hh
  unfold risk
  linarith

/-- Labels are given arbitrary well-spaced real codes. -/
def Spaced (e : Y → ℝ) := ∀ i j, i ≠ j → 32 ≤ |e i - e j|

def code (i : Y) : ℝ := 32 * ((Fintype.equivFin Y i).val : ℝ)

theorem spaced : Spaced (code (Y := Y)) := by
  intro i j h
  have hn := (Fintype.equivFin Y).injective.ne h
  have hn' := Fin.val_injective.ne hn
  unfold code
  rcases lt_or_gt_of_ne hn' with hl|hl
  · have hh := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt hl)
    rw [Nat.cast_succ] at hh
    exact le_trans (by linarith) (neg_le_abs _)
  · have hh := Nat.cast_le (α := ℝ) |>.mpr (Nat.succ_le_of_lt hl)
    rw [Nat.cast_succ] at hh
    exact le_trans (by linarith) (le_abs_self _)

variable (e : Y → ℝ)

def loss (i : Y) := cost (e i)

def R (z : Report) := risk (loss e) p.p z

theorem attainment : ∃ z, Best (loss e) p.p z := by
  let f := R p e
  have hf : Continuous f := continuous_finsetSum _ fun i _ =>
    continuous_const.mul (continuousOn_univ.mp ((convex (e i)).continuousOn isOpen_univ))
  let a := ∑ i, p.p i * |e i|
  have hb (z : Report) : ‖z‖ ≤ f z + a + 16 := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun j _ =>
      mul_le_mul_of_nonneg_left (radius (e j) z) (p.pos j))
    simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,p.total,one_mul] at h
    exact h
  have hs : IsCompact {z | f z ≤ f 0} := by
    refine (isCompact_closedBall (0 : Report) (f 0 + a + 16)).of_isClosed_subset
      (isClosed_le hf continuous_const) (fun z hz => ?_)
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (hb z).trans (add_le_add_left (add_le_add_left hz _) _)
  obtain ⟨z,hz,hm⟩ := hs.exists_isMinOn ⟨0,show f 0 ≤ f 0 from le_rfl⟩ hf.continuousOn
  refine ⟨z,fun u => ?_⟩
  rcases le_total (f u) (f 0) with h|h
  · exact hm h
  · exact le_trans (show f z ≤ f 0 from hz) h

/-- A report with negative width is dominated by one with width zero. -/
theorem clip_R (m h r : ℝ) : R p e (m,max h 0,r) ≤ R p e (m,h,r) :=
  Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (clip _ _ _) (p.pos i)

variable {p e} {b : ℝ} {m h r : ℝ}

/-- Pointwise lower bound on excess, via every alternative report. -/
def Floor (p : Law Y) (e : Y → ℝ) (b : ℝ) := ∀ w, b ≤ R p e w

/-- From an endpoint at distance at least one, test that label by moving
r either to +1 or to −1. -/
theorem endpoint (hb : Floor p e b) (i : Y) (hh : 1 ≤ h)
    (he : |m-e i| = h) (hr : |r| ≤ 1/2) (hi : 1/2 ≤ p.p i) :
    b + (2*p.p i-1) ≤ R p e (m,h,r) := by
  have hmove : ∃ s : ℝ, 1/2 ≤ |s-r| ∧ C (m-e i) h s ≤ C (m-e i) h r - 2*|s-r| := by
    rcases le_total 0 (m-e i) with hd|hd
    · rw [abs_of_nonneg hd] at he
      exact ⟨1,by linarith [(abs_le.mp hr).2,le_abs_self (1-r)],by rw [he]; exact vote hh hr⟩
    · rw [abs_of_nonpos hd] at he
      refine ⟨-1,by linarith [(abs_le.mp hr).1,neg_le_abs (-1-r)],?_⟩
      have hv := vote hh (show |-r| ≤ 1/2 by rwa [abs_neg])
      rw [show m-e i = -h by linarith,reflection,show C (-h) h r = C h h (-r) by
        simpa using reflection h h (-r),show -1-r = -(1- -r) by ring,abs_neg]
      exact hv
  obtain ⟨s,hs,hi'⟩ := hmove
  have hg := special p (L := loss e) (z := (m,h,r)) (w := (m,h,s)) i
    (c := 2*|s-r|) hi' (fun _ _ => change_r _ _ _ _)
  apply le_trans _ hg
  exact add_le_add (hb _) (le_mul_of_one_le_left (by linarith) (by linarith))

/-- The majority test away from the diagonal. First move an endpoint onto
the majority label. This move is free in conditional risk and sometimes
already achieves the required improvement. -/
theorem outside (hb : Floor p e b) (i : Y) (hh : 0 ≤ h)
    (hd : 2 ≤ h ∨ 2 ≤ |m-e i|) (hr : |r| ≤ 1/2) (hi : 1/2 ≤ p.p i) :
    b + (2*p.p i-1) ≤ R p e (m,h,r) := by
  rcases le_total |m-e i| h with le|le
  · have hg : R p e (m,|m-e i|,r) + 5*(h-|m-e i|)*(2*p.p i-1) ≤ R p e (m,h,r) :=
      special p (L := loss e) (z := (m,h,r)) (w := (m,|m-e i|,r)) i (c := 5*(h-|m-e i|))
        (shrink_mark r le) fun _ _ => shrink _ _ le
    rcases le_total 1 |m-e i| with hx|hx
    · exact (endpoint hb i hx rfl hr hi).trans ((le_add_of_nonneg_right
        (mul_nonneg (by linarith) (by linarith))).trans hg)
    · have ht : 1 ≤ 5*(h-|m-e i|) := by rcases hd with h₁|h₁ <;> linarith
      exact (add_le_add (hb _) (le_mul_of_one_le_left (by linarith) ht)).trans hg
  · let t := (|m-e i|-h)/2
    have ht : 0 ≤ t := by unfold t; linarith
    have hu : h+t = |m-e i|-t := by unfold t; ring
    have hh' : 1 ≤ h+t := by rcases hd with h₁|h₁ <;> linarith
    have hmove : ∃ x, |x-m| ≤ t ∧ |x-e i| = h+t := by
      rcases le_total (e i) m with hm|hm
      · rw [abs_of_nonneg (sub_nonneg.mpr hm)] at hu
        refine ⟨m-t,by rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_of_nonneg ht],?_⟩
        rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (sub_nonpos.mpr hm)] at hu
        refine ⟨m+t,by rw [add_sub_cancel_left,abs_of_nonneg ht],?_⟩
        rw [abs_of_nonpos (by linarith)]; linarith
    obtain ⟨x,hx,hx'⟩ := hmove
    have step (j : Y) : |(x-e j)-(m-e j)| ≤ t := by rwa [sub_sub_sub_cancel_right]
    have hg : R p e (x,h+t,r) + 7*t*(2*p.p i-1) ≤ R p e (m,h,r) := by
      apply special p (L := loss e) (z := (m,h,r)) (w := (x,h+t,r)) i (c := 7*t)
      · exact (move_mark r (step i) (hx'.trans hu).le hu.le).trans (by
          change C _ _ _ - 9*t ≤ C _ _ _ - 7*t; linarith)
      · exact fun j _ => move _ _ (step j)
    exact (endpoint hb i hh' hx' hr hi).trans ((le_add_of_nonneg_right
      (mul_nonneg (by linarith) (by linarith))).trans hg)

end ConvexReports.Probe
