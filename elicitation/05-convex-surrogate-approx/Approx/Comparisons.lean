import Approx.Constrained

/-!
# Height comparisons certify the winner

The same two-coordinate variation first controls the whole range of heights,
then compares the mass of a proposed label to the depth of a captured atom.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Relative
open Targets Gate

variable {m : ℕ} {Y : Type*} [Fintype Y] {e : Y → ℝ} {p : Law Y} {u : Space m}

theorem slope {a : ℝ} (h : ∀ t : ℝ, 0 < t → t < 1 → 0 ≤ a*t + t^2) : 0 ≤ a := by
  by_contra! hn
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min (neg_pos.mpr hn) one_pos)
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ht'
  linarith [h t ht h₂,mul_lt_mul_of_pos_right h₁ ht]

theorem spread (hb : Best (loss e m) p.val u) (j k : J m) :
    (read u k).2 ≤ (read u j).2 + 1 := by
  by_cases hj : j = k
  · subst j; linarith
  apply sub_nonneg.mp
  refine slope (fun t ht _ => ?_)
  have hl := delta_bound (u := u) (p := p) (e := e) j t (fun _ => t) (fun i => by
    rw [sub_le_iff_le_add]; apply max_le <;> linarith [le_max_left |(read u j).1-e i| (read u j).2,
      le_max_right |(read u j).1-e i| (read u j).2])
  have hr := delta_bound (u := u) (p := p) (e := e) k (-t) (fun _ => 0) (fun i => by
    rw [sub_nonpos]; exact max_le_max le_rfl (by linarith))
  simp only [← sum_mul,p.property.2,one_mul] at hl hr
  linarith [shift hb hj t (read u k).1]

theorem box (hb : Best (loss e m) p.val u) (j : J m) : 1 ≤ (read u j).2 ∧ (read u j).2 ≤ 3 := by
  have hl := sum_le_sum (s := univ) (fun i _ => spread hb j i)
  have hr := sum_le_sum (s := univ) (fun i _ => spread hb i j)
  simp only [sum_add_distrib,level,sum_const,card_univ,nsmul_eq_mul,J,Fintype.card_fin] at hl hr
  have hm : (0:ℝ) < m := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  constructor <;> apply le_of_mul_le_mul_left _ hm <;> linarith

def score (e : Y → ℝ) (u : Space m) (a : J m × Y) : ℝ :=
  -max (read u a.1).2 |(read u a.1).1 - e a.2|

omit [Fintype Y] in
theorem continuous_score (a : J m × Y) : Continuous (fun v : Space m => score e v a) := by
  have h : Continuous (fun v : Space m => read v a.1) := (continuous_apply a.1).comp
    ((Space m).subtypeL.continuous.add (continuous_const (y := bias m)))
  exact (h.snd.max (h.fst.sub continuous_const).abs).neg

theorem anchor (he : Probe.Spaced e) (hb : Best (loss e m) p.val u) (i : Y) (j : J m)
    (hg : 0 < gap p e i j) : |(read u j).1-e i| ≤ (read u j).2 ∧
    risk (probes e j) p.val (read u j) = line p e i j (read u j).2 := by
  obtain ⟨hl,hu⟩ := box hb j
  obtain ⟨x,hx⟩ := ends he p i j (by linarith) hu
  have hh := (replace hb j x).trans_eq hx
  have ha := support p e i j (x := (read u j).1) (h := (read u j).2)
  have ht : gap p e i j * (max |(read u j).1-e i| (read u j).2 - (read u j).2) ≤ 0 := by
    linarith
  have hm := sub_nonpos.mp (nonpos_of_mul_nonpos_right ht hg)
  rw [max_eq_right ((le_max_left _ _).trans hm),sub_self,mul_zero,add_zero] at ha
  exact ⟨(le_max_left _ _).trans hm, le_antisymm hh ha⟩

/-- A winning label has at least the depth of a captured atom. -/
theorem compare (he : Probe.Spaced e) (hb : Best (loss e m) p.val u) (j k : J m) (a b : Y)
    (hg : 0 < gap p e b k) (hw : score e u (k,b) ≤ score e u (j,a)) : gap p e b k ≤ p.val a := by
  obtain ⟨hk,hk'⟩ := anchor he hb b k hg
  simp only [score,max_eq_left hk,neg_le_neg_iff,max_le_iff] at hw
  have hj : |(read u j).1 - e a| ≤ 3 := hw.2.trans (box hb k).2
  by_cases hjk : j = k
  · subst j
    by_cases h : b = a
    · subst a
      unfold gap
      linarith [min_le_left (q k-left p e b) (left p e b+p.val b-q k),
        min_le_right (q k-left p e b) (left p e b+p.val b-q k)]
    have ht := abs_sub_le (e b) (read u k).1 (e a)
    rw [abs_sub_comm (e b) (read u k).1] at ht
    linarith [he b a h,(box hb k).2]
  have hv : 0 ≤ (read u j).2 - (read u k).2 + p.val a - gap p e b k := by
    apply slope
    intro t ht ht'
    have hl := delta_bound (u := u) (p := p) (e := e) j t (fun i => if i = a then t else 0)
      (fun i => by
        by_cases hi : i = a
        · rw [if_pos hi,sub_le_iff_le_add]
          apply max_le <;> linarith [le_max_left |(read u j).1-e i| (read u j).2,
            le_max_right |(read u j).1-e i| (read u j).2]
        rw [if_neg hi,sub_nonpos]
        have h₁ := abs_sub_le (e i) (read u j).1 (e a)
        rw [abs_sub_comm (e i) (read u j).1] at h₁
        have hm := le_max_left |(read u j).1-e i| (read u j).2
        exact max_le hm (by linarith [he i a hi,(box hb j).2]))
    simp only [mul_ite,mul_zero,Fintype.sum_ite_eq'] at hl
    obtain ⟨x,hx⟩ := ends he p b k (h := (read u k).2 + -t)
      (by linarith [(box hb k).1]) (by linarith [(box hb k).2])
    have h := shift hb hjk t x
    change 0 ≤ _ + (risk (probes e k) p.val (x,(read u k).2 + -t) -
      risk (probes e k) p.val (read u k)) at h
    rw [hx,hk'] at h
    unfold line at h; linarith
  linarith [hw.1]

end ConvexReports.Approx.Relative
