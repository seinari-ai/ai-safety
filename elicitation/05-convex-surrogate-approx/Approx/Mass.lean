import Approx.Tent
import ConvexReports.Gap

/-! # Regret transfer for the tent, including points outside the simplex -/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Tent
open Targets

variable {X Y : Type*} [Fintype X] [Nonempty X] [Fintype Y] {e : Option X ≃ Y} {p : Law Y}

def val (e : Option X ≃ Y) (p : Law Y) : Option X → ℝ
  | none => p.val (e none) + avg X * ∑ i : X, p.val (e (some i))
  | some i => p.val (e (some i))

omit [Nonempty X] in
theorem ordinary_mass (e : Option X ≃ Y) (p : Law Y) :
    p.val (e none) + ∑ i : X, p.val (e (some i)) = 1 := by
  rw [← Fintype.sum_option (fun a => p.val (e a)),e.sum_comp,p.property.2]

theorem val_bounds (e : Option X ≃ Y) (p : Law Y) (a : Option X) :
    p.val (e a) ≤ val e p a ∧ val e p a ≤ p.val (e a) + avg X ∧ val e p a ≤ 1 := by
  have havg : 0 ≤ avg X := one_div_nonneg.mpr size_pos.le
  have ha : avg X ≤ 1 := one_div_le_one_div_of_le one_pos (show 1 ≤ size X from by
    unfold size; exact_mod_cast Fintype.card_pos (α := X)) |>.trans_eq (by simp)
  cases a with
  | some i => exact ⟨le_rfl,le_add_of_nonneg_right havg,Gate.prob _ _⟩
  | none =>
    have hs := ordinary_mass e p
    have hn := sum_nonneg (s := univ) (fun i : X => fun _ => p.property.1 (e (some i)))
    rw [val]
    refine ⟨le_add_of_nonneg_right (mul_nonneg havg hn),add_le_add_right ?_ _,?_⟩
    · exact mul_le_of_le_one_right havg (by linarith [p.property.1 (e none)])
    linarith [mul_le_of_le_one_left hn ha]

theorem risk_eq (e : Option X ≃ Y) (p : Law Y) (u : Space X) :
    risk (loss e) p.val u = 2 * max 0 (-apex u) - ∑ j, wt u j * val e p j := by
  simp only [risk,loss,mul_sub,sum_sub_distrib,← sum_mul,p.property.2,one_mul]
  rw [← e.sum_comp (fun y => p.val y * win u (e.symm y)), Fintype.sum_option,Fintype.sum_option]
  simp only [Equiv.symm_apply_apply,win,wt,val,mul_add,add_mul,sum_add_distrib,
    ← sum_mul,← mul_sum]
  have he : avg X = depth u + apex u * avg X := by
    rw [apex,sub_mul,one_mul,mul_right_comm,mass,one_mul]; ring
  simp_rw [mul_comm (p.val (e (some _))) (u.val _)]
  linarith [congrArg (· * (∑ i, p.val (e (some i)))) he]

def site [Nontrivial X] : Option X → Space X
  | none => 0
  | some i => vertex i

theorem risk_site [Nontrivial X] (e : Option X ≃ Y) (p : Law Y) (j : Option X) :
    risk (loss e) p.val (site j) = -val e p j := by
  cases j with
  | none =>
    rw [risk_eq,Fintype.sum_option]
    simp [site,wt,apex,depth]
  | some i =>
    simp only [risk,loss,site,apex_vertex,neg_zero,max_self,mul_zero,zero_sub,mul_neg,
      sum_neg_distrib]
    rw [← e.sum_comp (fun y => p.val y * win (vertex i) (e.symm y)),Fintype.sum_option]
    have hh (j : X) : win (vertex i) (some j) = if i = j then 1 else 0 := by
      simp [win,vertex]
    have hh' : win (vertex i) none = 0 := apex_vertex i
    simp [hh,hh',val]

def bill (e : Option X ≃ Y) (p : Law Y) (u : Space X) (b j : Option X) :=
  (if j = none then 2 * max 0 (-apex u) else 0) + wt u j * (val e p b - val e p j)

theorem sum_bill (e : Option X ≃ Y) (p : Law Y) (u : Space X) (b : Option X) :
    ∑ j, bill e p u b j = risk (loss e) p.val u + val e p b := by
  simp only [risk_eq,bill,mul_sub,sum_add_distrib,sum_sub_distrib,← sum_mul,total,
    sum_ite_eq',mem_univ,if_true]; ring

theorem bill_nonneg (u : Space X) {b : Option X} (hb : b ∈ winners (val e p)) (j : Option X) :
    0 ≤ bill e p u b j := by
  have h := sub_nonneg.mpr (hb j)
  cases j with
  | some i => exact add_nonneg (by simp) (mul_nonneg (wt_pos _ _) h)
  | none =>
    have he : val e p b - val e p none ≤ 2 := by
      linarith [(val_bounds e p b).2.2,(val_bounds e p none).1,p.property.1 (e none)]
    simp only [bill,if_true,wt]
    rcases le_total 0 (apex u) with hu|hu
    · exact add_nonneg (by positivity) (mul_nonneg hu h)
    linarith [mul_le_mul_of_nonpos_left he hu, le_max_right 0 (-apex u)]

theorem transfer (u : Space X) {b : Option X} (hb : b ∈ winners (val e p))
    {i : Option X} (hi : i ∈ winners (wt u)) :
    avg (Option X) * (val e p b - val e p i) ≤ risk (loss e) p.val u + val e p b := by
  have hw : avg (Option X) ≤ wt u i := by
    have h := sum_le_sum (s := univ) (fun j _ => hi j)
    rw [total,sum_const,card_univ,nsmul_eq_mul] at h
    exact (div_le_iff₀' size_pos).mpr h
  rw [← sum_bill]
  refine le_trans ?_ (single_le_sum (fun j _ => bill_nonneg u hb j) (mem_univ i))
  exact (mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (hb i))).trans
    (le_add_of_nonneg_left (by split <;> positivity))

end ConvexReports.Approx.Tent
