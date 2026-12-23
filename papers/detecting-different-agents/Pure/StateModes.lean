import Pure.ControlledShear
import Mathlib.Tactic.Linarith

/-! Only positive lags matter for marker returns. The omitted lag-zero
coefficient permits two unequal latent dimensions. -/
namespace Controlled.State
open Finset Sharp Matrix

structure Modes (d : ℕ) where
  z : ℚ
  pos : 0 < d → 0 < z
  zero : d = 0 → z = 0
  op : Matrix (Fin d) (Fin d) ℚ
  vec : ℕ → Fin d → ℚ
  init : vec 0 = 1
  step : ∀ k, op *ᵥ vec k = vec (k+1)

variable {d e : ℕ}

def Modes.lag (a : Modes d) (k : ℕ) := a.z * (uniform d ⬝ᵥ a.vec k)

theorem realize (c p : Fin d → ℚ) (h : 0 < d → 0 < ∑ i, c i) :
    ∃ a : Modes d, ∀ k, a.lag k = ∑ i, c i * p i ^ k := by
  by_cases hd : 0 < d
  · let z := ∑ i, c i
    have nz : z ≠ 0 := (h hd).ne'
    let s : Spectrum d := ⟨fun i => c i * z⁻¹,p,by rw [← sum_mul]; exact mul_inv_cancel₀ nz⟩
    refine ⟨⟨z,h,by omega,s.D,s.vector,s.vector_zero hd,s.step hd⟩,fun k => ?_⟩
    simp only [Modes.lag,s.read_vector hd,Spectrum.moment,s,mul_sum]
    apply sum_congr rfl; intros; field_simp
  · have : IsEmpty (Fin d) := ⟨fun i => hd (Nat.zero_lt_of_lt i.isLt)⟩
    exact ⟨⟨0,by omega,fun _ => rfl,0,fun _ => 1,rfl,fun _ => Subsingleton.elim _ _⟩,fun k => by simp [Modes.lag]⟩

private theorem cut (d e : ℕ) (hd : d ≤ e) (he : 0 < e) :
    let w := weight (d+e)
    let s := (-1 : ℚ)^d
    (0 < d → 0 < ∑ i : Fin d, s * w (i.val+1)) ∧
    0 < ∑ i : Fin e, -(s * w (d+i.val+1)) := by
  intro w s
  have ps : s*s = 1 := by unfold s; rw [← mul_pow]; norm_num
  have ex : ∑ j ∈ range (d+1), w j = s * (d+e-1).choose d := by
    have eq := Int.alternating_sum_range_choose_eq_choose (m := d) (n := d+e-1)
    rw [show d+e-1+1=d+e by omega] at eq
    unfold w s weight; exact_mod_cast eq
  have all : ∑ j ∈ range (d+e+1), w j = 0 := by
    have eq := Int.alternating_sum_range_choose_of_ne (show d+e ≠ 0 by omega)
    unfold w weight; exact_mod_cast eq
  have l : ∑ i : Fin d, s*w (i.val+1) = ((d+e-1).choose d : ℚ) - s := by
    rw [sum_range_succ'] at ex
    rw [← mul_sum, Fin.sum_univ_eq_sum_range (fun j => w (j+1)) d]
    have a : w 0 = 1 := by simp [w,weight]
    rw [a] at ex; rw [eq_sub_of_add_eq ex,mul_sub,← mul_assoc,ps,one_mul,mul_one]
  constructor
  · intro hd'
    rw [l]
    by_cases o : e = 1
    · have := show d = 1 by omega
      subst d e; norm_num [s]
    have h := Nat.choose_le_choose d (show d+1 ≤ d+e-1 by omega)
    rw [Nat.choose_succ_self_right] at h
    have hh : 1 < ((d+e-1).choose d : ℚ) := by exact_mod_cast (show 1 < (d+e-1).choose d by omega)
    nlinarith [sq_nonneg (s-1)]
  · rw [sum_neg_distrib,← mul_sum,Fin.sum_univ_eq_sum_range (fun j => w (d+j+1)) e]
    rw [show d+e+1=d+1+e by omega,sum_range_add,ex] at all
    simp only [show ∀ j, d+1+j=d+j+1 from fun j => by omega] at all
    rw [eq_neg_of_add_eq_zero_right all,mul_neg,neg_neg,← mul_assoc,ps,one_mul]
    exact_mod_cast Nat.choose_pos (by omega : d ≤ d+e-1)

theorem factorial_lags (hd : d ≤ e) (he : 0 < e) :
    ∃ a : Modes d, ∃ b : Modes e, (∀ k, 0 < k → k < d+e → a.lag k = b.lag k) ∧
    |a.lag (d+e) - b.lag (d+e)| = ((d+e).factorial:ℚ) := by
  let w := weight (d+e)
  let s := (-1 : ℚ)^d
  obtain ⟨l,r⟩ := cut d e hd he
  obtain ⟨a,ha⟩ := realize (d := d) (fun i => s*w (i.val+1)) (fun i => i.val+1) l
  obtain ⟨b,hb⟩ := realize (d := e) (fun i => -(s*w (d+i.val+1))) (fun i => ((d+i.val+1 : ℕ) : ℚ)) (fun _ => r)
  have g (k) (p : 0 < k) (q : k ≤ d+e) : a.lag k - b.lag k =
      s * (if k = d+e then (-1 : ℚ)^(d+e) * (d+e).factorial else 0) := by
    have u := alternating q
    rw [sum_range_succ',Nat.cast_zero,zero_pow p.ne',mul_zero,add_zero,sum_range_add,
      ← Fin.sum_univ_eq_sum_range _ d,← Fin.sum_univ_eq_sum_range _ e] at u
    rw [ha,hb,← u,mul_add,mul_sum,mul_sum,sub_eq_add_neg,← sum_neg_distrib]
    simp only [w,Nat.cast_add,Nat.cast_one,neg_mul,neg_neg,mul_assoc]
  refine ⟨a,b,fun k p q => sub_eq_zero.mp (by rw [g k p q.le,if_neg q.ne,mul_zero]),?_⟩
  rw [g _ (by omega) le_rfl,if_pos rfl]
  simp [s,abs_mul,abs_pow]

theorem match_lags (hd : d ≤ e) (he : 0 < e) :
    ∃ a : Modes d, ∃ b : Modes e, (∀ k, 0 < k → k < d+e → a.lag k = b.lag k) ∧
    a.lag (d+e) ≠ b.lag (d+e) := by
  obtain ⟨a,b,h,g⟩ := factorial_lags hd he
  refine ⟨a,b,h,sub_ne_zero.mp (abs_pos.mp ?_)⟩
  rw [g]; positivity

#print axioms match_lags
end Controlled.State
