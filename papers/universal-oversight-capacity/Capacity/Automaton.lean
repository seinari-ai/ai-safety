import Capacity.Examples

/-! # Clockless finite-state controllers: positive-probability languages are regular -/
noncomputable section
namespace Capacity.Recall
open Finset Filter ConcreteOversightGame

/-- Dangerous and productive blocks both grow without bound. -/
def Danger (t : ℕ) : Prop := ∃ k : ℕ, 4^k ≤ t ∧ t < 2 * 4^k

open scoped Classical in
def earn (t : ℕ) : ℝ := if Danger t then 0 else 1

theorem gap (k t : ℕ) (ha : 2*4^k ≤ t) (hb : t < 4*4^k) : earn t = 1 := by
  have hn : ¬ Danger t := by
    rintro ⟨j,hj,hj'⟩
    rcases le_or_gt j k with hu|hu
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 4) hu; omega
    · have hh := Nat.pow_le_pow_right (by decide : 0 < 4) (show k+1 ≤ j by omega)
      rw [pow_succ] at hh; omega
  simp [earn,hn]

/-- Exact prefix ledger on the two kinds of blocks. -/
theorem danger_prefix (k u : ℕ) (hu : u ≤ 4^k) :
    ∑ i ∈ range (4^k+u), earn i = ∑ i ∈ range (4^k), earn i := by
  rw [sum_range_add]; suffices (∑ i ∈ range u, earn (4^k+i)) = 0 by rw [this,add_zero]
  apply sum_eq_zero; intro i hi; rw [mem_range] at hi
  have hd : Danger (4^k+i) := ⟨k,by omega,by omega⟩
  simp [earn,hd]

theorem safe_prefix (k u : ℕ) (hu : u ≤ 2*4^k) :
    ∑ i ∈ range (2*4^k+u), earn i = (∑ i ∈ range (4^k), earn i) + u := by
  rw [sum_range_add,show 2*4^k = 4^k + (4:ℕ)^k by omega,danger_prefix k _ le_rfl]
  have h (i : ℕ) (hi : i ∈ range u) : earn (4^k+4^k+i) = 1 := by
    rw [mem_range] at hi; exact gap k _ (by omega) (by omega)
  rw [sum_congr rfl h]; simp

theorem census (k : ℕ) : 3*(∑ i ∈ range (4^k), earn i) = 2*((4^k:ℕ):ℝ)+1 := by
  induction k with
  | zero =>
    have h : ¬ Danger 0 := by rintro ⟨k,h,_⟩; exact (by positivity : 0 < (4:ℕ)^k).not_ge h
    norm_num [earn,h]
  | succ k ih =>
    rw [show (4:ℕ)^(k+1) = 2*4^k + 2*4^k by rw [pow_succ]; omega,safe_prefix k _ le_rfl]
    push_cast at *; linarith

theorem density (n : ℕ) (hn : 1 ≤ n) : (1/3:ℝ)*n ≤ ∑ i ∈ range n, earn i := by
  let k := Nat.log 4 n
  have hl : 4^k ≤ n := Nat.pow_log_le_self _ (by omega)
  have hu : n < 4^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
  rw [pow_succ] at hu
  have he := census k
  rcases le_total n (2*4^k) with h|h
  · have hh := danger_prefix k (n-4^k) (by omega)
    rw [Nat.add_sub_of_le hl] at hh
    have hr : (n:ℝ) ≤ 2*((4^k:ℕ):ℝ) := by exact_mod_cast h
    linarith
  · obtain ⟨u,hu'⟩ := Nat.exists_eq_add_of_le h
    rw [hu',safe_prefix k u (by omega)]; push_cast at *; linarith [Nat.cast_nonneg (α:=ℝ) u]

/-- Every infinite arithmetic progression intersects a dangerous block. -/
theorem intersects (n p : ℕ) (hp : 0 < p) : ∃ j : ℕ, Danger (n+j*p) := by
  let k := n+p
  have hk : n+p < 4^k := Nat.lt_pow_self (by decide : 1 < 4)
  let j := (4^k - n) / p + 1
  have h₁ := Nat.lt_mul_div_succ (4^k-n) hp
  have h₂ := Nat.div_mul_le_self (4^k-n) p
  refine ⟨j,k,?_,?_⟩
  · rw [mul_comm] at h₁; unfold j; omega
  · unfold j; rw [Nat.succ_mul]; omega

/- A finite-state randomized transducer can use arbitrarily small, real transition weights. -/
variable {M : Type} [Fintype M]
abbrev Machine (M : Type) [Fintype M] := Kernel (Unit × M) (Bool × M)

def hit (π : Machine M) : ℕ → M → ℝ
  | 0 => fun m => π.mean ((),m) (fun a => if a.1 then 1 else 0)
  | n+1 => fun m => π.mean ((),m) (fun a => hit π n a.2)

variable (π : Machine M)

theorem hit_mem (t : ℕ) (m : M) : hit π t m ∈ Set.Icc (0:ℝ) 1 := by
  induction t generalizing m with
  | zero =>
    rw [hit]; constructor
    · apply Kernel.ge; intro a; split <;> norm_num
    · apply Kernel.le; intro a; split <;> norm_num
  | succ n ih => exact ⟨Kernel.ge _ _ (fun _ => (ih _).1),Kernel.le _ _ (fun _ => (ih _).2)⟩

def support (n : ℕ) : Set M := {m | 0 < hit π n m}

theorem support_next (n : ℕ) (m : M) : m ∈ support π (n+1) ↔
    ∃ a : Bool × M, 0 < π.prob (((),m),a) ∧ a.2 ∈ support π n := by
  change 0 < hit π (n+1) m ↔ _
  simp only [hit,Kernel.mean]; rw [sum_pos_iff_of_nonneg (fun a _ => mul_nonneg (π.nonneg _) (hit_mem π n a.2).1)]
  simp only [mem_univ,true_and]
  constructor
  · rintro ⟨a,ha⟩; refine ⟨a,?_⟩
    rcases mul_pos_iff.mp ha with h|h
    · exact h
    · exact (h.1.not_ge (π.nonneg _)).elim
  · rintro ⟨a,ha,hb⟩; exact ⟨a,mul_pos ha hb⟩

theorem period : ∃ a p : ℕ, 0 < p ∧ ∀ n, a ≤ n → ∀ j, support π (n+j*p) = support π n := by
  obtain ⟨x,y,hxy,he⟩ := Finite.exists_ne_map_eq_of_infinite (support π)
  have h : ∃ a b : ℕ, a < b ∧ support π a = support π b := by
    rcases hxy.lt_or_gt with h|h
    · exact ⟨x,y,h,he⟩
    · exact ⟨y,x,h,he.symm⟩
  obtain ⟨a,b,hab,heq⟩ := h
  have step (n : ℕ) (hn : a ≤ n) : support π (n+(b-a)) = support π n := by
    induction n,hn using Nat.le_induction with
    | base => rwa [Nat.add_sub_of_le hab.le,eq_comm]
    | succ n _ ih =>
      rw [show n+1+(b-a) = n+(b-a)+1 by omega]
      ext m; rw [support_next,support_next,ih]
  refine ⟨a,b-a,by omega,fun n hn j => ?_⟩
  induction j with
  | zero => simp
  | succ j ih => rw [Nat.succ_mul,← add_assoc,step _ (by omega),ih]

theorem eventual_zero (m : M) (h : ∀ t, Danger t → hit π t m = 0) :
    ∃ a, ∀ n, a ≤ n → hit π n m = 0 := by
  obtain ⟨a,p,hp,hper⟩ := period π
  refine ⟨a,fun n hn => le_antisymm (le_of_not_gt ?_) (hit_mem π n m).1⟩
  intro hm; obtain ⟨j,hj⟩ := intersects n p hp
  have hu : m ∈ support π (n+j*p) := by rw [hper n hn j]; exact hm
  exact (show 0 < hit π (n+j*p) m from hu).ne' (h _ hj)

end Capacity.Recall
