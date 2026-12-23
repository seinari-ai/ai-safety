import Pure.TransportRefineCount
import Pure.TransportEndpointRisk
import Pure.TransportCompensated

/-! A bounded-increment count potential concentrates at the mean count,
and its mean admits the same finite clock refinement as any Lipschitz test. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold Compensated
open scoped Classical
noncomputable section
variable {n N : ℕ} {p t : ℝ} {g : ℕ → ℝ}

theorem primitive_lip (hg : ∀ i, |g i| ≤ 1) : Lip (primitive g) := by
  intro i; simpa [primitive,sum_range_succ] using hg i

theorem deviation (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) {f : ℕ → ℝ} (l : Lip f) (n i : ℕ) :
    avg (iid (bit p) n) (fun x => exp (t*(f (i+cnt x)-run p n f i))) ≤ exp (2*(n*p)*t^2) := by
  have v (n : ℕ) : iid (bit p) n ∈ stdSimplex ℝ _ := joint_mem fun _ => valid hp
  induction n generalizing i with
  | zero => simp [run,cnt,iid,joint,avg]
  | succ n ih =>
    let F (b : Bool) := run p n f (i+(if b then 1 else 0))
    have m : avg (bit p) F = run p (n+1) f i := by simp [F,bit,avg,run,action]; ring
    have h : avg (bit p) (fun b => exp (t*(F b-run p (n+1) f i))) ≤ exp (2*p*t^2) := by
      rw [← m]
      have a := diff_mgf (valid hp) F t (fun a b => |hit true a-hit true b|) (by
        intro a b; cases a <;> cases b <;> simp [F,hit] <;> first | exact run_lip hp l n i | rw [abs_sub_comm]; exact run_lip hp l n i)
      refine a.trans ?_
      have r := Slots.cosh_mgf (p:=fun _ : Fin 1 => p) (fun _ => hp) ht
      simp only [Slots.mass,Slots.count,hits,Fin.sum_univ_one,Slots.rate] at r
      rw [marginal (fun _ : Fin 1 => valid hp) 0 (fun a => avg (joint (fun _ : Fin 1 => bit p)) (fun y => cosh (t*|hit true a-hit true (y 0)|)))] at r
      simp_rw [fun a => marginal (fun _ : Fin 1 => valid hp) 0 (fun b => cosh (t*|hit true a-hit true b|))] at r; exact r
    rw [iid_cons,Nat.cast_succ,show 2*((↑n+1)*p)*t^2 = 2*p*t^2+2*(n*p)*t^2 by ring,exp_add,mul_comm (exp (2*p*t^2))]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h (exp_pos _).le); rw [← avg_scale]; apply avg_le (valid hp); intro b
    rw [mul_comm]; refine le_trans ?_ (mul_le_mul_of_nonneg_left (ih (i+if b then 1 else 0)) (exp_pos _).le)
    rw [← avg_scale]; apply avg_le (v n); intro x; rw [count_cons,← Nat.add_assoc,← exp_add,exp_le_exp]; unfold F; linarith

theorem count_mgf (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) {f : ℕ → ℝ} (l : Lip f) (n : ℕ) :
    avg (iid (bit p) n) (fun x => exp (t*(f (cnt x)-run p n f 0))) ≤ exp (2*(n*p)*t^2) := by
  simpa only [Nat.zero_add] using deviation hp ht l n 0

theorem prefix_mgf (hp : p ∈ Set.Icc (0:ℝ) 1) (ht : |t| ≤ 1) (hg : ∀ i, |g i| ≤ 1) (h : N ≤ n) :
    avg (iid (bit p) n) (fun x => exp (t*(primitive g (prior x N)-run p N (primitive g) 0))) ≤ exp (2*(N*p)*t^2) := by
  rw [prior_law hp h (fun i => exp (t*(primitive g i-run p N (primitive g) 0)))]
  exact count_mgf hp ht (primitive_lip hg) N

#print axioms prefix_mgf
end
end TransportGame.Pool.Crossing
