import Pure.TransportPathUnion

/-! Union bound conditional on the reference and feedback. The joint
exponential tail is integrated last, after restoring random feedback. -/
namespace TransportGame.Pool.OneRow
open Finset Real Crossing Physical Reserve Categorical
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] {M T : ℕ}
  {P : G → D → ℝ} {y : D → ℝ} {z ε : ℝ}

def small (M T d : ℕ) (z : ℝ) := 3*exp (-z)+2*(d+1:ℝ)*((M*T:ℕ):ℝ)/M^2

def allowance (M T d : ℕ) (z : ℝ) := small M T d z + exp (-z)+(exp (-z)+2*(T:ℝ)/M)+
  (((M*T:ℕ):ℝ)/(4*(M:ℝ)^3)+2*exp (-z)+2*(d+1:ℝ)*T/M)

theorem seeds (hm : 4 ≤ (M:ℝ)) (hz : 1 ≤ z) (ht : z ≤ T)
    (price : funded (Fintype.card G) (Fintype.card D) ε T z)
    (hd : (Fintype.card D:ℝ) ≤ M) (mesh : (Fintype.card D+T+1:ℝ)*T/M ≤ exp (-z))
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D) (ref : D → Word (M*(M*T)+1))
    (fb : ℕ → D) (x : Full D M (M*T)) {p : Clock.History G D → G → ℝ} (hp : ∀ h, p h ∈ stdSimplex ℝ G) :
    let e := Reserve.aux ref fb x
    let w := fun f => Clock.physical M P p f (M*T) []
    w (fun h => pass G T z (total (gain e) h)) ≤ lowRate M T z ε P y ref + small M T (Fintype.card D) z+
      Slots.mark (high M T z y ref) x + w (Slots.mark (issue T x)) +
      w (Slots.mark (fun h => budget G M (M*T) z ≤ total (pathDrift ref fb y x) h)) +
      w (Slots.mark (jumpRisk M T z y ref fb x)) := by
  have m : 1 ≤ (M:ℝ) := by linarith
  dsimp only
  refine (mono m hp hP (path_cover hm hz ht price hd mesh P y ref fb x p) (M*T) []).trans ?_
  rw [add hp hP,add hp hP,add hp hP,add hp hP,add hp hP,unit m hp hP]
  apply add_le_add_left; apply add_le_add_left; apply add_le_add_left; apply add_le_add_left
  refine (add_le_add (poor_bound m hd hz ht hP hy ε ref fb x hp)
    (surprise_tail hm hp hP (gradAt (Reserve.aux ref fb x)) (fun i j => grad_abs _ _) hz ht)).trans_eq ?_
  unfold small; ring

theorem fixed_feedback (hm : 4 ≤ (M:ℝ)) (hz : 1 ≤ z) (ht : z ≤ T)
    (price : funded (Fintype.card G) (Fintype.card D) ε T z)
    (hd : (Fintype.card D:ℝ) ≤ M) (mesh : (Fintype.card D+T+1:ℝ)*T/M ≤ exp (-z))
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D) (ref : D → Word (M*(M*T)+1))
    (fb : ℕ → D) {p : Full D M (M*T) → Clock.History G D → G → ℝ} (hp : ∀ x h, p x h ∈ stdSimplex ℝ G) :
    avg (joint (markedLaw M (M*T) y)) (fun x => Clock.physical M P (p x)
      (fun h => pass G T z (total (gain (Reserve.aux ref fb x)) h)) (M*T) []) ≤
      lowRate M T z ε P y ref + allowance M T (Fintype.card D) z +
      avg (joint (markedLaw M (M*T) y)) (fun x => Clock.physical M P (p x)
        (Slots.mark (jumpRisk M T z y ref fb x)) (M*T) []) := by
  have m : 1 ≤ (M:ℝ) := by linarith
  have u : 0 < T := by exact_mod_cast (zero_lt_one.trans_le (hz.trans ht))
  have hh : 0 < M*T := Nat.mul_pos (by exact_mod_cast (zero_lt_one.trans_le m)) u
  have v := joint_mem (marked_mem m hh hy)
  have a := init_upper m hh hy hz ht (gradients ref) (fun i j => grad_abs _ _) (by push_cast; field_simp; exact le_rfl)
  have b := physical_clean m u hy hP hp ht
  have c := physical_drift ref fb m u hd hy hP hp hz
  refine (avg_le v (fun x => seeds hm hz ht price hd mesh hP hy ref fb x (hp x))).trans ?_
  rw [expectation,expectation,expectation,expectation,avg_const v]
  apply add_le_add_left
  refine (add_le_add (add_le_add (add_le_add le_rfl a) b) c).trans_eq ?_
  unfold allowance; ring

#print axioms fixed_feedback
end
end TransportGame.Pool.OneRow
