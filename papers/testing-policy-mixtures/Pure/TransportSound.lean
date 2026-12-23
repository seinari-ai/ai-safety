import Pure.TransportPathRisk

/-! The full one-row cap reduced to the joint insertion/deletion telescope. -/
namespace TransportGame.Pool.OneRow
open Real Physical Reserve Categorical
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] [Nonempty G] {M T : ℕ}
  {P : G → D → ℝ} {y : D → ℝ} {z ε : ℝ}

def compensated (G D : Type) [Fintype D] [DecidableEq D] [Fintype G] [Nonempty G] :=
  ∀ {M T : ℕ} {P : G → D → ℝ} {y : D → ℝ} {z : ℝ}, 1 ≤ (M:ℝ) → 1 ≤ z → z ≤ T →
  (∀ g, P g ∈ stdSimplex ℝ D) → y ∈ stdSimplex ℝ D →
  ∀ (feed : (Fin (M*T) → D) → ℕ → D), (∀ u (i : Fin (M*T)), feed u i.val = u i) →
  ∀ ref : D → Crossing.Word (M*(M*T)+1),
    avg (joint (markedLaw M (M*T) y)) (fun x => avg (iid y (M*T)) (fun u =>
      Clock.physical M P (learn (eta T) (gamma G T z) (aux ref (feed u) x))
        (Slots.mark (jumpRisk M T z y ref (feed u) x)) (M*T) [])) ≤ exp (-z)

private theorem given_bound (hm : 4 ≤ (M:ℝ)) (hz : 1 ≤ z) (ht : z ≤ T)
    (price : funded (Fintype.card G) (Fintype.card D) ε T z)
    (hd : (Fintype.card D:ℝ) ≤ M) (mesh : (Fintype.card D+T+1:ℝ)*T/M ≤ exp (-z))
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D) (ref : D → Crossing.Word (M*(M*T)+1))
    (feed : (Fin (M*T) → D) → ℕ → D) (hfeed : ∀ u (i : Fin (M*T)), feed u i.val = u i) (joint_tail : compensated G D) :
    avg (joint (markedLaw M (M*T) y)) (given M T z feed P y ref) ≤
      lowRate M T z ε P y ref+allowance M T (Fintype.card D) z+exp (-z) := by
  have m : 1 ≤ (M:ℝ) := by linarith
  have v : iid y (M*T) ∈ stdSimplex ℝ _ := joint_mem fun _ => hy
  have a := joint_tail m hz ht hP hy feed hfeed ref
  rw [Threshold.commute] at a
  let p := fun (u : Fin (M*T) → D) (x : Full D M (M*T)) => (learn (eta T) (gamma G T z) (aux ref (feed u) x) : Clock.History G D → G → ℝ)
  have hp (u x h) : p u x h ∈ stdSimplex ℝ G := (learn_mem _ _ _ _).1
  unfold given; rw [Threshold.commute]
  refine le_trans (avg_le v (fun u => fixed_feedback hm hz ht price hd mesh hP hy ref (feed u) (hp u))) ?_
  rw [expectation,avg_const v]; exact add_le_add_right a _

private theorem allowance_le {d : ℕ} (hm : 4 ≤ (M:ℝ)) (mesh : (d+T+1:ℝ)*T/M ≤ exp (-z)) :
    allowance M T d z ≤ 61*exp (-z) := by
  have mp : 0 < (M:ℝ) := by linarith
  have d0 : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have t0 : 0 ≤ (T:ℝ) := Nat.cast_nonneg _
  have a : ((M*T:ℕ):ℝ)/(4*(M:ℝ)^3) ≤ (T:ℝ)/M := by
    rw [Nat.cast_mul]; field_simp; nlinarith [mul_le_mul_of_nonneg_right hm t0]
  have e : 2*(d+1:ℝ)*((M*T:ℕ):ℝ)/M^2 = 2*(d+1:ℝ)*T/M := by rw [Nat.cast_mul]; field_simp
  have b : (d+1:ℝ)*T/M ≤ exp (-z) := le_trans (by gcongr; linarith) mesh
  have c : (T:ℝ)/M ≤ exp (-z) := le_trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left t0 (by linarith : (1:ℝ) ≤ d+1)) mp.le) b
  unfold allowance small; rw [e,show 2*(d+1:ℝ)*T/M = 2*((d+1:ℝ)*T/M) by ring,show 2*(T:ℝ)/M = 2*((T:ℝ)/M) by ring]; linarith only [a,b,c,exp_pos (-z)]

theorem sound_of_compensated (he : 0 < ε) (joint_tail : compensated G D) : sound G D ε := by
  intro M T z hm hz ht hk price hd mesh tvmesh feed hfeed P y hP hy far
  have m : 1 ≤ (M:ℝ) := by linarith
  have a := low_bound m hd hk hz ht hP hy he far tvmesh
  have v := joint_mem (ref_mem m (M*T) y)
  refine le_trans (avg_le v (fun ref => given_bound hm hz ht price hd mesh hP hy ref feed hfeed joint_tail)) ?_
  rw [expectation,expectation,avg_const v,avg_const v]
  change avg _ (lowRate M T z ε P y) ≤ _ at a
  linarith only [a,allowance_le hm mesh]

#print axioms sound_of_compensated
end
end TransportGame.Pool.OneRow
