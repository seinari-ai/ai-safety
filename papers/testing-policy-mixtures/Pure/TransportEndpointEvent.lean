import Pure.TransportViableNoise
import Pure.TransportClockPull
import Pure.TransportIdealReserve
import Pure.TransportEndpoint

/-! Take the existential endpoint over all simplex exposures *before*
integrating out the auxiliary tapes. This gives one common majorant for
all learner histories, feedback and reserve seeds. -/
namespace TransportGame.Pool.OneRow
open Finset Real Crossing Compensated Physical Reserve Categorical
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] [Nonempty G] {M T n : ℕ}
    {P : G → D → ℝ} {y : D → ℝ} {z ε : ℝ}

def goal (G D : Type) [Fintype G] [Fintype D] (T : ℕ) (z ε : ℝ) :=
  Pool.signal (Fintype.card D) ε T / 4096 - endpointNoise (Fintype.card G) T z

def low (M T : ℕ) (z ε : ℝ) (P : G → D → ℝ) (y : D → ℝ) (x : D → Bin n) :=
  ∃ m : G → ℝ, (∀ g, 0 ≤ m g) ∧ (∑ g, m g = T) ∧
    (∑ i, Crossing.score (intensity M) (nullCount n y i) (x i) (slot ((M:ℝ)^2) P m i)) ≤ goal G D T z ε

def words (M n : ℕ) (D : Type) [Fintype D] [DecidableEq D] := joint (fun _ : D => iid (bit (1/(M:ℝ)^2)) n)

theorem low_bound (hm : 1 ≤ (M:ℝ)) (hd : (Fintype.card D:ℝ) ≤ M) (hk : (Fintype.card G:ℝ) ≤ T)
    (hz : 1 ≤ z) (ht : z ≤ T) (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D) (he : 0 < ε)
    (far : ∀ q ∈ stdSimplex ℝ G, ε ≤ tv (fun i => ∑ g, q g*P g i) y)
    (mesh : (Fintype.card D:ℝ)/(M:ℝ)^2 ≤ T*ε) :
    avg (joint (refLaw M (M*T) y)) (fun ref => avg (words M (M*(M*T)) D) (fun t =>
      if low M T z ε P y (fun i => (ref i,t i)) then 1 else 0)) ≤ 2*exp (-z) := by
  let n := M*(M*T)
  let A := low (n:=n) M T z ε P y
  have pick (x : D → Bin n) : ∃ m : G → ℝ, (∀ g, 0 ≤ m g) ∧ (∑ g, m g = T) ∧
      (A x → (∑ i, Crossing.score (intensity M) (nullCount n y i) (x i) (slot ((M:ℝ)^2) P m i)) ≤ goal G D T z ε) := by
    by_cases a : A x
    · obtain ⟨m,u,v,l⟩ := a; exact ⟨m,u,v,fun _ => l⟩
    · let i := Classical.choice (inferInstance : Nonempty G)
      exact ⟨fun j => if j=i then T else 0,fun j => by dsimp only; split <;> positivity,by simp,fun l => (a l).elim⟩
  choose m u v l using pick
  have eq : (M:ℝ)^2*T = (n:ℝ) := by unfold n; push_cast; ring
  have r : reference ((M:ℝ)^2) T y = nullCount n y := by funext i; rw [reference,nullCount,← mul_assoc,eq]
  have b := Crossing.endpoint (one_le_pow₀ (n:=2) hm) hk hz ht hP hy he far
    (by rw [eq,Nat.floor_natCast] : ⌊(M:ℝ)^2*T⌋₊ ≤ n) (by nlinarith) mesh m u v
  dsimp only at b; rw [r] at b
  have p : intensity M ∈ Set.Icc (0:ℝ) (1/2) := ⟨by unfold intensity; positivity,one_div_le_one_div_of_le (by norm_num) (by nlinarith)⟩
  have q : 1/(M:ℝ)^2 = 2*intensity M := by unfold intensity; ring
  unfold words; rw [pair_joint _ _ (fun x => if A x then 1 else 0)]; simp_rw [q]
  refine le_trans (avg_le (joint_mem (fun i => raw_mem p n (nullCount n y i))) (fun x => ?_)) b
  split_ifs with a j <;> first | norm_num1; done | exact (j (l x a)).elim

#print axioms low_bound
end
end TransportGame.Pool.OneRow
