import Pure.TransportRetained

/-! A selector on uncolored paths need not be measurable from the retained
path. Maximize over the finite original image *after* random thinning. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold
open scoped Classical
noncomputable section
variable {D : Type} [Fintype D] [DecidableEq D] {n : ℕ} {p : ℝ} {V : D → ℕ}

def physicalScore (p : ℝ) (V : D → ℕ) (i : D) (x : Bin n) := score p (V i) x

theorem raw_mem (hp : p ∈ Set.Icc (0:ℝ) (1/2)) (n V : ℕ) : raw p n V ∈ stdSimplex ℝ _ :=
  pair_mem (Slots.valid_mass (Slots.tie_valid ⟨hp.1,by linarith [hp.2]⟩ n V)) (joint_mem fun _ => valid ⟨by linarith [hp.1],by linarith [hp.2]⟩)

def aux (n : ℕ) (D : Type) [Fintype D] := joint (fun _ : D => Reserve.fair n)

theorem transfer (hp : p ∈ Set.Icc (0:ℝ) (1/2)) (R L : (D → Bin n) → (D → Bin n) → ℝ) (c : ℝ)
    (eq : ∀ x, L x x = avg (aux n D) (fun u => R (fun i => retain (x i) (u i)) x))
    (bound : ∀ τ : (D → Bin n) → D → Bin n, avg (joint (fun i => setup p n (V i))) (fun y => exp (R y (τ y))) ≤ c) :
    avg (joint (fun i => raw p n (V i))) (fun x => exp (L x x)) ≤ c := by
  choose τ _ best using fun y => univ.exists_max_image (R y) univ_nonempty
  have h := bound τ
  rw [← retain_law] at h
  have v : aux n D ∈ stdSimplex ℝ _ := joint_mem fun _ => Reserve.fair_mem
  refine le_trans ?_ h; apply avg_le (joint_mem (fun i => raw_mem hp n (V i))); intro x
  rw [eq]; refine (exp_mean v _).trans ?_; apply avg_le v; intro u
  exact exp_le_exp.mpr (best _ x (mem_univ _))

theorem thinning_sum (hp : 0 ≤ p) (x : D → Bin n) (N : D → ℕ) (hn : ∀ i, N i ≤ n) (hv : ∀ i, V i ≤ n)
    (a b : D → ℝ) :
    avg (aux n D) (fun c => ∑ i, (a i-b i * arr p V i (retain (x i) (c i)) (N i))) =
      ∑ i, (a i-b i * physicalScore p V i (x i) (N i)) := by
  rw [avg_sum]; refine sum_congr rfl fun i _ => ?_
  rw [aux,marginal (fun _ : D => Reserve.fair_mem (n:=n)) i (fun c => a i-b i * arr p V i (retain (x i) c) (N i))]
  have sub (w f g : Word n → ℝ) : avg w (fun u => f u-g u) = avg w f - avg w g := by simp [avg,mul_sub,sum_sub_distrib]
  rw [sub,avg_const Reserve.fair_mem,avg_scale]; unfold arr physicalScore; rw [retain_mean hp _ _ _ (hn i) (hv i)]

theorem thin_charge (hp : 0 ≤ p) (x : D → Bin n) (N : D → ℕ) (hn : ∀ i, N i ≤ n) (hv : ∀ i, V i ≤ n) :
    avg (aux n D) (fun c => charge p V (arr p V) (fun i => retain (x i) (c i)) N) =
      charge p V (physicalScore p V) x N := by
  have e := thinning_sum hp x N hn hv (fun i => if p*V i ≤ 1 then 0 else clockArea (N i) (V i) p)
    (fun i => if p*V i ≤ 1 then 0 else 1)
  simpa only [ite_mul,zero_mul,one_mul,ite_sub_ite,sub_self,charge] using e

theorem thin_deficit {η : ℝ} (hp : 0 ≤ p) (x : D → Bin n) (N : D → ℕ) (hn : ∀ i, N i ≤ n) (hv : ∀ i, V i ≤ n) :
    avg (aux n D) (fun c => deficit η p V (arr p V) (fun i => retain (x i) (c i)) N) =
      deficit η p V (physicalScore p V) x N := by
  have e := thinning_sum hp x N hn hv (fun i => if p*V i ≤ 1 then (η-η^2/2)*clockArea (N i) (V i) p else 0)
    (fun i => if p*V i ≤ 1 then η else 0)
  simpa only [ite_mul,zero_mul,one_mul,ite_sub_ite,sub_self,deficit] using e

#print axioms transfer
#print axioms thin_deficit
end
end TransportGame.Pool.Crossing
