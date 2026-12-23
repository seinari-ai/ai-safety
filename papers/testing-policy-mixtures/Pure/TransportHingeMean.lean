import Pure.TransportHeavy
import Pure.TransportTie

/-! The independent padded reference, fair tie, and supplied tape give
exactly the clock-area ideal, including ties and zero-length bins. -/
namespace TransportGame.Pool.Crossing
open Finset Real Threshold
open scoped Classical
noncomputable section
variable {n j V N : ℕ} {p : ℝ}

abbrev Bin (n : ℕ) := Sample n (n+1)

def setup (p : ℝ) (n V : ℕ) := law p (Slots.tie n V p) n

theorem setup_mem (hp : p ∈ Set.Icc (0:ℝ) 1) (n V : ℕ) : setup p n V ∈ stdSimplex ℝ _ :=
  law_mem hp (Slots.tie_valid hp n V)

theorem jump_mean (hp : p ∈ Set.Icc (0:ℝ) 1) (hv : V ≤ n) (hj : j ≤ n) :
    avg (setup p n V) (fun x => jump x.2 (cnt x.1) j) = trial j V p := by
  rw [setup,law,pair_avg,commute]
  let d (a b : ℕ) : ℝ := if b ≤ a then 1 else -1
  have e (a b : ℕ) : (d a b+d a (b+1))/2 = cmp a b := by
    unfold d cmp; simp only [Nat.cast_lt]; split_ifs <;> first | norm_num1; done | omega
  have h (x : Word n) : avg (Slots.mass (Slots.tie n V p)) (fun y => jump x (cnt y) j) =
      avg (iid (bit p) V) (fun y => cmp (prior x j) (cnt y)) := by
    unfold jump; rw [Slots.tie_count p hv (d (prior x j))]; simp_rw [e]
  simp_rw [h]; rw [prior_law hp hj (fun a => avg (iid (bit p) V) (fun y => cmp a (cnt y)))]
  simp only [count_nat,trial]

theorem unbiased (hp : p ∈ Set.Icc (0:ℝ) 1) (hv : V ≤ n) (hn : N ≤ n) :
    avg (setup p n V) (fun x => realized p V x N) = clockArea N V p := by
  simp_rw [fun x : Bin n => realized_sum hp.1 x V N hv hn]; rw [avg_scale]
  have e (k : ℕ) (h : k ≤ n) : avg (setup p n V) (fun x => ∑ j ∈ range k, jump x.2 (cnt x.1) j) = ∑ j ∈ range k, trial j V p := by
    rw [show avg (setup p n V) (fun x => ∑ j ∈ range k, jump x.2 (cnt x.1) j) =
        ∑ j ∈ range k, avg (setup p n V) (fun x => jump x.2 (cnt x.1) j) by simp only [avg,mul_sum]; rw [sum_comm]]
    exact sum_congr rfl fun j hj => jump_mean hp hv ((mem_range.mp hj).le.trans h)
  rw [clockArea,← e _ hn,← e _ hv]; simp only [avg,mul_sub,sum_sub_distrib]

variable {D : Type} {s T : ℝ}

theorem light_ready (hp : p ∈ Set.Icc (0:ℝ) 1) (V : D → ℕ) (hv : ∀ i, V i ≤ n) (hn : ⌊s*T⌋₊ ≤ n) :
    LightMGF (fun i => setup p n (V i)) (arr p V) V p s T := by
  intro i N h l t ht
  have e := area_mgf (n:=n) hp (Slots.tie_valid hp n (V i)) (by rw [Slots.tie_rate _ (hv i)]; linarith) ht (V i) N
  change avg (setup p n (V i)) (fun x => exp (t*(realized p (V i) x N-clockArea N (V i) p))) ≤ _
  rw [← unbiased hp (hv i) (h.trans hn)]; exact e

#print axioms unbiased
#print axioms light_ready
end
end TransportGame.Pool.Crossing
