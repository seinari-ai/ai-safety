import Pure.TransportTelescope
import Pure.TransportPrefixSum

/-! At a fixed marked reserve, the learner sees the supplier history but
not the feedback tape. Refresh the next feedback label under the entire
weighted prefix, keeping the earlier labels for the continuation value. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Physical Function
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [Fintype G] {M H : ℕ}

theorem step_weight {p : Clock.History G D → G → ℝ} {P : G → D → ℝ}
    (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (M : ℕ) (h : Clock.History G D) (f : Option (G × D) → ℝ) :
    Clock.step M P p h f = ∑ o, weight M P p h o * f o :=
  Physical.compile hp hP M (fun k => f (k.headD none)) 1 h

variable [Nonempty G]

theorem fresh_step (ref : D → Word (M*H+1)) (y : D → ℝ) (t : ℝ) (P : G → D → ℝ) (η γ : ℝ)
    (hy : y ∈ stdSimplex ℝ D) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (feed : (Fin H → D) → ℕ → D) (hfeed : ∀ u (i : Fin H), feed u i.val = u i)
    (x : Full D M H) (h : Clock.History G D) (hj : h.length < H) :
    avg (iid y H) (fun u => reach (weight M P (learn η γ (aux ref (feed u) x))) h *
      ∑ o, weight M P (learn η γ (aux ref (feed u) x)) h o * capital ref y t (feed u) x (o::h)) =
    avg (iid y H) (fun u => reach (weight M P (learn η γ (aux ref (feed u) x))) h *
      avg y (fun d => Clock.step M P (learn η γ (aux ref (feed u) x)) h
        (fun o => capital ref y t (update (feed u) h.length d) x (o::h)))) := by
  have ex : ∃ d, 0 < y d := by by_contra! e; linarith [sum_nonpos (s:=univ) (fun d _ => e d),hy.2]
  let p : Clock.History G D → G → ℝ := learn η γ (aux ref (fun _ => ex.choose) x)
  have hp (k) : p k ∈ stdSimplex ℝ G := (learn_mem ..).1
  have eq (u) : learn η γ (aux ref (feed u) x) = p := by
    funext k; exact learn_congr η γ k (fun _ => rfl) (fun _ _ => rfl)
  simp_rw [eq,step_weight hp hP,avg_scale,avg_sum,avg_scale]
  simp_rw [fresh_capital ref y t (x:=x) hy feed hfeed h hj]

#print axioms step_weight
#print axioms fresh_step
end
end TransportGame.Pool.Reserve
