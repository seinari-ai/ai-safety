import Pure.TransportTelescope
import Pure.TransportPrefixSum

/-! Integrate the stopped joint capital against the paired seed law.
The step is averaged at each reached prefix, never conditioned on future seeds. -/
namespace TransportGame.Pool.Reserve
open Finset Real Crossing Physical
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G] [Nonempty G] {M H : ℕ}
  {P : G → D → ℝ} {y : D → ℝ}

theorem telescope_of_step (ref : D → Word (M*H+1)) (hm : 1 ≤ (M:ℝ)) (hH : 0 < H)
    (hP : ∀ g, P g ∈ stdSimplex ℝ D) (hy : y ∈ stdSimplex ℝ D) (feed : (Fin H → D) → ℕ → D) (η γ t z : ℝ)
    (step : ∀ h : Clock.History G D, h.length < H →
      avg (pair (joint (markedLaw M H y)) (iid y H)) (fun a =>
        let w := weight M P (learn η γ (aux ref (feed a.2) a.1))
        reach w h * ∑ o, w h o * capital ref y t (feed a.2) a.1 (o::h)) ≤
      avg (pair (joint (markedLaw M H y)) (iid y H)) (fun a =>
        let w := weight M P (learn η γ (aux ref (feed a.2) a.1))
        reach w h * capital ref y t (feed a.2) a.1 h)) :
    avg (joint (markedLaw M H y)) (fun x => avg (iid y H) (fun u =>
      let e := aux ref (feed u) x
      Clock.physical M P (learn η γ e) (fun h => if admissible x ∧ cleanPath x h ∧
        z + t^2 * total (pathBudget x) h ≤ t * (potential e h - potential (G:=G) e [] - total (gain e) h -
          total (pathDrift ref (feed u) y x) h) then 1 else 0) H [])) ≤ exp (-z) := by
  let A := Full D M H × (Fin H → D)
  let e := fun a : A => aux ref (feed a.2) a.1
  let p := fun a : A => (learn η γ (e a) : Clock.History G D → G → ℝ)
  let good := fun (a : A) (h : Clock.History G D) => admissible a.1 ∧ cleanPath a.1 h
  let L := fun (a : A) (h : Clock.History G D) => t * (potential (e a) h - potential (G:=G) (e a) [] - total (gain (e a)) h -
    total (pathDrift ref (feed a.2) y a.1) h) - t^2 * total (pathBudget a.1) h
  have v := pair_mem (joint_mem (marked_mem hm hH hy)) (show iid y H ∈ stdSimplex ℝ _ from joint_mem fun _ => hy)
  have hp (a h) : p a h ∈ stdSimplex ℝ G := (learn_mem _ _ _ _).1
  have init (a : A) : (@ite ℝ (good a []) (Classical.propDecidable _) (exp (L a [])) 0) ≤ 1 := by
    simp only [L,total,sub_self,mul_zero,exp_zero]; split <;> norm_num
  have eq (a : A) (h : Clock.History G D) : @ite ℝ (good a h) (Classical.propDecidable _) (exp (L a h)) 0 = capital ref y t (feed a.2) a.1 h := by
    unfold capital; dsimp only [good,L,e]; split_ifs <;> rfl
  have r := prefix_tail M H v hp hP hm good L z init (by simp_rw [eq]; exact step)
  rw [pair_avg] at r
  simp only [good,L,le_sub_iff_add_le,and_assoc] at r
  exact r

#print axioms telescope_of_step
end
end TransportGame.Pool.Reserve
