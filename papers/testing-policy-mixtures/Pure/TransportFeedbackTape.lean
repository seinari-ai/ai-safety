import Pure.TransportRead
import Pure.TransportPhysical

/-! Detach the new live mark from arbitrary earlier feedback, and expose
the product of physical weights at the newest-first prefix endpoint. -/
namespace TransportGame.Pool.Physical
open Finset Function
open scoped Classical
noncomputable section
variable {G D Ω : Type} [Fintype G] [Fintype D] [Fintype Ω] {H j : ℕ} {y : D → ℝ}

theorem disintegrate (hy : y ∈ stdSimplex ℝ D) (feed : (Fin H → D) → ℕ → D)
    (hfeed : ∀ u (i : Fin H), feed u i.val = u i) (hj : j < H) (F : (ℕ → D) → D → ℝ)
    (hp : ∀ a b, (∀ k, k < j → a k=b k) → F a=F b) :
    avg (iid y H) (fun u => F (feed u) (feed u j)) = avg (iid y H) (fun u => avg y (F (feed u))) := by
  let i : Fin H := ⟨j,hj⟩
  have e (d : D) (u : Fin H → D) : F (feed (update u i d)) (feed (update u i d) j) = F (feed u) d := by
    have h : F (feed (update u i d)) = F (feed u) := by
      apply hp; intro k hk
      let l : Fin H := ⟨k,hk.trans hj⟩
      have ne : l ≠ i := fun eq => hk.ne (congrArg Fin.val eq)
      rw [hfeed _ l,hfeed _ l,update_of_ne ne]
    rw [h,hfeed _ i,update_self]
  unfold iid
  rw [← refresh (fun _ : Fin H => hy) i (fun u => F (feed u) (feed u j))]
  simp_rw [e]; simp only [avg,mul_sum]; rw [sum_comm]; exact sum_congr rfl fun u _ => sum_congr rfl fun d _ => mul_left_comm ..

def reach (w : List Ω → Ω → ℝ) : List Ω → ℝ
  | [] => 1
  | o::h => reach w h * w h o

theorem tree_succ (w : List Ω → Ω → ℝ) (k : ℕ) (f : List Ω → ℝ) (h : List Ω) :
    tree w f (k+1) h = tree w (fun s => ∑ o, w s o*f (o::s)) k h := by
  induction k generalizing h with
  | zero => rfl
  | succ n ih =>
    rw [tree]
    conv_rhs => rw [tree]
    simp only [ih]

theorem tree_prefix (w : List Ω → Ω → ℝ) (k : ℕ) (f : List Ω → ℝ) :
    tree w f k [] = ∑ u : Fin k → Ω, reach w (List.ofFn u) * f (List.ofFn u) := by
  induction k generalizing f with
  | zero => simp [tree,reach]
  | succ k ih =>
    rw [tree_succ,ih,← (Fin.consEquiv (fun _ : Fin (k+1) => Ω)).sum_comp,Fintype.sum_prod_type]
    simp only [mul_sum,Fin.consEquiv_apply,List.ofFn_succ,Fin.cons_zero,Fin.cons_succ,reach,mul_assoc]
    rw [sum_comm]

variable {p : Clock.History G D → G → ℝ} {P : G → D → ℝ}

theorem physical_succ (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (M k : ℕ) (f : Clock.History G D → ℝ) :
    Clock.physical M P p f (k+1) [] = Clock.physical M P p (fun h => ∑ o, weight M P p h o*f (o::h)) k [] := by
  rw [compile hp hP,compile hp hP,tree_succ]

theorem physical_prefix (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (M k : ℕ) (f : Clock.History G D → ℝ) :
    Clock.physical M P p f k [] = ∑ u : Fin k → Option (G × D), reach (weight M P p) (List.ofFn u)*f (List.ofFn u) := by
  rw [compile hp hP,tree_prefix]

#print axioms disintegrate
#print axioms physical_prefix
#print axioms physical_succ
end
end TransportGame.Pool.Physical
