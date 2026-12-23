import Pure.TransportViable
import Pure.TransportLight

/-! Compare directly with independent symbol words, conditional on fixed auxiliary tapes. -/
namespace TransportGame.Pool.Clock
open Finset Crossing
open scoped Classical
noncomputable section
variable {G D : Type} [Fintype G] [Fintype D] {M T : ℕ} {P : G → D → ℝ} {p : History G D → G → ℝ}

theorem pull [de : DecidableEq D] (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (hm : 1 ≤ (M:ℝ)) (hd : (Fintype.card D:ℝ) ≤ M) (f : History G D → ℝ) (hf : ∀ h, f h ∈ Set.Icc (0:ℝ) 1)
    (H : ℕ) (C : (D → Word (M*H)) → ℝ) (hc : ∀ x, 0 ≤ C x)
    (bound : ∀ x h, Viable M P p H x h → h.length = H → f h ≤ C (fun i j => x (i,j))) :
    physical M P p f H [] ≤ avg (joint (fun _ : D => iid (bit (1/(M:ℝ)^2)) (M*H))) C +
      2*(Fintype.card D + 1:ℝ)*H/M^2 := by
  rw [show de = (fun a b => Classical.propDecidable (a=b)) from Subsingleton.elim ..]
  clear de
  have b := cylinder M hp hP hm f H [] (H := H) (by simp) ∅ (fun _ => false) (by simp)
  simp [cyl] at b
  refine (transfer M hp hP hm hd f hf H []).trans (add_le_add ?_ (le_of_eq (by ring)))
  rw [← b]
  refine (avg_le (joint_mem (coin_mem M hm)) (g := fun x => C (fun i j => x (i,j))) fun x =>
    reveal_le hp hP .nil H (hc _) (fun h v l => bound x h v (by simpa using l))).trans_eq ?_
  refine Fintype.sum_equiv (Equiv.curry D (Fin (M*H)) Bool) _ _ fun x => ?_
  rw [joint,Fintype.prod_prod_type]; rfl

def scaled (M : ℕ) (p : History G D → G → ℝ) (h : History G D) (g : G) := exposure p h g / M

omit [Fintype D] in
theorem scaled_nonneg (M : ℕ) (hp : ∀ h, p h ∈ stdSimplex ℝ G) (h : History G D) (g : G) :
    0 ≤ scaled M p h g := by
  apply div_nonneg _ (Nat.cast_nonneg _)
  induction h with
  | nil => simp [exposure]
  | cons o h ih => exact add_nonneg ih ((hp h).1 g)

omit [Fintype D] in
theorem scaled_sum (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hm : 1 ≤ (M:ℝ)) {h : History G D} (hl : h.length = M*T) :
    ∑ g, scaled M p h g = T := by
  have v (l : History G D) : ∑ g, exposure p l g = (l.length:ℝ) := by
    induction l with
    | nil => simp [exposure]
    | cons o l ih => simp only [exposure,sum_add_distrib,ih,(hp l).2,List.length_cons,Nat.cast_add,Nat.cast_one]
  simp only [scaled,← sum_div,v,hl,Nat.cast_mul]; field_simp

omit [Fintype D] in
theorem scaled_slot (hm : 1 ≤ (M:ℝ)) (h : History G D) (a : D) :
    slot ((M:ℝ)^2) P (scaled M p h) a = cursor M P p h a := by
  unfold slot scaled cursor level
  congr 1; rw [mul_sum,mul_sum]; exact sum_congr rfl fun g _ => by field_simp

#print axioms pull
#print axioms scaled_slot
end
end TransportGame.Pool.Clock
