import Pure.TransportPhysical
import Pure.TransportNullEnergy

/-! Charge a tick's entire optional slot mesh by the pre-insertion score,
plus four over M on a hit. The latter is incorporated directly into the
bounded-jump martingale. -/
namespace TransportGame.Pool.Physical
open Finset Real Crossing Compensated
open scoped Classical
noncomputable section
variable {G D : Type} [Fintype G] [Fintype D] {M T : ℕ} {z : ℝ}
  {p : Clock.History G D → G → ℝ} {P : G → D → ℝ}

def adjust (M : ℕ) (g : D → ℕ → ℝ) (h : Clock.History G D) (a : D) := 4/(M:ℝ)-g a (seen h a)

def surprise (M : ℕ) (P : G → D → ℝ) (p : Clock.History G D → G → ℝ)
    (g : D → ℕ → ℝ) (h : Clock.History G D) (o : Option (G × D)) :=
  (match o with | none => 0 | some (_,a) => adjust M g h a) - avg (Clock.mix P p h) (adjust M g h)/M

theorem weight_ok (hm : 1 ≤ (M:ℝ)) (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (h : Clock.History G D) : weight M P p h ∈ stdSimplex ℝ _ := by
  constructor
  · rintro (_|⟨g,a⟩)
    · exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (M:ℝ))).mpr hm)
    · exact div_nonneg (mul_nonneg ((hp h).1 _) ((hP _).1 _)) (by positivity)
  · rw [Fintype.sum_option,Fintype.sum_prod_type]
    simp only [weight,← sum_div,← mul_sum,(hP _).2,mul_one,(hp h).2]; ring

theorem surprise_tail (hm : 4 ≤ (M:ℝ)) (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (g : D → ℕ → ℝ) (hg : ∀ i j, |g i j| ≤ 1) (hz : 1 ≤ z) (ht : z ≤ (T:ℝ)) :
    Clock.physical M P p (fun h => if 4*√T*√z ≤ total (surprise M P p g) h then 1 else 0) (M*T) [] ≤ exp (-z) := by
  have mp : 0 < (M:ℝ) := by linarith
  have tp : 0 < (T:ℝ) := by linarith
  have zp : 0 < z := by linarith
  let t := √z/(2*√T)
  have t0 : 0 ≤ t := by unfold t; positivity
  have t1 : t*2 ≤ 1 := by unfold t; rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity : 0 < 2*√T)]; linarith only [sqrt_le_sqrt ht]
  let X := fun (h : Clock.History G D) (o : Option (G × D)) => match o with | none => (0:ℝ) | some (_,a) => adjust M g h a
  have v := weight_ok (by linarith : 1 ≤ (M:ℝ)) hp hP
  have bound (h o) : |X h o| ≤ 2 := by
    cases o with
    | none => simp [X]
    | some i =>
      simp only [X,adjust]; rw [abs_le]; have u := abs_le.mp (hg i.2 (seen h i.2))
      constructor <;> linarith [show 4/(M:ℝ) ≤ 1 from (div_le_one mp).mpr hm,show (0:ℝ) ≤ 4/M by positivity]
  have mean (h : Clock.History G D) : avg (weight M P p h) (X h) = avg (Clock.mix P p h) (adjust M g h)/M := by
    rw [avg,Fintype.sum_option,Fintype.sum_prod_type]; simp only [X,weight,mul_zero,zero_add,avg,Clock.mix,sum_mul,Finset.sum_div]
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun a _ => by ring
  have cost (h) : avg (weight M P p h) (fun o => X h o^2) ≤ 4/M := by
    let C : Option (G × D) → ℝ := fun o => if o.isSome then 4 else 0
    have k (o : Option (G × D)) : X h o^2 ≤ C o := by
      cases o with
      | none => simp [X,C]
      | some i => simp only [C,Option.isSome_some,if_true]; nlinarith only [sq_le_sq.mpr ((bound h (some i)).trans (le_abs_self 2))]
    refine (avg_le (v h) k).trans_eq ?_
    rw [avg,Fintype.sum_option,Fintype.sum_prod_type]; simp only [weight,C,Option.isSome_some,if_true,Option.isSome_none,Bool.false_eq_true,if_false,mul_zero,zero_add,← sum_mul,← sum_div,← mul_sum,(hP _).2,mul_one,(hp h).2]; ring
  have step (h) : ∑ o, weight M P p h o * exp (t*surprise M P p g h o) ≤ exp (t*(t*(4/M))) := by
    have m := Compensated.mgf (v h) (X h) (t:=t) (fun o => by rw [abs_mul,abs_of_nonneg t0]; exact (mul_le_mul_of_nonneg_left (bound h o) t0).trans t1)
    refine le_trans ?_ (mul_le_of_le_one_right (exp_pos (t*(t*(4/M)))).le m)
    rw [← avg_scale]; apply avg_le (v h); intro o; rw [← exp_add,exp_le_exp,mean]
    change t*(X h o - _) ≤ _; linarith only [mul_le_mul_of_nonneg_left (cost h) (sq_nonneg t)]
  rw [compile hp hP]; refine le_trans (tree_exp (fun h o => (v h).1 o) step (c:=4*√T*√z) ?_ (M*T) []) ?_
  · intro h; split
    · exact one_le_exp_iff.mpr (mul_nonneg t0 (sub_nonneg.mpr (by assumption)))
    · exact (exp_pos _).le
  · rw [exp_le_exp,total,zero_add,Nat.cast_mul]; unfold t; field_simp; nlinarith only [sq_sqrt zp.le,sq_sqrt tp.le,congrArg (fun x : ℝ => x*T) (sq_sqrt zp.le)]

#print axioms surprise_tail
end
end TransportGame.Pool.Physical
