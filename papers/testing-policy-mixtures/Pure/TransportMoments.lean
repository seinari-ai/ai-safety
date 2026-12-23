import Pure.TransportPlay

/-! The one-bit game kernel supplies both bandit feedback laws. -/
namespace TransportGame
open Finset Real
noncomputable section
variable {X G : Type} [Fintype X] [Fintype G] (K : G → X → ℝ) (y : X → ℝ)
  (p : List (Turn X G) → G → ℝ) (q : List (Turn X G) → X × Bool → ℝ)

def Z (o : Turn X G) : ℝ := if o.2.2 then 1 else 0

def colMean (h : List (Turn X G)) (g : G) := ∑ r, q h r * score K y r g

def rowMean (h : List (Turn X G)) (r : X × Bool) := ∑ g, p h g * (1-score K y r g)

omit [Fintype X] [Fintype G] in
theorem score_mem (v : Valid K y) (r : X × Bool) (g : G) : score K y r g ∈ Set.Icc (0:ℝ) 1 := by
  have a : K g r.1 ∈ Set.Icc (0:ℝ) 1 := v (r.1,some g)
  have b : y r.1 ∈ Set.Icc (0:ℝ) 1 := v (r.1,none)
  unfold score entry; split <;> constructor <;> linarith [a.1,a.2,b.1,b.2]

private theorem avg_le {A : Type} [Fintype A] {f u : A → ℝ} {d : ℝ}
    (hu : u ∈ stdSimplex ℝ A) (le : ∀ i, f i ≤ d) : ∑ i, u i * f i ≤ d := by
  exact (sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (le i) (hu.1 i))).trans_eq
    (by rw [← sum_mul,hu.2,one_mul])

private theorem avg_mem {A : Type} [Fintype A] {f u : A → ℝ}
    (hu : u ∈ stdSimplex ℝ A) (v : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) : ∑ i, u i * f i ∈ Set.Icc (0:ℝ) 1 :=
  ⟨sum_nonneg (fun i _ => mul_nonneg (hu.1 i) (v i).1),avg_le hu (fun i => (v i).2)⟩

variable (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hq : ∀ h, q h ∈ stdSimplex ℝ (X × Bool))
include hp hq in
theorem play_mem (v : Valid K y) (h) : play K y p q h ∈ stdSimplex ℝ (Turn X G) := by
  constructor
  · intro o; unfold play
    apply mul_nonneg (mul_nonneg ((hq h).1 _) ((hp h).1 _))
    split
    · exact (score_mem K y v _ _).1
    · exact sub_nonneg.mpr (score_mem K y v _ _).2
  · rw [Fintype.sum_prod_type]
    conv_lhs => enter [2,r]; rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool,play,if_true,Bool.false_eq_true,if_false,
      add_sub_cancel, mul_one, ← mul_sum,(hp h).2,(hq h).2]

omit [Fintype X] in
include hp in
theorem rowMean_mem (v : Valid K y) (h r) : rowMean K y p h r ∈ Set.Icc (0:ℝ) 1 :=
  avg_mem (hp h) fun g => ⟨sub_nonneg.mpr (score_mem K y v r g).2,
    sub_le_self _ (score_mem K y v r g).1⟩

omit [Fintype G] in
include hq in
theorem colMean_mem (v : Valid K y) (h g) : colMean K y q h g ∈ Set.Icc (0:ℝ) 1 :=
  avg_mem (hq h) fun r => score_mem K y v r g

theorem col_moment (h) (f : G → ℝ) :
    ∑ o, play K y p q h o * Z o * f o.2.1 = ∑ g, p h g * colMean K y q h g * f g := by
  rw [Fintype.sum_prod_type]
  conv_lhs => enter [2,r]; rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,play,Z,if_true,Bool.false_eq_true,if_false,mul_one,mul_zero,
    zero_mul,add_zero,colMean,mul_sum,sum_mul]
  rw [sum_comm]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem row_moment (h) (f : X × Bool → ℝ) :
    ∑ o, play K y p q h o * (1-Z o) * f o.1 = ∑ r, q h r * rowMean K y p h r * f r := by
  rw [Fintype.sum_prod_type]
  conv_lhs => enter [2,r]; rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,play,Z,if_true,Bool.false_eq_true,if_false,sub_self,sub_zero,
    one_mul,mul_zero,zero_mul,zero_add,rowMean,mul_sum,sum_mul,mul_assoc]

include hq in
theorem col_strategy (fit : Fits K y) :
    ∃ u ∈ stdSimplex ℝ G, ∀ h, ∑ g, u g * colMean K y q h g ≤ 1/2 := by
  obtain ⟨u,hu,a⟩ := fit_strategy K y fit
  refine ⟨u,hu,fun h => ?_⟩
  simp only [colMean,mul_sum,mul_left_comm (u _) (q h _)]
  rw [sum_comm]; simp only [← mul_sum]
  refine avg_le (hq h) (fun r => ?_)
  simp only [score,div_eq_mul_inv,← mul_assoc,← sum_mul,mul_add,mul_one,sum_add_distrib,hu.2,a]
  norm_num

include hp in
theorem row_strategy [Nonempty G] {ε d : ℝ} (far : Far K y ε) (lt : d < ε) :
    ∃ u ∈ stdSimplex ℝ (X × Bool), ∀ h, ∑ r, u r * rowMean K y p h r ≤ (1-d)/2 := by
  classical
  obtain ⟨I,_,u,hu,a⟩ := sparse_strategy K y far lt
  let z (r : X × Bool) := ∑ j : ↥I, if (j : X × Bool) = r then u j else 0
  have ext (f : X × Bool → ℝ) : ∑ r, z r * f r = ∑ j : ↥I, u j * f j := by
    simp only [z,sum_mul]; rw [sum_comm]; simp [ite_mul]
  refine ⟨z,⟨fun r => sum_nonneg (fun j _ => by split; exact hu.1 j; exact le_rfl),
    by simpa only [mul_one,hu.2] using ext (fun _ => 1)⟩,fun h => ?_⟩
  rw [ext]
  simp only [rowMean,mul_sum,mul_left_comm (u _) (p h _)]
  rw [sum_comm]; simp only [← mul_sum]
  refine avg_le (hp h) (fun g => ?_)
  simp only [score,mul_sub,mul_one,sum_sub_distrib,hu.2,div_eq_mul_inv,← mul_assoc,← sum_mul,
    mul_add,sum_add_distrib]
  linarith [a g]

#print axioms row_strategy
#print axioms col_strategy
end
end TransportGame
