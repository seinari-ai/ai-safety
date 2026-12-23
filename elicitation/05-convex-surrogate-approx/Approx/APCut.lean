import Approx.Cut
import Approx.MAP

/-! # Quadratic cuts for average precision

The first containment moments sum to at most one on every outcome;
the second, with the first on the diagonal, form a positive semidefinite
matrix. A fixed pair moment cancels the price on every complete tie.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.APCut
open Chain Rewards

variable {X : Type*} [DecidableEq X] [Fintype X] {i j a b : X}

abbrev M (s : Finset X) := (LinearMap.proj s).comp (contain per_hit (X := X))

def trace (X : Type*) [DecidableEq X] [Fintype X] : Vector (Finset X) →ₗ[ℝ] ℝ :=
  ∑ i : X, M {i}

def quad (w : Vector X) : Vector (Finset X) →ₗ[ℝ] ℝ :=
  ∑ i, ∑ j, (w i * w j) • M {i,j}

def price (w : Vector X) (s : Finset X) (A C : ℝ) :=
  A • trace X - (Fintype.card X:ℝ) • (quad w + C • M s)

theorem atom (s y : Finset X) : M s (Pi.single y 1) = if s ⊆ y then per_hit #y else 0 :=
  contain_atom ..

theorem tr (y : Finset X) : trace X (Pi.single y 1) ≤ 1 := by
  simp only [trace,LinearMap.sum_apply,atom,singleton_subset_iff,sum_ite_mem,univ_inter,
    sum_const,nsmul_eq_mul]
  by_cases hy : #y = 0
  · simp [hy]
  rw [per_hit,if_neg hy,mul_inv_cancel₀ (by exact_mod_cast hy)]

theorem expand (w : Vector X) (v : Vector (Finset X)) :
    quad w v = ∑ i, ∑ j, w i * w j * M {i,j} v := by
  simp only [quad,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]

theorem psd (w : Vector X) (y : Finset X) : 0 ≤ quad w (Pi.single y 1) := by
  let u (i : X) := if i ∈ y then w i else 0
  have he (i j : X) : w i * w j * M {i,j} (Pi.single y 1) =
      u i * u j * per_hit #y := by
    by_cases hi : i ∈ y <;> by_cases hj : j ∈ y <;> simp [atom,hi,hj,u,insert_subset_iff]
  rw [expand]
  simp only [he,← sum_mul,← mul_sum]
  exact mul_nonneg (mul_self_nonneg _) (by unfold per_hit; split <;> positivity)

theorem atom_bound (w : Vector X) (s : Finset X) {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (y : Finset X) : price w s A C (Pi.single y 1) ≤ A := by
  simp only [price,LinearMap.sub_apply,LinearMap.smul_apply,LinearMap.add_apply,smul_eq_mul]
  have hh : 0 ≤ M s (Pi.single y 1) := by rw [atom]; unfold per_hit; split_ifs <;> positivity
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (psd w y)
    (mul_nonneg hC hh)))).trans (mul_le_of_le_one_right hA (tr _))

theorem layer {v : Vector (Finset X)} (h : tied (mapScore X) v) (s t : Finset X)
    (hs : #s = 1 ∨ #s = 2) (ht : #s = #t) : M s v = M t v := by
  have hu : #s ∈ ({1,2} : Finset ℕ) := by simpa using hs
  have hv : #t ∈ ({1,2} : Finset ℕ) := ht ▸ hu
  exact (score_tie (T := Chain.moments {1,2} per_hit) (drop_ne reciprocal_dec) _).mp h
    ⟨s,hu⟩ ⟨t,hv⟩ (Subtype.ext ht)

theorem vanishes (w : Vector X) (a : X) {s : Finset X} (hs : #s = 2) {A C : ℝ}
    (hA : ∑ i, (w i)^2 = A) (hC : (∑ i, w i)^2 + C = A)
    (v : Vector (Finset X)) (hv : tied (mapScore X) v) : price w s A C v = 0 := by
  have ht : trace X v = Fintype.card X * M {a} v := by
    have he (i : X) : M {i} v = M {a} v := layer hv _ _ (by simp) (by simp)
    simp only [trace,LinearMap.sum_apply,he,sum_const,card_univ,nsmul_eq_mul]
  have he (i j : X) : w i * w j * M {i,j} v = w i * w j * M s v +
      if i = j then (w i)^2 * (M {a} v - M s v) else 0 := by
    by_cases h : i = j
    · subst j
      rw [pair_eq_singleton,layer hv {i} {a} (by simp) (by simp),if_pos rfl]; ring
    rw [if_neg h,add_zero,layer hv {i,j} s (by simp [card_pair h]) ((card_pair h).trans hs.symm)]
  have hq : quad w v = (∑ i, w i)^2 * M s v + A * (M {a} v - M s v) := by
    rw [expand,← hA,pow_two (∑ i, w i),Finset.sum_mul_sum]
    simp only [he,sum_add_distrib,sum_ite_eq,mem_univ,if_true,← sum_mul]
  simp only [price,LinearMap.sub_apply,LinearMap.add_apply,LinearMap.smul_apply,smul_eq_mul,ht,hq]
  linear_combination -(Fintype.card X:ℝ) * M s v * hC

end ConvexReports.Approx.APCut
