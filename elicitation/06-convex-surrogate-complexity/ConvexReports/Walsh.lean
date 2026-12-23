import ConvexReports.Layers
import ConvexReports.Rewards

/-!
# Parity coordinates for structured decisions

For a binary output the coefficients of the reward in the parity basis give
an exact dimension. Count the nonconstant, nonzero coefficients. The number
of coordinates being predicted need not be the prediction dimension.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports

namespace Rewards

variable {A B Y : Type*} [Fintype Y] [Fintype B]

/-- Scores distinguish all feature vectors up to a common translation of
all the scores. -/
theorem faithful_rank (a : A) (T : Vector Y →ₗ[ℝ] Vector B) (hT : Function.Surjective T)
    (W : A → Vector B →ₗ[ℝ] ℝ) (hw : ∀ z, tied W z → z = 0) :
    rank (fun j => (W j).comp T) a = Fintype.card B := by
  have he : diff (fun j => (W j).comp T) a = (diff W a).comp T := by
    ext; rfl
  have hi : Function.Injective (diff W a) := by
    rw [injective_iff_map_eq_zero]
    exact fun z hz => hw z ((zero_iff a _).mp hz)
  unfold rank
  rw [he,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hT),
    LinearMap.finrank_range_of_inj hi,finrank_pi]

end Rewards

namespace Walsh

variable {X : Type*} [DecidableEq X]

def bit (a : Finset X) (i : X) : ℝ := if i ∈ a then -1 else 1

def sign (a s : Finset X) : ℝ := ∏ i ∈ s, bit a i

theorem transpose (a s : Finset X) : sign a s = sign s a := by
  have h (x y : Finset X) : sign x y = (-1 : ℝ) ^ #(y ∩ x) := by
    simp only [sign,bit,← prod_filter,prod_const,filter_mem_eq_inter]
  rw [h,h,inter_comm]

/-- The expansion for a local exact match, before dividing by 2^|t|. -/
theorem local_sum (a y t : Finset X) : (∑ s ∈ t.powerset, sign a s * sign y s) =
    if t ∩ a = t ∩ y then (2 : ℝ)^#t else 0 := by
  simp only [sign,← prod_mul_distrib,← prod_one_add]
  split
  next he =>
    rw [← prod_const]
    refine prod_congr rfl fun i hi => ?_
    have h : i ∈ a ↔ i ∈ y := by simpa [hi] using congrArg (fun u => i ∈ u) he
    by_cases ha : i ∈ a <;> simp [bit,ha,← h] <;> norm_num
  next he =>
    have hh : ∃ i ∈ t, ¬ (i ∈ a ↔ i ∈ y) := by
      by_contra! hn
      exact he (by ext i; by_cases ht : i ∈ t <;> simp [ht,hn])
    obtain ⟨i,hi,hh⟩ := hh
    apply prod_eq_zero hi
    by_cases ha : i ∈ a <;> by_cases hy : i ∈ y <;> simp_all [bit]

variable [Fintype X]

theorem orthogonal (s t : Finset X) : (∑ a, sign a s * sign a t) =
    if s = t then (2 : ℝ) ^ Fintype.card X else 0 := by
  simpa only [powerset_univ,univ_inter,card_univ,transpose s,transpose t] using local_sum s t univ

theorem mean {s : Finset X} (hs : s ≠ ∅) : (∑ a, sign a s) = 0 := by
  simpa [hs,show ∀ a : Finset X, sign a ∅ = 1 by simp [sign]] using orthogonal s ∅

def coeff (s : Finset X) : Vector (Finset X) →ₗ[ℝ] ℝ := ∑ y, sign y s • LinearMap.proj y

theorem coeff_apply (s : Finset X) (p : Vector (Finset X)) :
    coeff s p = ∑ y, sign y s * p y := by simp [coeff,LinearMap.sum_apply]

/-- The parity transform reaches any array on any requested set of subsets. -/
def extract (F : Finset (Finset X)) := LinearMap.pi fun s : F => coeff s.val

theorem onto (F : Finset (Finset X)) : Function.Surjective (extract F) := by
  intro x
  let n := (2 : ℝ) ^ Fintype.card X
  have hn : n ≠ 0 := by unfold n; positivity
  refine ⟨fun y => ∑ t : F, sign y t.val * (x t / n),?_⟩
  ext s
  simp only [extract,LinearMap.pi_apply,coeff_apply,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,orthogonal,Subtype.val_inj]
  rw [Fintype.sum_eq_single s]
  · simpa [n] using mul_div_cancel₀ (x s) hn
  · intro t ht
    simp [Ne.symm ht]

variable {F : Finset (Finset X)} {w : Vector (Finset X)}

def value (F : Finset (Finset X)) (w : Vector (Finset X)) (a : Finset X) : Vector F →ₗ[ℝ] ℝ :=
  ∑ s : F, (sign a s.val * w s.val) • LinearMap.proj s

def reward (F : Finset (Finset X)) (w : Vector (Finset X)) (a : Finset X) :=
  (value F w a).comp (extract F)

theorem recover (x : Vector F) (s : F) :
    (∑ a, sign a s.val * value F w a x) = (2 : ℝ)^Fintype.card X * w s.val * x s := by
  simp only [value,LinearMap.sum_apply,LinearMap.smul_apply,LinearMap.proj_apply,
    smul_eq_mul,mul_sum,← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul,orthogonal,Subtype.val_inj]
  rw [Fintype.sum_eq_single s]
  · simp
  intro t ht
  simp [Ne.symm ht]

theorem rank (hF : ∅ ∉ F) (hw : ∀ s ∈ F, w s ≠ 0) (a : Finset X) :
    Rewards.rank (reward F w) a = #F := by
  rw [← Fintype.card_coe]
  apply Rewards.faithful_rank a (extract F) (onto F) (value F w)
  intro x hx
  ext s
  have hh := recover (w := w) x s
  simp_rw [fun z => hx z ∅,← sum_mul,mean (show s.val ≠ ∅ by
    rintro e; exact hF (e ▸ s.property)),zero_mul] at hh
  exact (mul_eq_zero.mp hh.symm).resolve_left (mul_ne_zero (by positivity) (hw _ s.property))

/-- Both dimensions on every experiment with a full supply of informative laws. -/
theorem sharp {I : Type*} {P : I → Vector (Finset X)}
    (hF : ∅ ∉ F) (hw : ∀ s ∈ F, w s ≠ 0) (hr : Rewards.Rich P (reward F w)) :
    Exact P (fun i => Rewards.optimal (reward F w) (P i)) #F := by
  have hz : extract F (fun _ => 1) = 0 := by
    ext s
    simp only [extract,LinearMap.pi_apply,coeff_apply,mul_one,Pi.zero_apply]
    exact mean (fun e => hF (e ▸ s.property))
  rw [← rank hF hw ∅]
  exact Rewards.sharp _ (p := fun _ => 1) (fun _ => one_pos) (fun i j => by
    simp [reward,hz]) hr

end Walsh
end ConvexReports
