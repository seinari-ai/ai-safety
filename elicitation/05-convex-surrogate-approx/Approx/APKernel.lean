import Approx.APBand

/-! # From a Gram sketch on subsets to one linear form per ranking -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.AP
open Chain JL Entropy

variable {X : Type*} [Fintype X] [DecidableEq X] {L u v i d : ℕ}
    {f g : Finset X → Vector (Fin d)}

def accurate (L v : ℕ) (f g : Finset X → Vector (Fin d)) :=
  ∀ s y, #s ≤ v → #y ≤ v → |dot (phi s) (phi y) - dot (f s) (g y)| ≤ 1/(bill L:ℝ)

theorem compress (X : Type*) [Fintype X] [DecidableEq X] (h : 0 < L) (i : ℕ) :
    ∃ f g : Finset X → Vector (Fin (width L (Fintype.card X) i)),
      accurate L (hi L (Fintype.card X) i) f g := by
  let n := Fintype.card X
  let v := hi L n i
  have hd := bill_pos h
  have hd' : (0:ℝ) < bill L := by exact_mod_cast hd
  have hδ : (1:ℝ)/bill L ≤ 1 := (div_le_one hd').mpr (by exact_mod_cast hd)
  have hb : 1024*(2*bits n (i-1)+2:ℝ) ≤ (1/(bill L:ℝ))^2 * width L n i := by
    rw [width]; simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat,Nat.cast_pow,Nat.cast_one]
    apply le_of_eq; field_simp; ring
  obtain ⟨f,g,hg⟩ := gram (fun s : Small X v => phi s.val) (fun _ => energy _)
    (by positivity) hδ (by unfold width; positivity) (alphabet h i) hb
  let ext (b : Small X v → Vector (Fin (width L n i))) (s : Finset X) :=
    if hs : #s ≤ v then b ⟨s,hs⟩ else 0
  refine ⟨ext f,ext g,fun s y hs hy => ?_⟩
  change #s ≤ v at hs; change #y ≤ v at hy
  simpa only [ext,dif_pos hs,dif_pos hy] using hg ⟨s,hs⟩ ⟨y,hy⟩

def piece (f : Finset X → Vector (Fin d)) (a : Order X) (u v i : ℕ) (j : Fin d) :=
  if u ≤ i ∧ i < v then f (front a (i+1)) j / (2*(i+2:ℝ)) else 0

theorem charge_error (a : Order X) (y : Finset X) (h : Cover L #y u v) (he : accurate L v f g)
    (hi : i < Fintype.card X) :
    |tick a y i - dot (piece f a u v i) (g y)| ≤ pot L #y u v (i+1) - pot L #y u v i := by
  by_cases hw : u ≤ i ∧ i < v
  · have hd : dot (piece f a u v i) (g y) = dot (f (front a (i+1))) (g y) / (2*(i+2:ℝ)) := by
      simp [piece,hw,dot,Finset.sum_div,div_mul_eq_mul_div]
    have hy := (Nat.le_mul_of_pos_right _ (scale_pos L)).trans h.right
    have ha : #(front a (i+1)) ≤ v := (size a hi).trans_le hw.2
    rw [tensor _ hi h.pos,hd,← sub_div,abs_div,abs_of_pos (by positivity : (0:ℝ) < 2*(i+2:ℝ))]
    exact (div_le_div_of_nonneg_right (he _ _ ha hy) (by positivity)).trans (middle _ hw.1 hw.2)
  rw [show dot (piece f a u v i) (g y) = 0 by simp [dot,piece,hw],sub_zero,
    abs_of_nonneg (lower _ _ _)]
  by_cases hi' : i < u
  · rw [opening h hi']; exact small _ hi h.pos
  rw [suffix h (by omega)]; exact large _ _ h.pos

def bundle (f : Finset X → Vector (Fin d)) (u v : ℕ) (a : Order X) (j : Fin d) :=
  ∑ i ∈ range (Fintype.card X), piece f a u v i j

theorem approximate (a : Order X) (y : Finset X) (h : Cover L #y u v) (he : accurate L v f g) :
    |mapScore X a (Pi.single y 1) - dot (bundle f u v a) (g y)| ≤ 2 / (scale L:ℝ) := by
  have hh : dot (bundle f u v a) (g y) = ∑ i ∈ range (Fintype.card X), dot (piece f a u v i) (g y) := by
    simp only [dot,bundle,sum_mul]; rw [sum_comm]
  rw [formula,hh,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  exact (sum_le_sum (fun _ hi => charge_error a y h he (mem_range.mp hi))).trans
    ((sum_range_sub (pot L #y u v) _).trans_le (cost h _))

end ConvexReports.Approx.AP
