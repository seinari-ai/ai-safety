import Pure.ObjectiveTriple
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! A flag consists of a point and the slope vector of its assigned
hyperplane. Normalizing the pairing keeps box shears bounded in every
tangential dimension m. -/
namespace ObjectiveTransport.Triple.CPZProof
open Finset Real
noncomputable section

structure Flag (m : ℕ) where
  x : Fin m → ℝ
  y : ℝ
  c : Fin m → ℝ
  deriving DecidableEq

variable {m : ℕ}

def pairing (x c : Fin m → ℝ) : ℝ := (∑ i, x i*c i)/(m:ℝ)

theorem pairing_sub_left (x y c : Fin m → ℝ) :
    pairing (x-y) c = pairing x c - pairing y c := by
  simp only [pairing,Pi.sub_apply,sub_mul,sum_sub_distrib,sub_div]

theorem pairing_sub_right (x y c : Fin m → ℝ) :
    pairing x (y-c) = pairing x y - pairing x c := by
  simp only [pairing,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_div]

theorem pairing_le [NeZero m] {x c : Fin m → ℝ} {X C : ℝ}
    (hx : ∀ i, |x i| ≤ X) (hc : ∀ i, |c i| ≤ C) : |pairing x c| ≤ X*C := by
  have pm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  rw [pairing,abs_div,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) m),div_le_iff₀ (by positivity)]
  refine (abs_sum_le_sum_abs ..).trans ?_
  have hh : ∀ i : Fin m, |x i*c i| ≤ X*C := fun i => by
    rw [abs_mul]; exact mul_le_mul (hx i) (hc i) (abs_nonneg _) ((abs_nonneg _).trans (hx i))
  simpa [mul_comm] using sum_le_card_nsmul univ (fun i => |x i*c i|) (X*C) (fun i _ => hh i)

def Flag.unit (p : Flag m) := (∀ i, |p.x i| ≤ 1) ∧ |p.y| ≤ 1 ∧ (∀ i, |p.c i| ≤ 1)

def offset (p q : Flag m) := q.y-p.y-pairing p.c (q.x-p.x)

def box (u v w : ℝ) (p q : Flag m) := (∀ i, |q.x i-p.x i| ≤ u) ∧ |offset p q| ≤ v ∧
  ∀ i, |q.c i-p.c i| ≤ w

instance (u v w : ℝ) (p q : Flag m) : Decidable (box u v w p q) := by unfold box; infer_instance

def count (S : Finset (Flag m)) (u v w : ℝ) (p : Flag m) := (S.filter (box u v w p)).card

def incidenceSum (φ : ℝ → ℝ) (S : Finset (Flag m)) (w : ℝ) :=
  ∑ p ∈ S, ∑ q ∈ S, φ (offset p q / w)

def Isolated (S : Finset (Flag m)) (δ : ℝ) :=
  ∀ p ∈ S, ∀ q ∈ S, p ≠ q → δ ≤ |offset p q|

def rad (R x : ℝ) := exp (-x*R)

def Wide (m : ℕ) (d : ℝ) := ∀ A : ℝ, ∃ S : Finset (Flag m), S.Nonempty ∧ (∀ p ∈ S, p.unit) ∧
    A ≤ log S.card ∧ Isolated S (rad (log S.card / d) 1)

/-- The local terminal multiplicity budget after an arbitrary phase zoom. -/
def Sparse (S : Finset (Flag m)) (δ C : ℝ) := ∀ u w : ℝ, 0 < u → 0 < w → u ≤ 1 → w ≤ 1 →
    δ ≤ u*w → ∀ o p : Flag m, p ∈ S → box u (u*w) w o p →
    ((S.filter (fun q => box u (u*w) w o q ∧ |offset p q| < δ)).card:ℝ)^2 * (δ/(u*w))^m ≤ C^2

def WideSparse (m : ℕ) (d : ℝ) := ∀ A ε : ℝ, 0 < ε → ∃ S : Finset (Flag m), S.Nonempty ∧
    (∀ p ∈ S, p.unit) ∧ A ≤ log S.card ∧ ∃ C : ℝ, 1 ≤ C ∧ log C ≤ ε * (log S.card / d) ∧
      Sparse S (rad (log S.card / d) 1) C

theorem Sparse.mono {S T : Finset (Flag m)} {δ C H : ℝ} (s : Sparse S δ C)
    (h : 0 < δ) (sub : T ⊆ S) (nn : 0 ≤ C) (le : C ≤ H) : Sparse T δ H := by
  intro u w hu hw lu lw hδ o p hp b
  apply le_trans _ ((s u w hu hw lu lw hδ o p (sub hp) b).trans (pow_le_pow_left₀ nn le 2))
  gcongr

theorem Isolated.sparse {S : Finset (Flag m)} {δ : ℝ} (sep : Isolated S δ)
    (pos : 0 < δ) : Sparse S δ 1 := by
  intro u w hu hw _ _ hδ o p hp _
  have sub : (S.filter (fun q => box u (u*w) w o q ∧ |offset p q| < δ)) ⊆ {p} := by
    intro q hq; obtain ⟨hq,_,e⟩ := mem_filter.mp hq
    exact mem_singleton.mpr (by by_contra h; exact e.not_ge (sep p hp q hq (Ne.symm h)))
  have l : ((S.filter (fun q => box u (u*w) w o q ∧ |offset p q| < δ)).card:ℝ) ≤ 1 := by
    exact_mod_cast (card_le_card sub).trans_eq (card_singleton _)
  rw [one_pow]
  exact mul_le_one₀ (pow_le_one₀ (by positivity) l) (by positivity)
    (pow_le_one₀ (by positivity) ((div_le_one (by positivity)).mpr hδ))

theorem Wide.sparse {d : ℝ} (w : Wide m d) (hd : 0 < d) : WideSparse m d := by
  intro A ε he
  obtain ⟨S,ne,h,b,sep⟩ := w (max A 0)
  obtain ⟨l,g⟩ := max_le_iff.mp b
  exact ⟨S,ne,h,l,1,le_rfl,by rw [log_one]; positivity,sep.sparse (exp_pos _)⟩

/-- The tangential dimension m gives high-low exponent m+2. -/
def HighLow (m : ℕ) := ∃ (φ : ℝ → ℝ) (C : ℝ) (k : ℕ), 0 < C ∧ (∀ t, 0 ≤ φ t) ∧ (∀ t, φ t ≤ 1) ∧
    (∀ t, |t| ≤ 1/16 → φ t = 1) ∧ (∀ t, 1 ≤ |t| → φ t = 0) ∧
    ∀ (S : Finset (Flag m)) (w P L : ℝ), (∀ p ∈ S, p.unit) → 0 < w → w ≤ 1 →
      (∀ p : Flag m, (count S w (4*w) 4 p : ℝ) ≤ P) →
      (∀ p : Flag m, (count S 4 (4*w) w p : ℝ) ≤ L) →
      (incidenceSum φ S w - 2*incidenceSum φ S (w/2))^2 * w^m ≤
        C*(1+|log w|)^k * S.card^2 * P * L

end
end ObjectiveTransport.Triple.CPZProof
