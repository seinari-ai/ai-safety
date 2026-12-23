import Pure.ControlledPositive
import Pure.ControlledExperiment

/-! Sharpness for every pair of positive sizes, with arbitrary closeness to
a fair coin. Inputs are active: they complement the emitted bit. -/
namespace Controlled.Sharp
open Finset Machine
noncomputable section
variable {n m : ℕ}

/-- Every conditional probability given the full latent edge lies within
1/R of a fair coin. -/
def Close (P : Machine Bool Bool (Fin n)) (R : ℚ) :=
  ∀ x y i j, |(n : ℝ) * P.edge x y i j - 1/2| ≤ (R : ℝ)⁻¹

structure Attains (P : Machine Bool Bool (Fin n)) (Q : Machine Bool Bool (Fin m)) : Prop where
  left : Interior P
  right : Interior Q
  agree : ∀ w : Word, w.length < n+m-1 → P.law w = Q.law w
  gap : ∃ g : ℝ, g ≠ 0 ∧ ∀ w : Word, w.length = n+m-1 → P.law w - Q.law w = parity w * g

namespace Spectrum
variable (a : Spectrum n) {t R : ℚ}

theorem small (hn : 0 < n) (ht : 0 < t) (hR : 10 ≤ R)
    (h : t * (R * n * a.size) ≤ 1) : ∃ fit : a.Fits t, Close (a.machine hn fit) R := by
  have h0 : 0 < R := by linarith
  have sn := a.size_nn
  have fit := a.fits hn ht (le_trans (by gcongr) h)
  refine ⟨fit,fun x y i j => ?_⟩
  have bound : (n : ℚ) * |t * a.D i j| ≤ R⁻¹ := by
    rw [← one_div,le_div_iff₀ h0,abs_mul,abs_of_pos ht]
    calc
      _ ≤ (n : ℚ) * (t * a.size) * R := by gcongr; exact a.entry_le i j
      _ = t * (R * n * a.size) := by ring
      _ ≤ 1 := h
  have b : (n : ℝ) * |(t : ℝ) * a.D i j| ≤ (R : ℝ)⁻¹ := by simpa using (Rat.cast_le (K := ℝ)).mpr bound
  have e : (n : ℝ) * (n : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  simp only [machine,label,Matrix.of_apply,sign]
  split
  · rw [show (n : ℝ) * ((n : ℝ)⁻¹/2 + 1 * t * a.D i j) - 1/2 = n * ((t : ℝ)*a.D i j) by linarith,
      abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]; exact b
  · rw [show (n : ℝ) * ((n : ℝ)⁻¹/2 + -1 * t * a.D i j) - 1/2 = -(n * ((t : ℝ)*a.D i j)) by linarith,
      abs_neg,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (n : ℝ))]; exact b
end Spectrum

theorem optimal (hn : 0 < n) (hm : 0 < m) {R : ℚ} (hR : 10 ≤ R) :
    ∃ P : Machine Bool Bool (Fin n), ∃ Q : Machine Bool Bool (Fin m),
      Attains P Q ∧ Close P R ∧ Close Q R := by
  obtain ⟨a,b,eq,ne⟩ := spectra hn hm
  have h0 : 0 < R := by linarith
  have sa := a.size_nn
  have sb := b.size_nn
  let z := 1 + R * n * a.size + R * m * b.size
  have hz : 0 < z := by unfold z; positivity
  have ht : 0 < z⁻¹ := inv_pos.mpr hz
  have lt {x : ℚ} (h : x ≤ z) : z⁻¹ * x ≤ 1 := by rw [inv_mul_le_iff₀ hz,mul_one]; exact h
  obtain ⟨fa,ca⟩ := a.small hn ht hR (lt (by unfold z; linarith [show 0 ≤ R*m*b.size by positivity]))
  obtain ⟨fb,cb⟩ := b.small hm ht hR (lt (by unfold z; linarith [show 0 ≤ R*n*a.size by positivity]))
  let r := a.reset hn fa
  let s := b.reset hm fb
  have same (k) (hk : k < n+m-1) : r.moment k = s.moment k := by
    simp only [r,s,Spectrum.realize,eq k hk]
  have diff : r.moment (n+m-1) ≠ s.moment (n+m-1) := by
    simp only [r,s,Spectrum.realize]; exact_mod_cast ne
  refine ⟨_,_,⟨a.interior hn fa,b.interior hm fb,r.match_short s same,?_⟩,ca,cb⟩
  refine ⟨((z⁻¹ : ℚ) : ℝ) ^ (n+m-1) * (r.moment (n+m-1) - s.moment (n+m-1)),
    mul_ne_zero (pow_ne_zero _ (by exact_mod_cast ht.ne')) (sub_ne_zero.mpr diff),fun w h => ?_⟩
  rw [r.first_gap s same w h,mul_assoc]

namespace Attains
variable {P : Machine Bool Bool (Fin n)} {Q : Machine Bool Bool (Fin m)} (h : Attains P Q)
include h

theorem different (w : Word) (e : w.length = n+m-1) : P.law w ≠ Q.law w := by
  obtain ⟨g,ng,gap⟩ := h.gap
  exact sub_ne_zero.mp (by rw [gap w e]; exact mul_ne_zero (parity_ne w) ng)

theorem adaptive (k : ℕ) : (∃ e : Experiment Bool Bool k, P.report e ≠ Q.report e) ↔ n+m-1 ≤ k := by
  rw [adaptive_iff]
  constructor
  · rintro ⟨w,le,ne⟩
    exact (le_of_not_gt (fun lt => ne (h.agree w lt))).trans le
  · intro le
    exact ⟨List.replicate (n+m-1) (false,false),by simpa using le,h.different _ (by simp)⟩
end Attains

#print axioms optimal
#print axioms Attains.adaptive
end
end Controlled.Sharp
