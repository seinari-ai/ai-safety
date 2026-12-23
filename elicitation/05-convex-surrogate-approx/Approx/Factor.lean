import Approx.Sketch

/-!
# Factor certificates for simultaneous sketches

Each side has squared norm at most B. Direct sums pay for addition,
Kronecker products for pointwise multiplication. The dimension of these
intermediate vectors is immaterial: project the two sets of vectors jointly.
-/

noncomputable section
open Finset Real
open scoped Classical
namespace ConvexReports.Approx
open JL

universe u
variable {A : Type u} {Y : Type*} {B C : ℝ} {M N : A → Y → ℝ}

def Factor (B : ℝ) (M : A → Y → ℝ) :=
  ∃ (I : Type u) (_ : Fintype I) (f : A → Vector I) (g : Y → Vector I),
    (∀ a, sq (f a) ≤ B) ∧ (∀ y, sq (g y) ≤ B) ∧ ∀ a y, M a y = dot (f a) (g y)

namespace Factor

theorem mono (h : Factor B M) (hb : B ≤ C) : Factor C M := by
  obtain ⟨I,t,f,g,hf,hg,he⟩ := h
  exact ⟨I,t,f,g,fun a => (hf a).trans hb,fun y => (hg y).trans hb,he⟩

theorem const (c : ℝ) (hc : 0 ≤ c) : Factor c (fun _ : A => fun _ : Y => c) := by
  refine ⟨PUnit.{u+1},inferInstance,fun _ _ => √c,fun _ _ => √c,?_,?_,?_⟩ <;>
    simp [sq,dot,sq_sqrt hc,mul_self_sqrt hc]

theorem scale (c : ℝ) (hc : 0 ≤ c) (h : Factor B M) : Factor (c*B) (fun a y => c*M a y) := by
  obtain ⟨I,t,f,g,hf,hg,he⟩ := h
  have hl (x : Vector I) (hx : sq x ≤ B) : sq (fun i => √c * x i) ≤ c*B := by
    simpa only [sq,mul_sum,mul_pow,sq_sqrt hc] using mul_le_mul_of_nonneg_left hx hc
  refine ⟨I,t,fun a i => √c * f a i,fun y i => √c * g y i,fun a => hl _ (hf a),
    fun y => hl _ (hg y),fun a y => ?_⟩
  simp only [he,dot,mul_sum]
  exact sum_congr rfl fun _ _ => by rw [mul_mul_mul_comm (√c),mul_self_sqrt hc]

theorem neg (h : Factor B M) : Factor B (fun a y => -M a y) := by
  obtain ⟨I,t,f,g,hf,hg,he⟩ := h
  refine ⟨I,t,fun a i => -f a i,g,fun a => ?_,hg,fun a y => ?_⟩
  · simpa [sq] using hf a
  simp [he,dot]

theorem add (h : Factor B M) (k : Factor C N) : Factor (B+C) (fun a y => M a y + N a y) := by
  obtain ⟨I,t,f,g,hf,hg,he⟩ := h
  obtain ⟨J,u,p,q,hp,hq,hd⟩ := k
  refine ⟨I ⊕ J,inferInstance,fun a => Sum.elim (f a) (p a),fun y => Sum.elim (g y) (q y),
    fun a => ?_,fun y => ?_,fun a y => ?_⟩
  · simpa [sq,Fintype.sum_sum_type] using add_le_add (hf a) (hp a)
  · simpa [sq,Fintype.sum_sum_type] using add_le_add (hg y) (hq y)
  simp [he,hd,dot,Fintype.sum_sum_type]

theorem sub (h : Factor B M) (k : Factor C N) : Factor (B+C) (fun a y => M a y - N a y) := by
  simpa only [sub_eq_add_neg] using h.add k.neg

theorem mul (h : Factor B M) (k : Factor C N) : Factor (B*C) (fun a y => M a y * N a y) := by
  obtain ⟨I,t,f,g,hf,hg,he⟩ := h
  obtain ⟨J,u,p,q,hp,hq,hd⟩ := k
  have hl (x : Vector I) (z : Vector J) (hx : sq x ≤ B) (hz : sq z ≤ C) :
      sq (fun i : I × J => x i.1 * z i.2) ≤ B*C := by
    rw [sq,Fintype.sum_prod_type,sum_comm]
    simpa only [sq,mul_pow,mul_sum,sum_mul] using
      mul_le_mul hx hz (sq_nonneg' z) ((sq_nonneg' x).trans hx)
  refine ⟨I × J,inferInstance,fun a i => f a i.1 * p a i.2,fun y i => g y i.1 * q y i.2,
    fun a => hl _ _ (hf a) (hp a),fun y => hl _ _ (hg y) (hq y),fun a y => ?_⟩
  simp only [he,hd,dot,Fintype.sum_prod_type,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_mul_mul_comm ..

theorem pow (h : Factor B M) (n : ℕ) : Factor (B^n) (fun a y => M a y ^ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _ zero_le_one
  | succ n ih => simp only [pow_succ]; exact ih.mul h

/-- All row-column products to absolute precision δ, independent of the
ambient factor length. -/
theorem project [Fintype A] [Fintype Y] {d k : ℕ} {δ : ℝ} (h : Factor B M)
    (hp : 0 < δ) (hr : δ ≤ B) (hd : 0 < d) (ht : Fintype.card A + Fintype.card Y ≤ 2^k)
    (hb : 1024*(2*k+2:ℝ)*B^2 ≤ δ^2*d) :
    ∃ (p : A → Vector (Fin d)) (q : Y → Vector (Fin d)), ∀ a y, |M a y - dot (p a) (q y)| ≤ δ := by
  obtain ⟨I,t,f,g,hf,hg,he⟩ := h
  have hB := hp.trans_le hr
  let w (x : Vector I) (i : I) := x i / √B
  have hw (x : Vector I) (hx : sq x ≤ B) : sq (w x) ≤ 2 := by
    simp only [sq,w,div_pow,sq_sqrt hB.le,← Finset.sum_div]
    rw [div_le_iff₀ hB]; unfold sq at hx; linarith
  let v : A ⊕ Y → Vector I := Sum.elim f g
  have hv (i) : sq (w (v i)) ≤ 2 := by
    cases i with
    | inl a => exact hw _ (hf a)
    | inr y => exact hw _ (hg y)
  have hb' : 1024*(2*k+2:ℝ) ≤ (δ/B)^2*d := by
    rwa [div_pow,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  obtain ⟨p,q,hq⟩ := gram (fun i => w (v i)) hv (div_pos hp hB) ((div_le_one hB).mpr hr)
    hd (by rwa [Fintype.card_sum]) hb'
  refine ⟨fun a i => B * p (.inl a) i,fun y => q (.inr y),fun a y => ?_⟩
  have hi := hq (.inl a) (.inr y)
  have hj : dot (w (v (.inl a))) (w (v (.inr y))) = M a y / B := by
    rw [he,dot,dot,Finset.sum_div]
    exact sum_congr rfl fun _ _ => by simp [v,w,div_mul_div_comm,mul_self_sqrt hB.le]
  rw [hj,← mul_div_cancel_left₀ (dot (p (.inl a)) (q (.inr y))) hB.ne',← sub_div,
    abs_div,abs_of_pos hB,div_le_div_iff_of_pos_right hB] at hi
  simpa only [dot,mul_assoc,← mul_sum] using hi

end Factor
end ConvexReports.Approx
