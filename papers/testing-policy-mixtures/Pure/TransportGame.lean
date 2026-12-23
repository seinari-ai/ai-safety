import Pure.ObjectiveDual

/-! Noisy transport membership as the value of a signed matrix game. -/
namespace TransportGame
open Finset ObjectiveTransport
noncomputable section
variable {X G : Type} [Fintype G] (K : G → X → ℝ) (y : X → ℝ)

def law : X × Option G → ℝ
  | (x,none) => y x
  | (x,some g) => K g x

def Valid : Prop := ∀ a, law K y a ∈ Set.Icc (0:ℝ) 1

def Fits : Prop := ∃ p ∈ stdSimplex ℝ G, ∀ x, ∑ g, p g * K g x = y x

def Far (ε : ℝ) : Prop := ∀ p ∈ stdSimplex ℝ G, ∃ x, ε ≤ |(∑ g, p g * K g x) - y x|

def entry (r : X × Bool) (g : G) : ℝ :=
  if r.2 then K g r.1 - y r.1 else y r.1 - K g r.1

theorem row (p : G → ℝ) (hp : p ∈ stdSimplex ℝ G) (x : X) (b : Bool) :
    ∑ g, p g * entry K y (x,b) g =
      if b then (∑ g, p g * K g x) - y x else y x - ∑ g, p g * K g x := by
  cases b <;> simp [entry,mul_sub,sum_sub_distrib,← sum_mul,hp.2]

theorem fit_strategy (h : Fits K y) :
    ∃ p ∈ stdSimplex ℝ G, ∀ r, ∑ g, p g * entry K y r g = 0 := by
  obtain ⟨p,hp,he⟩ := h
  exact ⟨p,hp,fun ⟨x,b⟩ => by simp [row K y p hp x b,he]⟩

theorem sparse_strategy [Nonempty G] {ε d : ℝ} (h : Far K y ε) (lt : d < ε) :
    ∃ I : Finset (X × Bool), I.card ≤ Fintype.card G ∧
      ∃ q ∈ stdSimplex ℝ (↥I), ∀ g, d < ∑ r : ↥I, q r * entry K y r g := by
  have bad : ¬ ∃ p ∈ stdSimplex ℝ G, ∀ r, mix (entry K y r) p ≤ d := by
    rintro ⟨p,hp,ok⟩
    obtain ⟨x,hx⟩ := h p hp
    have lim (b : Bool) : (∑ g, p g * entry K y (x,b) g) ≤ d := ok (x,b)
    have a := lim true; have b := lim false
    rw [row K y p hp] at a b
    simp only [if_true,Bool.false_eq_true,if_false] at a b
    exact (lt.trans_le hx).not_ge (abs_le.mpr ⟨by linarith,a⟩)
  obtain ⟨I,hi,q,hq,strict⟩ := (dual_rejection (entry K y) (fun _ => d)).mp bad
  let s := ∑ j, q j
  have pos : 0 < s := by
    by_contra! z
    have zero : ∀ i, q i = 0 := fun i => le_antisymm ((single_le_sum (f := q)
      (fun j _ => hq j) (mem_univ i)).trans z) (hq i)
    obtain ⟨g⟩ := ‹Nonempty G›
    simpa [zero] using strict g
  refine ⟨I,hi,fun j => q j / s,⟨fun j => div_nonneg (hq j) pos.le,?_⟩,fun g => ?_⟩
  · simp only [div_eq_mul_inv,← sum_mul]; exact mul_inv_cancel₀ pos.ne'
  have neg := strict g
  simp only [mul_sub,sum_sub_distrib,← sum_mul] at neg
  simp only [div_mul_eq_mul_div]
  simp only [div_eq_mul_inv,← sum_mul]
  rw [← div_eq_mul_inv,lt_div_iff₀ pos,mul_comm]
  exact sub_neg.mp neg

#print axioms fit_strategy
#print axioms sparse_strategy
end
end TransportGame
