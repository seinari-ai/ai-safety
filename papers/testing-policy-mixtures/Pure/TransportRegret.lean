import Pure.TransportPolicy
import Pure.TransportPotential

/-! High-probability realized regret against one fixed mixed comparator.
Loss means may depend on every previous observation. The sampling identity
is the sole joint-law condition: the learner sees just its own arm and loss. -/
namespace TransportGame
open Finset Real Mirror
open scoped Classical
noncomputable section
variable {Ω A : Type} [Fintype A] [Nonempty A]

omit [Nonempty A] in
theorem ix_update {η γ x : ℝ} {p u : A → ℝ} (a : A) (hp : interior p)
    (next : ℝ → (A → ℝ) → (A → ℝ) → A → ℝ)
    (stable : ∀ {p l : A → ℝ}, interior p → (∀ i, 0 ≤ l i) →
      η*(∑ i, (p i-u i)*l i) ≤ potential u p - potential u (next η p l) + η^2*∑ i, p i * √(p i) * (l i)^2) (hg : 0 < γ) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    η * (x - charge η γ p u a x) ≤ potential u p - potential u (next η p (estimate γ p a x)) := by
  let v := x / (p a + γ)
  have hd := hp.2 a
  have hv : 0 ≤ v := div_nonneg hx.1 (by positivity)
  have vn : p a * v ≤ 1 := by
    have e : (p a + γ) * v = x := mul_div_cancel₀ x (by positivity)
    nlinarith [hx.2]
  have s : p a * √(p a) * v ^ 2 ≤ √(p a) * v := by
    simpa only [sq,mul_assoc,mul_left_comm,mul_comm] using
      mul_le_of_le_one_right (show 0 ≤ √(p a) * v by positivity) vn
  have l : ∀ i, 0 ≤ estimate γ p a x i := by intro i; unfold estimate; split; exact hv; exact le_rfl
  have z := stable hp l
  have left : ∑ i, (p i-u i) * estimate γ p a x i = (p a-u a) * v := by
    simp [estimate,v,mul_ite]
  have right : ∑ i, p i * √(p i) * (estimate γ p a x i)^2 = p a * √(p a) * v^2 := by
    simp [estimate,v,ite_pow,mul_ite]
  rw [left,right] at z
  have e : x - charge η γ p u a x = (p a-u a)*v - η*√(p a)*v := by
    unfold charge v; field_simp; ring
  rw [e]; linarith only [z,mul_le_mul_of_nonneg_left s (sq_nonneg η)]

theorem pathwise_of {η γ : ℝ} (arm : Ω → A) (loss : List Ω → Ω → ℝ) (m : List Ω → A → ℝ) (u : A → ℝ)
    (hl : ∀ h o, loss h o ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ stdSimplex ℝ A) (he : 0 < η) (hg : 0 < γ)
    (next : ℝ → (A → ℝ) → (A → ℝ) → A → ℝ) (pos : ∀ h, interior (iterate next η γ arm loss h))
    (stable : ∀ {p l : A → ℝ}, interior p → (∀ i, 0 ≤ l i) →
      η*(∑ i, (p i-u i)*l i) ≤ potential u p - potential u (next η p l) + η^2*∑ i, p i * √(p i) * (l i)^2) (h : List Ω) :
    total (fun h o => loss h o - ∑ i, u i * m h i) h ≤ 2 * √(Fintype.card A : ℝ)/η +
      total (excess η γ (iterate next η γ arm loss) m u arm loss) h := by
  refine telescope (V := fun h => potential u (iterate next η γ arm loss h)) he (initial hu)
    (fun h => potential_nonneg hu (pos h)) (fun s o => ?_) h
  simp only [excess,iterate,sub_sub_sub_cancel_right]
  exact ix_update _ (pos s) next stable hg (hl s o)

theorem regret_tail_of [Fintype Ω] {η γ R : ℝ} (T : ℕ) (w : List Ω → Ω → ℝ) (arm : Ω → A)
    (loss : List Ω → Ω → ℝ) (m : List Ω → A → ℝ) (u : A → ℝ) (hw : ∀ h, w h ∈ stdSimplex ℝ Ω)
    (hl : ∀ h o, loss h o ∈ Set.Icc (0:ℝ) 1) (hm : ∀ h i, m h i ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ stdSimplex ℝ A) (he : η ∈ Set.Ioc (0:ℝ) 1) (hg : γ ∈ Set.Ioc (0:ℝ) 1)
    (next : ℝ → (A → ℝ) → (A → ℝ) → A → ℝ) (pos : ∀ h, interior (iterate next η γ arm loss h))
    (stable : ∀ {p l : A → ℝ}, interior p → (∀ i, 0 ≤ l i) →
      η*(∑ i, (p i-u i)*l i) ≤ potential u p - potential u (next η p l) + η^2*∑ i, p i * √(p i) * (l i)^2)
    (mom : ∀ h (f : A → ℝ), ∑ o, w h o * loss h o * f (arm o) =
      ∑ i, iterate next η γ arm loss h i * m h i * f i) :
    tree w (fun h => if R ≤ total (fun h o => loss h o - ∑ i, u i * m h i) h then 1 else 0) T [] ≤
      exp (γ/3 * (2 * √(Fintype.card A : ℝ)/η + T * (Fintype.card A * γ + η * √(Fintype.card A : ℝ)) - R)) := by
  exact potential_tail T (fun h => (hw h).1) hg.1 (pathwise_of arm loss m u hl hu he.1 hg.1 next pos stable)
    (fun h => charge_mgf arm (loss h) (hw h) (pos h).1 (pos h).2
      (hl h) (hm h) hu he hg (mom h))

theorem pathwise {η γ : ℝ} (arm : Ω → A) (loss : List Ω → Ω → ℝ) (m : List Ω → A → ℝ) (u : A → ℝ)
    (hl : ∀ h o, loss h o ∈ Set.Icc (0:ℝ) 1) (hu : u ∈ stdSimplex ℝ A) (he : 0 < η) (hg : 0 < γ)
    (h : List Ω) :
    total (fun h o => loss h o - ∑ i, u i * m h i) h ≤ 2 * √(Fintype.card A : ℝ)/η +
      total (excess η γ (policy η γ arm loss) m u arm loss) h :=
  pathwise_of arm loss m u hl hu he hg step (policy_mem _ _ _ _) (fun hp => step_bound hp hu he) h

theorem regret_tail [Fintype Ω] {η γ R : ℝ} (T : ℕ) (w : List Ω → Ω → ℝ) (arm : Ω → A)
    (loss : List Ω → Ω → ℝ) (m : List Ω → A → ℝ) (u : A → ℝ) (hw : ∀ h, w h ∈ stdSimplex ℝ Ω)
    (hl : ∀ h o, loss h o ∈ Set.Icc (0:ℝ) 1) (hm : ∀ h i, m h i ∈ Set.Icc (0:ℝ) 1)
    (hu : u ∈ stdSimplex ℝ A) (he : η ∈ Set.Ioc (0:ℝ) 1) (hg : γ ∈ Set.Ioc (0:ℝ) 1)
    (mom : ∀ h (f : A → ℝ), ∑ o, w h o * loss h o * f (arm o) =
      ∑ i, policy η γ arm loss h i * m h i * f i) :
    tree w (fun h => if R ≤ total (fun h o => loss h o - ∑ i, u i * m h i) h then 1 else 0) T [] ≤
      exp (γ/3 * (2 * √(Fintype.card A : ℝ)/η + T * (Fintype.card A * γ + η * √(Fintype.card A : ℝ)) - R)) :=
  regret_tail_of T w arm loss m u hw hl hm hu he hg step (policy_mem _ _ _ _) (fun hp => step_bound hp hu he.1) mom

#print axioms pathwise
#print axioms regret_tail
end
end TransportGame
