import WhiteBox.Inspectors

/-! Eliminate protocols and all real-valued scalar queries. What is left is a
finite patch placement problem when the patch alphabet is finite. -/

namespace WhiteBox
open Module
noncomputable section

variable {E A Y C I T : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup Y] [Module ℝ Y]
  {p q f b : ℕ} (P : A → E →ₗ[ℝ] Y)

/-- Directions which preserve the free report and can be scaled to a bad model.
This is a geometric statement about parameters, independent of the inspector. -/
structure Hidden (obs : E → C) (bad : E → Prop) (W : T → Submodule ℝ E) : Prop where
  cover : ∀ x, bad x → obs x = obs 0 → x ≠ 0 ∧ ∃ t, x ∈ W t
  realize : ∀ t x, x ∈ W t → x ≠ 0 → ∃ r : ℝ, bad (r • x) ∧ obs (r • x) = obs 0

/-- Intersect a signal space with the kernels of a coalition's vector patches. -/
def residual (U : Submodule ℝ E) (S : I → Finset A) (J : Finset I) : Submodule ℝ E where
  carrier := {x | x ∈ U ∧ ∀ i ∈ J, ∀ j ∈ S i, P j x = 0}
  zero_mem' := ⟨U.zero_mem, fun _ _ _ _ => map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
    exact ⟨U.add_mem hx hy, fun i hi j hj => by rw [map_add, hx' i hi j hj, hy' i hi j hj, add_zero]⟩
  smul_mem' := by
    rintro r x ⟨hx,hx'⟩
    exact ⟨U.smul_mem r hx, fun i hi j hj => by rw [map_smul, hx' i hi j hj, smul_zero]⟩

variable [Fintype I] (W : T → Submodule ℝ E)

/-- A finite erasure design: `L` is the set of seeds accepting the reference and
`S i` the vector readings assigned to seed `i`. The inequality concerns exactly
`f+1` seeds, even if many more seeds are available. -/
def Feasible (I : Type) [Fintype I] (p q b f : ℕ) : Prop :=
  ∃ (L : Finset I) (S : I → Finset A), Fintype.card I ≤ L.card + b ∧
    (∀ i, (S i).card ≤ p) ∧ ∀ J ⊆ L, J.card = f + 1 → ∀ t,
      finrank ℝ (residual P (W t) S J) ≤ (f+1)*q

variable [FiniteDimensional ℝ E] [Finite T] {obs : E → C} {bad : E → Prop}

/-- **Coalition law.** Exact adaptive, finite-randomness, two-error minimax
criterion. Distinct possible signals can defeat different seeds; the upper
bound must beat each coalition with the *same* global design. -/
theorem coalition (h : Hidden obs bad W) :
    CanAudit P obs bad I p q b f ↔ Feasible P W I p q b f := by
  classical
  rw [normal_form]
  constructor
  · rintro ⟨L,S,a,hL,hS,he⟩
    refine ⟨L,S,hL,hS,fun J hJ hcard t => ?_⟩
    let slots := J ×ˢ (Finset.univ : Finset (Fin q))
    rw [← hcard, ← show slots.card = J.card*q by simp [slots]]
    apply reading_bound _ slots (fun z => a z.1 z.2)
    intro x hx hz
    by_contra hn
    obtain ⟨r,hr,ho⟩ := h.realize t x hx.1 hn
    apply he J hJ (by omega) _ hr ho
    constructor
    · intro i hi j hj
      rw [map_smul, hx.2 i hi j hj, smul_zero]
    · intro i hi j
      have ha : a i j x = 0 := hz (i,j) (Finset.mem_product.mpr ⟨hi,Finset.mem_univ _⟩)
      rw [map_smul, ha, smul_zero]
  · rintro ⟨L,S,hL,hS,hcut⟩
    let Tests := {J : Finset I // J ⊆ L ∧ J.card = f+1} × T
    let V (z : Tests) := residual P (W z.2) S z.1.val
    let slots (z : Tests) := z.1.val ×ˢ (Finset.univ : Finset (Fin q))
    have hc (z : Tests) : finrank ℝ (V z) ≤ (slots z).card := by
      rw [show (slots z).card = (f+1)*q by simp [slots, z.1.property.2]]
      exact hcut _ z.1.property.1 z.1.property.2 z.2
    obtain ⟨a,ha⟩ := (simultaneous_iff slots V).mpr hc
    refine ⟨L,S,fun i j => a (i,j),hL,hS,?_⟩
    intro J hJ hsize x hx ho hz
    obtain ⟨K,hK,hcard⟩ := Finset.exists_subset_card_eq hsize
    obtain ⟨hne,t,ht⟩ := h.cover x hx ho
    let z : Tests := (⟨K, hK.trans hJ, hcard⟩, t)
    apply hne
    apply ha z x ⟨ht,fun i hi => hz.1 i (hK hi)⟩
    intro ij hij
    exact hz.2 _ (hK (Finset.mem_product.mp hij).1) ij.2

/-- With scalar information alone the trade is closed-form, including the
case in which the allowed errors can be paid without making observations. -/
theorem scalar_law (h : Hidden obs bad W) :
    CanAudit P obs bad I 0 q b f ↔
      Fintype.card I ≤ b + f ∨ ∀ t, finrank ℝ (W t) ≤ (f+1)*q := by
  classical
  rw [coalition P W h]
  have hn {S : I → Finset A} (hs : ∀ i, (S i).card ≤ 0) (J : Finset I) (t) :
      residual P (W t) S J = W t := by
    apply le_antisymm (fun _ hx => hx.1)
    intro x hx
    refine ⟨hx, fun i _ j hj => ?_⟩
    have := Finset.card_pos.mpr (show (S i).Nonempty from ⟨j,hj⟩)
    exact (Nat.not_lt_of_ge (hs i) this).elim
  constructor
  · rintro ⟨L,S,hL,hS,hcut⟩
    by_cases he : Fintype.card I ≤ b + f
    · exact Or.inl he
    obtain ⟨J,hJ,hcard⟩ := Finset.exists_subset_card_eq (show f+1 ≤ L.card by omega)
    right
    intro t
    rw [← hn hS J t]
    exact hcut J hJ hcard t
  · intro hq
    obtain ⟨L,_,hL⟩ := Finset.exists_subset_card_eq
      (s := (Finset.univ : Finset I)) (n := Fintype.card I - b) (by simp)
    refine ⟨L,fun _ => ∅,by omega,by simp,?_⟩
    intro J hJ hcard t
    rw [hn (by simp)]
    apply hq.resolve_left _ t
    have := Finset.card_le_card hJ
    omega

end
end WhiteBox
