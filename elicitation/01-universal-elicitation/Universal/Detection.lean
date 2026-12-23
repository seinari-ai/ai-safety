import Universal.Selection

/-! # Countable detection with uncountably many reports
A wrong move among laws on a finite alphabet can be tested on a countable
subfamily whenever the cells trapped in exposed faces have countable range.
In particular every open cone, convex or not, has this property.
-/
noncomputable section
open Set Filter MeasureTheory Elicitation Topology TopologicalSpace
open scoped Classical
namespace Universal
namespace Selection

variable {X Y R : Type*} [Fintype Y]

def Trapped (x : X → V Y) (Γ : X → R) := {r | r ∈ range Γ ∧ ¬ Free x Γ r}

/-- For any prescribed countable part, obtain a countable enlargement on which
*every* weak loss extends with the occupied rows unchanged. -/
theorem determining (x : X → V Y) (Γ : X → R) (few : (Trapped x Γ).Countable)
    (A : Set X) (ha : A.Countable) : ∃ C : Set X, C.Countable ∧ A ⊆ C ∧ ∀ L, Sound x Γ C L →
      ∃ G : R → V Y, (∀ p q, x p ⬝ᵥ G (Γ p) ≤ x p ⬝ᵥ G (Γ q)) ∧ ∀ a ∈ C, G (Γ a) = L (Γ a) := by
  rcases isEmpty_or_nonempty X with empty | has
  · exact ⟨A,ha,Subset.rfl,fun L _ => ⟨L,fun a => isEmptyElim a,fun _ _ => rfl⟩⟩
  obtain ⟨px⟩ := has
  choose b hb using fun r : Trapped x Γ => r.property.1
  let := few.to_subtype
  obtain ⟨D,hD,sub,hs,hc⟩ := sample_with x Γ (insert px (A ∪ range b))
    ((ha.union (countable_range b)).insert px)
  refine ⟨D,hD,fun a h => sub (Or.inr (Or.inl h)),fun L h => ?_⟩
  have get (r : R) : ∃ v, (r ∈ range Γ → Fits x Γ D L r v) ∧ (r ∈ Γ '' D → v = L r) := by
    by_cases act : r ∈ Γ '' D
    · obtain ⟨a,ha,rfl⟩ := act
      exact ⟨_,fun _ => old h hc a ha,fun _ => rfl⟩
    by_cases mem : r ∈ range Γ
    · have free : Free x Γ r := by
        by_contra hn
        let t : Trapped x Γ := ⟨r,mem,hn⟩
        exact act ⟨b t,sub (Or.inr (Or.inr (mem_range_self t))),hb t⟩
      obtain ⟨v,hv⟩ := free_row h hs free px (sub (Or.inl rfl))
      exact ⟨v,fun _ => hv,fun a => (act a).elim⟩
    exact ⟨L r,fun a => (mem a).elim,fun _ => rfl⟩
  choose G fit eq using get
  have good (p) := fit (Γ p) (mem_range_self p)
  exact ⟨G,fun a b => (good a).2 a rfl _ (good b).1,fun a h => eq _ (mem_image_of_mem _ h)⟩

end Selection

open Selection
variable {Y R : Type*} [MeasurableSpace Y] [Fintype Y] [MeasurableSingletonClass Y]
    {P : Set (ProbabilityMeasure Y)}

abbrev pos (p : P) := masses p.val

theorem atomDot (p : P) (g : Tests P) : pos p ⬝ᵥ g.val = expect p g := by
  change _ = ∫ i, g.val i ∂p.val.toMeasure
  rw [integral_fintype Integrable.of_finite]
  rfl

/-- Countably many occupied cells can be entirely contained in proper exposed
faces of the conic hull. No assumption is made on the other cells. -/
theorem detection (Γ : P → R) (few : (Trapped pos Γ).Countable) :
    AllCountable Γ ↔ Irreversible (weakDrift Γ) := by
  refine ⟨fun count => (no_reverse_iff _).mpr fun p q ne => ?_,allCountable_of_irreversible⟩
  obtain ⟨C,hC,sub,ext⟩ := determining pos Γ few {p,q} ((countable_singleton q).insert p)
  let Q := Subtype.val '' C
  have incl : Q ⊆ P := by rintro _ ⟨a,_,rfl⟩; exact a.property
  let i (a) (h : a ∈ C) : Q := ⟨_,a,h,rfl⟩
  obtain ⟨L,hL⟩ := count Q incl (hC.image _)
  have strict (a) (ha : a ∈ C) (b) (hb : b ∈ C) (ne : Γ a ≠ Γ b) :
      pos a ⬝ᵥ L (Γ a) < pos a ⬝ᵥ L (Γ b) := by
    let g (r) : Tests Q := ⟨L r,hL.1 r⟩
    have h : expect (i a ha) (g (Γ a)) < expect (i a ha) (g (Γ b)) :=
      (singleton_min_iff _ _).mp (hL.2 (i a ha)) (Γ b) ne
    rw [← atomDot,← atomDot] at h
    exact h
  have snd : Sound pos Γ C L := by
    intro a ha b hb
    rcases eq_or_ne (Γ a) (Γ b) with eq|ht
    · rw [eq]
    exact (strict a ha b hb ht).le
  obtain ⟨G,hG,eq⟩ := ext L snd
  let g (r) : Tests P := ⟨G r,measurable_of_finite _,fun _ => Integrable.of_finite⟩
  refine ⟨g,fun a b => ?_,?_⟩
  · rw [← atomDot,← atomDot]
    exact hG a b
  · have hp : p ∈ C := sub (Or.inl rfl)
    have hq : q ∈ C := sub (Or.inr rfl)
    rw [← atomDot,← atomDot]
    change pos p ⬝ᵥ G (Γ p) < pos p ⬝ᵥ G (Γ q)
    rw [eq p hp,eq q hq]
    exact strict p hp q hq ne

omit [MeasurableSingletonClass Y] in
theorem open_free (Γ : P → R) (ho : IsOpen (massCone P)) : Trapped pos Γ = ∅ := by
  apply eq_empty_of_forall_notMem
  rintro _ ⟨⟨p,rfl⟩,hn⟩
  apply hn
  intro v nonneg zero q
  have mem : pos p ∈ massCone P := ⟨p,1,one_pos,(one_smul _ _).symm⟩
  have h : Continuous (fun t : ℝ => pos p - t • pos q) :=
    continuous_const.sub (continuous_id.smul continuous_const)
  have ev : ∀ᶠ t : ℝ in 𝓝 0, pos p - t • pos q ∈ massCone P :=
    (h.tendsto _).eventually (ho.mem_nhds (by simpa using mem))
  obtain ⟨t,ht,a,c,hc,eq⟩ := ev.exists_gt
  have hh := congrArg (fun w => w ⬝ᵥ v) eq
  simp only [sub_dotProduct,smul_dotProduct,smul_eq_mul] at hh
  have ha : 0 ≤ c * (pos a ⬝ᵥ v) := mul_nonneg hc.le (nonneg a)
  change pos p ⬝ᵥ v - t * (pos q ⬝ᵥ v) = c * (pos a ⬝ᵥ v) at hh
  apply le_antisymm _ (nonneg _)
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [ha,hh,zero p rfl]

theorem open_detection (Γ : P → R) (ho : IsOpen (massCone P)) :
    AllCountable Γ ↔ Irreversible (weakDrift Γ) := detection _ (by rw [open_free Γ ho]; exact countable_empty)

theorem open_countable (Γ : P → R) (ho : IsOpen (massCone P)) (hc : Convex ℝ (massCone P)) :
    Elicitable Γ ↔ AllCountable Γ := (open_laws Γ ho hc).trans (open_detection Γ ho).symm

theorem simplex_countable [Nonempty Y] (Γ : interiorLaws Y → R) : Elicitable Γ ↔ AllCountable Γ := by
  apply (open_simplex Γ).trans
  symm
  apply open_detection
  rw [interior_massCone,show {x : Y → ℝ | ∀ i, 0 < x i} =
    ⋂ i, (fun x : Y → ℝ => x i) ⁻¹' Ioi 0 from by ext; simp]
  exact isOpen_iInter_of_finite fun i => isOpen_Ioi.preimage (continuous_apply i)

end Universal
