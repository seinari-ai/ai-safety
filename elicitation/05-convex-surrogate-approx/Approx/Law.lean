import ConvexReports.Marking
import ConvexReports.Rewards

/-!
# The regret radius of an arrangement of marked sites

A transversal assigns to each candidate decision a law witnessing its failure,
and a competing decision. The test consults the heights and the target score
matrix. There are no surrogate sections, links or target tie choices in it.
-/

noncomputable section
open Set Module
open scoped Classical
namespace ConvexReports.Approx

variable {A I Y E : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {P : I → Vector Y} {R : A → Vector Y →ₗ[ℝ] ℝ} {ε δ : ℝ} {d : ℕ}

/-- The error budget is closed, including at zero. -/
def near (R : A → Vector Y →ₗ[ℝ] ℝ) (ε : ℝ) (p : Vector Y) : Set A :=
  {a | ∀ b, R b p - R a p ≤ ε}

omit [Fintype Y] in
theorem mono (h : ε ≤ δ) (p : Vector Y) : near R ε p ⊆ near R δ p :=
  fun _ ha b => (ha b).trans h

omit [Fintype Y] in
theorem zero (p : Vector Y) : near R 0 p = Rewards.optimal R p := by
  ext a; simp [near,Rewards.optimal,winners]

theorem enlarge {Γ Δ : I → Set A} (h : ∀ i, Γ i ⊆ Δ i) (hc : BothVia P Γ E) : BothVia P Δ E := by
  obtain ⟨L,ψ,hL,he,hc⟩ := hc
  refine ⟨L,ψ,hL,fun i => ⟨(he i).1,fun u hu => h i ((he i).2 u hu)⟩,fun i => ?_⟩
  obtain ⟨hf,u,η,hη,hg⟩ := hc i
  exact ⟨hf,u,η,hη,fun v hv => hg v (mt (@h i _) hv)⟩

/-- A score matrix on an indexed experiment may depend on the index itself. -/
def allowed (B : I → A → ℝ) (ε : ℝ) (i : I) : Set A := {a | ∀ b, B i b - B i a ≤ ε}

/-- A transversal can reuse indices. Its simultaneous test is at a single
barycenter in the hull of all sites, with a distinct vertical fiber per outcome. -/
def radius (M : Marks Y I E) (P : I → Vector Y) (B : I → A → ℝ) (t : Vector I) (ε : ℝ) :=
  ∀ (f : A → I) (b : A → A), ∀ x ∈ M.base, (∀ a, M.bill P (f a) x ≤ t (f a)) →
    ∃ a, B (f a) (b a) - B (f a) a ≤ ε

theorem radius_iff (M : Marks Y I E) (B : I → A → ℝ) (t : Vector I) :
    radius M P B t ε ↔ M.covers P (allowed B ε) t := by
  constructor
  · intro hr x hx
    by_contra! hn
    have hf (a : A) : ∃ i, M.bill P i x ≤ t i ∧ ∃ b, ε < B i b - B i a := by
      obtain ⟨i,hi,ha⟩ := hn a
      simp only [allowed,mem_ofPred_eq,not_forall,not_le] at ha
      exact ⟨i,hi,ha⟩
    choose f hf b hb using hf
    obtain ⟨a,ha⟩ := hr f b x hx hf
    exact (hb a).not_ge ha
  · intro hc f b x hx hf
    obtain ⟨a,ha⟩ := hc x hx
    exact ⟨a,ha (f a) (hf a) (b a)⟩

theorem law [Nonempty I] (hp : ∀ i y, 0 ≤ P i y) (B : I → A → ℝ) :
    Domain.CanCalibrate P (allowed B ε) E ↔
    ∃ M : Marks Y I E, M.regular ∧ ∃ a t : Vector I,
      (∀ i, ∀ x ∈ M.base, a i ≤ M.bill P i x) ∧ (∀ i, M.cost P i < t i) ∧ radius M P B t ε := by
  simp only [Domain.calibration_iff_marks hp,Marks.gapData,radius_iff]

open Rewards

/-- The unrestricted simplex experiment. -/
abbrev laws (Y : Type*) [Fintype Y] : Simplex Y → Vector Y := Subtype.val

def can (R : A → Vector Y →ₗ[ℝ] ℝ) (ε : ℝ) (d : ℕ) :=
  Domain.CanCalibrate (laws Y) (fun p => near R ε p.val) (Coord d)

theorem via (h : can R ε d) : Via (laws Y) (fun p => near R ε p.val) (Coord d) :=
  Domain.via_iff.mpr (.inr h)

theorem can_of_both (h : BothVia (laws Y) (fun p => near R ε p.val) E)
    [FiniteDimensional ℝ E] (he : finrank ℝ E = d) : can R ε d := by
  subst d
  obtain ⟨L,ψ,hL,hc⟩ := h.calibrate
  let e := (finBasis ℝ E).equivFun
  let S := (univ : Set (Coord (finrank ℝ E)))
  let f (u : S) := e.symm u.val
  have hs : Function.Surjective f := fun x => ⟨⟨e x,mem_univ _⟩,e.symm_apply_apply x⟩
  refine ⟨S,fun y u => L y (e.symm u),ψ ∘ f,⟨univ_nonempty,convex_univ,fun y =>
    ⟨convex_univ,fun u _ v _ a b ha hb hab => ?_⟩⟩,fun i => ?_⟩
  · simp only [map_add,map_smul]; exact (hL y).2 (mem_univ _) (mem_univ _) ha hb hab
  obtain ⟨⟨b,hb⟩,x,η,hη,hg⟩ := hc i
  obtain ⟨u,rfl⟩ := hs x
  refine ⟨⟨b,?_⟩,u,η,hη,fun v => hg (f v)⟩
  rintro _ ⟨v,rfl⟩; exact hb (mem_range_self (f v))

theorem upper [Fintype A] (a : A) (hε : 0 ≤ ε) : can R ε (rank R a) := by
  refine can_of_both (Rewards.upper one_pos (fun p : Simplex Y => p.property.2) a ?_) (dim_coord _)
  exact fun _ _ ha b => (sub_nonpos.mpr (ha b)).trans hε

variable [Fintype A] [Nonempty A]

/-- The least feasible ambient dimension. -/
def dim (R : A → Vector Y →ₗ[ℝ] ℝ) {ε : ℝ} (hε : 0 ≤ ε) :=
  Nat.find (show ∃ d, can R ε d from ⟨_,upper (Classical.arbitrary A) hε⟩)

theorem spec (R : A → Vector Y →ₗ[ℝ] ℝ) (hε : 0 ≤ ε) : can R ε (dim R hε) := Nat.find_spec _

theorem minimal (hε : 0 ≤ ε) (h : can R ε d) : dim R hε ≤ d := Nat.find_min' _ h

theorem antitone (hε : 0 ≤ ε) (h : ε ≤ δ) : dim R (hε.trans h) ≤ dim R hε := by
  apply minimal
  obtain ⟨S,L,ψ,hL,hc⟩ := spec R hε
  refine ⟨S,L,ψ,hL,fun i => ?_⟩
  obtain ⟨hf,u,η,hη,hg⟩ := hc i
  exact ⟨hf,u,η,hη,fun v hv => hg v (fun he => hv (mono h _ he))⟩

theorem threshold [Nonempty (Simplex Y)] (hε : 0 ≤ ε) : dim R hε ≤ d ↔
    ∃ k ≤ d, ∃ M : Marks Y (Simplex Y) (Coord k), M.regular ∧ ∃ a t : Vector (Simplex Y),
      (∀ i, ∀ x ∈ M.base, a i ≤ M.bill (laws Y) i x) ∧ (∀ i, M.cost (laws Y) i < t i) ∧
      radius M (laws Y) (fun i b => R b i.val) t ε := by
  have eq (k : ℕ) := law (E := Coord k) (ε := ε) (P := laws Y)
    (fun i => i.property.1) (fun i b => R b i.val)
  exact ⟨fun h => ⟨_,h,(eq _).mp (spec R hε)⟩,by
    rintro ⟨k,hk,ht⟩; exact (minimal hε ((eq k).mpr ht)).trans hk⟩

end ConvexReports.Approx
