import Approx.SlateUpper
import ConvexReports.Gap
import Approx.Tent

/-! # Convex lift on the projection of a finite action polytope

All outcome rewards must increase along the same fiber direction, possibly
weakly. Choose a mixture maximizing the distinguished height over each
fiber. Its average reward is then concave for every outcome. Decode any
largest component of the mixture. A finite positive margin suffices even
at fibers where the chosen mixture jumps.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Roof
open Targets

variable {Y A : Type*} [Fintype Y] [Fintype A] {d : ℕ} {ε : ℝ}
    {R : A → Vector Y →ₗ[ℝ] ℝ}

def expect (f : A → ℝ) : Vector A →ₗ[ℝ] ℝ := ∑ a, f a • LinearMap.proj a

theorem eval (f w : Vector A) : expect f w = ∑ a, f a * w a := by
  simp [expect,LinearMap.sum_apply]

theorem pure (f : Vector A) (a : A) : expect f (Pi.single a 1) = f a := by
  simp [eval,Pi.single_apply]

/-- A height functional such that every outcome benefits from raising it. -/
def aligned (T : Vector A →ₗ[ℝ] Coord d) (h : Vector A →ₗ[ℝ] ℝ) (B : Y → Vector A) :=
  ∀ w ∈ stdSimplex ℝ A, ∀ v ∈ stdSimplex ℝ A, T w = T v → h w ≤ h v →
    ∀ y, expect (B y) w ≤ expect (B y) v

variable {T : Vector A →ₗ[ℝ] Coord d} {h : Vector A →ₗ[ℝ] ℝ} {B : Y → Vector A}

omit [Fintype Y] in
theorem lift (ha : aligned T h B) :
    ∃ s : Coord d → Vector A, (∀ u ∈ T '' stdSimplex ℝ A, s u ∈ stdSimplex ℝ A) ∧
      (∀ w ∈ stdSimplex ℝ A, ∀ y, expect (B y) w ≤ expect (B y) (s (T w))) ∧
      ∀ y, ConvexOn ℝ (T '' stdSimplex ℝ A) (fun u => -expect (B y) (s u)) := by
  let S := T '' stdSimplex ℝ A
  have exists_lift (u : Coord d) : ∃ v : Vector A, u ∈ S →
      v ∈ stdSimplex ℝ A ∧ T v = u ∧ ∀ w ∈ stdSimplex ℝ A, T w = u → h w ≤ h v := by
    by_cases hu : u ∈ S
    · let D := stdSimplex ℝ A ∩ {w | T w = u}
      have hc : IsCompact D := (isCompact_stdSimplex ℝ A).inter_right
        (isClosed_eq T.continuous_of_finiteDimensional continuous_const)
      obtain ⟨w,hw,he⟩ := hu
      obtain ⟨v,hv,hmax⟩ := hc.exists_isMaxOn ⟨w,hw,he⟩ h.continuous_of_finiteDimensional.continuousOn
      exact ⟨v,fun _ => ⟨hv.1,hv.2,fun _ hx hz => hmax ⟨hx,hz⟩⟩⟩
    exact ⟨0,fun e => (hu e).elim⟩
  choose s hs using exists_lift
  have best (w) (hw : w ∈ stdSimplex ℝ A) := hs (T w) ⟨w,hw,rfl⟩
  have hh (w) (hw : w ∈ stdSimplex ℝ A) := ha w hw _ (best w hw).1 (best w hw).2.1.symm
    ((best w hw).2.2 w hw rfl)
  refine ⟨s,fun u hu => (hs u hu).1,hh,fun y => ⟨(convex_stdSimplex ℝ A).linear_image T,?_⟩⟩
  intro u hu v hv a b ha hb hab
  have hm := hh _ (convex_stdSimplex ℝ A (hs u hu).1 (hs v hv).1 ha hb hab) y
  simp only [map_add,map_smul,(hs u hu).2.1,(hs v hv).2.1,smul_eq_mul] at hm ⊢
  linarith

def reward (B : Y → Vector A) (p : Law Y) (i : A) := ∑ y, p.val y * B y i

theorem average (p : Law Y) (w : Vector A) : ∑ y, p.val y * expect (B y) w =
    ∑ i, reward B p i * w i := by
  simp only [eval,reward,mul_sum,sum_mul,mul_assoc]
  rw [sum_comm]

theorem below {p : Law Y} {i : A} (hi : i ∈ winners (reward B p))
    (w : Vector A) (hw : w ∈ stdSimplex ℝ A) :
    ∑ a, reward B p a * w a ≤ reward B p i := by
  refine (sum_le_sum (s := univ) (fun a _ => mul_le_mul_of_nonneg_right (hi a) (hw.1 a))).trans_eq ?_
  rw [← mul_sum,hw.2,mul_one]

variable [Nonempty A]

/-- Decode an action maximizing the mixing weight, not the atom reward. -/
theorem certify (ha : aligned T h B)
    (hok : ∀ p : Law Y, winners (reward B p) ⊆ near R ε p.val) : can R ε d := by
  obtain ⟨s,hs,hb,hc⟩ := lift ha
  let S := T '' stdSimplex ℝ A
  let L (y : Y) (u : Coord d) := -expect (B y) (s u)
  choose ψ _ hψ using fun u : S => univ.exists_max_image (s u) univ_nonempty
  have point (i : A) : Pi.single i (1:ℝ) ∈ stdSimplex ℝ A := (Reject.point i).property
  refine ⟨S,L,ψ,⟨⟨_,_,point (Classical.arbitrary A),rfl⟩,(convex_stdSimplex ℝ A).linear_image T,hc⟩,fun p => ?_⟩
  obtain ⟨i,_,hi⟩ := univ.exists_max_image (reward B p) univ_nonempty
  have hi' : i ∈ winners (reward B p) := fun j => hi j (mem_univ _)
  have risk_eq (u : S) : risk (Domain.within S L) p.val u = -∑ a, reward B p a * s u a := by
    simp only [risk,Domain.within,L,mul_neg,sum_neg_distrib,average]
  let z : S := ⟨_,_,point i,rfl⟩
  have hz : risk (Domain.within S L) p.val z ≤ -reward B p i := by
    rw [risk_eq,neg_le_neg_iff,← average]
    exact sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
      simpa only [pure] using hb _ (point i) y) (p.property.1 _)
  obtain ⟨δ,hδ,hg⟩ := finite_margin fun a => -reward B p a
  have hd := Tent.size_pos (X := A)
  refine ⟨⟨-reward B p i,?_⟩,z,δ*Tent.avg A,mul_pos hδ (one_div_pos.mpr hd),fun u hu => ?_⟩
  · rintro _ ⟨u,rfl⟩
    rw [risk_eq,neg_le_neg_iff]; exact below hi' _ (hs u u.property)
  have hw := hs u u.property
  have hp : Tent.avg A ≤ s u (ψ u) := by
    have hh := sum_le_card_nsmul univ (s u) _ (hψ u)
    rw [hw.2,nsmul_eq_mul,card_univ] at hh
    exact (div_le_iff₀' hd).mpr hh
  have hm : δ ≤ reward B p i - reward B p (ψ u) := by
    by_contra! hn
    have hh := hg (ψ u) (fun c => by linarith [hi' c])
    exact hu (hok p (fun c => neg_le_neg_iff.mp (hh c)))
  have hh := (mul_le_mul hm hp (one_div_pos.mpr hd).le (hδ.le.trans hm)).trans
    (single_le_sum (s := univ) (f := fun a => (reward B p i-reward B p a)*s u a)
      (fun a _ => mul_nonneg (sub_nonneg.mpr (hi' a)) (hw.1 a)) (mem_univ (ψ u)))
  simp only [sub_mul,sum_sub_distrib,← mul_sum,hw.2,mul_one] at hh
  rw [risk_eq u]; exact (add_le_add_left hz _).trans (by linarith)

end ConvexReports.Approx.Roof
