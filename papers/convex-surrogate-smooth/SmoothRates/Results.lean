import SmoothRates.OrdinalStrict
import SmoothRates.ShellRank

/-!
# Exact least dimensions on the same class of Euclidean report spaces

The structural lower bounds in the source modules allow weaker assumptions.
Here the extrema and witnesses use a common interface, so the different
quantifiers over reports, laws and rates can be compared directly.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates

structure Candidate (Y A : Type) where
  Report : Type
  [group : NormedAddCommGroup Report]
  [space : InnerProductSpace ℝ Report]
  [finite : FiniteDimensional ℝ Report]
  L : Loss Y Report
  ψ : Report → A
  convex : ConvexLoss L

attribute [instance] Candidate.group Candidate.space Candidate.finite

namespace Candidate
variable {Y A : Type}

def dim (C : Candidate Y A) := finrank ℝ C.Report
def regular (C : Candidate Y A) := ∃ M, ∀ y, Smooth M (C.L y)
def strict (C : Candidate Y A) := ∀ y, StrictConvexOn ℝ univ (C.L y)
def strong (C : Candidate Y A) := ∃ m, 0 < m ∧ ∀ y, StrongConvexOn univ m (C.L y)
def panels (C : Candidate Y A) := ∃ (B : Type) (_ : Finite B) (_ : Nonempty B)
    (D : B → Panel Y C.Report), C.L = Panel.roof D

def sizes (f : Candidate Y A → Prop) := {d : ℕ | ∃ C, f C ∧ C.dim = d}

theorem least {f : Candidate Y A → Prop} {d : ℕ} {C : Candidate Y A}
    (h : f C) (hd : C.dim = d) (hl : ∀ B, f B → d ≤ B.dim) : IsLeast (sizes f) d := by
  refine ⟨⟨C,h,hd⟩,?_⟩
  rintro _ ⟨B,hB,rfl⟩
  exact hl B hB

theorem strong_strict {C : Candidate Y A} (h : C.strong) : C.strict := by
  obtain ⟨_,hm,hh⟩ := h
  exact fun y => (hh y).strictConvexOn hm

variable [Fintype Y] {I : Type} (P : I → Vector Y) (D : I → A → ℝ)

def rate (C : Candidate Y A) := ∃ c, Transfer P D C.L C.ψ c

theorem pull {E F : Type} {L : Loss Y E} {ψ : E → A} {c : ℝ}
    (e : F → E) (he : Function.Surjective e) (ht : Transfer P D L ψ c) :
    Transfer P D (fun y => L y ∘ e) (ψ ∘ e) c := by
  refine ⟨ht.pos,fun i => ?_,fun i b hb u => ht.gap i b ?_ (e u)⟩
  · obtain ⟨a,ha⟩ := ht.finite i
    exact ⟨a,forall_mem_range.mpr fun u => ha (mem_range_self (e u))⟩
  · intro v
    obtain ⟨z,rfl⟩ := he v
    exact hb z

end Candidate
open Candidate

namespace Ordinal
variable {n : ℕ} {τ : ℝ}

abbrev Choice (n : ℕ) := Candidate (Label n) (Label n)

def calibrated (τ : ℝ) (C : Choice n) := Calibrated mass (target τ) C.L C.ψ

/-- Four exact minima with the same target, experiment, report convention and link class. -/
theorem dimensions (ht : 0 < τ) (hu : τ < 1) (hn : 0 < n) :
    IsLeast (sizes fun C : Choice n => C.regular ∧ rate mass (gap τ) C) 1 ∧
    IsLeast (sizes fun C : Choice n => C.regular ∧ C.strict ∧ calibrated τ C) (min 2 n) ∧
    IsLeast (sizes fun C : Choice n => C.regular ∧ C.strict ∧ rate mass (gap τ) C) 2 ∧
    IsLeast (sizes fun C : Choice n => C.regular ∧ C.strong ∧ calibrated τ C ∧
      rate mass (Root (gap τ)) C) n := by
  obtain ⟨K,φ,M,hK,hM,hφ,_⟩ := scalar_smooth hu ht n (α := 1/2) (by norm_num) (by norm_num)
  let U : Choice n := { Report := ℝ, L := K, ψ := φ, convex := hK }
  obtain ⟨S,hS,⟨B,_,hB⟩,hc⟩ := strict_fast_upper ht hu n (α := 1/2) (by norm_num) (by norm_num)
  let V : Choice n := { Report := S.Report, L := S.loss, ψ := S.link, convex := S.convex }
  obtain ⟨L,ψ,hh,hr,ha⟩ := sharp hu n
  have hstrict (y) := (hh y).1.strictConvexOn (by norm_num)
  let W : Choice n := { Report := Report n, L := L, ψ := ψ, convex := fun y => (hstrict y).convexOn }
  have hw : W.dim = n := finrank_euclideanSpace_fin
  have hs (C : Choice n) (h : C.regular ∧ C.strict ∧ calibrated τ C) : min 2 n ≤ C.dim :=
    single_lower ht hu (Single.of_strict h.2.1) h.2.2
  refine ⟨least (C := U) ⟨⟨M,hM⟩,_,hφ⟩ (finrank_self ℝ) ?_,?_,
    least (C := V) ⟨⟨B,hB⟩,hS,_,S.transfer⟩ S.dim ?_,
    least (C := W) ⟨⟨2,fun y => (hh y).2⟩,⟨2,by norm_num,fun y => (hh y).1⟩,ha,_,hr⟩ hw ?_⟩
  · rintro C ⟨_,_,h⟩
    exact positive ht hu hn (h.calibration fun p a => (gap_iff hu p a).mpr)
  · rcases le_total 2 n with h|h
    · exact least (C := V) ⟨⟨B,hB⟩,hS,hc⟩ (S.dim.trans (min_eq_left h).symm) hs
    · exact least (C := W) ⟨⟨2,fun y => (hh y).2⟩,hstrict,ha⟩ (hw.trans (min_eq_right h).symm) hs
  · rintro C ⟨_,h,_,hr'⟩
    exact strict_fast_lower ht hu hn h hr'
  · rintro C ⟨_,⟨_,hm,h⟩,hcal,_⟩
    exact strong_lower ht hu hm h hcal

end Ordinal
namespace Shells
variable {J : Type} [Fintype J]

abbrev Choice (J : Type) := Candidate (Outcome J) (Action J)
abbrev Report (J : Type) := EuclideanSpace ℝ J

def flat : Report J ≃ₗ[ℝ] Vector J := WithLp.linearEquiv 2 ℝ _

theorem euclidean_window (y : Outcome J) : Window 0 2 (linear y ∘ (flat (J := J))) := by
  intro x
  obtain ⟨g,hg⟩ := linear_window y (flat x)
  refine ⟨g.comp flat.toLinearMap,fun z => ?_⟩
  have he : ‖flat z - flat x‖ ≤ ‖z-x‖ := by
    rw [← map_sub]
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    exact fun i => PiLp.norm_apply_le (z-x) i
  change 0 * ‖z-x‖^2 ≤ linear y (flat z) - linear y (flat x) - g (flat (z-x)) ∧
    linear y (flat z) - linear y (flat x) - g (flat (z-x)) ≤ 2 * ‖z-x‖^2
  rw [map_sub flat]
  exact ⟨by simpa using (hg (flat z)).1, (hg (flat z)).2.trans (by gcongr)⟩

def euclideanPieces (J : Type) [Fintype J] (b : Bool) : Panel (Outcome J) (Report J) :=
  ⟨fun y => ((pieces J b).slope y).comp flat.toLinearMap, (pieces J b).offset⟩

theorem linear_lower (j : J) (C : Choice J) (h : rate (P (j := j)) gap C) :
    Fintype.card J ≤ C.dim := by
  obtain ⟨c,ht⟩ := h
  apply lower (j := j) (L := C.L) (S := univ) (φ := fun u => C.ψ u.val) (c := c)
    ⟨univ_nonempty,convex_univ,C.convex⟩
  exact pull _ _ Subtype.val (fun x => ⟨⟨x,mem_univ _⟩,rfl⟩) ht

/-- A single experiment with three exact minima. The polyhedral bound uses
ordinary calibration, the smooth bound uses uniform transfer. -/
theorem dimensions (j : J) :
    IsLeast (sizes fun C : Choice J => C.regular ∧ C.strong ∧ rate (P (j := j)) (Root gap) C) 1 ∧
    IsLeast (sizes fun C : Choice J => C.regular ∧ rate (P (j := j)) gap C) (Fintype.card J) ∧
    IsLeast (sizes fun C : Choice J => C.panels ∧ Calibrated (P (j := j)) correct C.L C.ψ)
      (Fintype.card J) := by
  let U : Choice J := { Report := ℝ, L := scalar j, ψ := read J, convex := fun y => (regular j y).2.2 }
  let V : Choice J :=
    { Report := Report J, L := fun y => linear y ∘ flat, ψ := answers ∘ flat
      convex := fun y => (euclidean_window y).convex le_rfl }
  let W : Choice J :=
    { Report := Report J, L := Panel.roof (euclideanPieces J), ψ := answers ∘ flat
      convex := Panel.roof_convex (Panel.bounded_finite _) }
  have hu : U.strong := ⟨2*1,by norm_num,fun y => (regular j y).1.strong⟩
  have hv : V.regular := ⟨2*2,fun y => (euclidean_window y).smooth le_rfl (by norm_num)⟩
  have hw : Transfer (P (j := j)) gap W.L W.ψ 2 := pull _ _ flat flat.surjective (hinge_rate j)
  refine ⟨least (C := U) ⟨⟨2,fun y => (regular j y).2.1⟩,hu,_,root_rate j⟩ (finrank_self ℝ) ?_,
    least (C := V) ⟨hv,_,pull _ _ flat flat.surjective (linear_rate j)⟩ finrank_euclideanSpace
      (fun C h => linear_lower j C h.2),
    least (C := W) ⟨⟨Bool,inferInstance,inferInstance,euclideanPieces J,rfl⟩,
      hw.calibration (fun d a hn => lt_of_le_of_ne (gap_nonneg d a) (Ne.symm hn))⟩
      finrank_euclideanSpace ?_⟩
  · rintro C ⟨_,_,_,h⟩
    exact positive h
  · rintro C ⟨⟨T,hT,hN,D,he⟩,hc⟩
    rw [he] at hc
    exact poly_lower D hc

end Shells
end SmoothRates
