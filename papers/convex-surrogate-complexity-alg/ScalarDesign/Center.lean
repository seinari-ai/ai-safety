import ConvexReports.Square
import Mathlib.LinearAlgebra.Dual.Basis

/-!
A binary experiment: the center must be called false and all laws in a
compact set S true. Any convex calibration yields a linear measurement
whose fiber at the center misses S. A squared loss gives the converse.
-/

open Set Module ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign.Center

variable {Y K : Type*} [Fintype Y] [Fintype K]

abbrev V (T : Type*) := T → ℝ

def law (p : V Y) (S : Set (V Y)) : Option S → V Y
  | none => p
  | some q => q.val

def truth (S : Set (V Y)) (i : Option S) : Set Bool := {i.isSome}

def Avoids (p : V Y) (S : Set (V Y)) (K : Type*) :=
  ∃ F : V Y →ₗ[ℝ] V K, ∀ q ∈ S, F q ≠ F p

variable {p : V Y} {S : Set (V Y)}

/-- The necessity argument works with nonattained risks and arbitrary S. -/
theorem extract (hp : ∀ y, 0 < p y) (hs : ∀ q ∈ S, ∀ y, 0 ≤ q y)
    (h : CalibratesVia (law p S) (truth S) (V K)) : Avoids p S K := by
  obtain ⟨L,f,hc,ha⟩ := h
  have hn (y) : 0 ≤ p y := (hp y).le
  obtain ⟨D⟩ := flat_exists hc hn (ha none).1
  let e := (Pi.basisFun ℝ K).toDualEquiv.symm
  refine ⟨e.toLinearMap.comp D.plane.price,fun q hq he => ?_⟩
  have hz : D.plane.price q = 0 := (e.injective he).trans D.balance
  let j : S := ⟨q,hq⟩
  have hP (i : Option S) (y : Y) : 0 ≤ law p S i y := by
    cases i with
    | none => exact hn y
    | some s => exact hs s.val s.property y
  obtain ⟨a,ho⟩ := D.compatible hn hP ha {none,some j}
    (fun _ _ y hy => ((hp y).ne' hy).elim) (by
      intro i hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact D.balance
      · exact hz)
  have h1 : a = false := ho none (by simp)
  have h2 : a = true := ho (some j) (by simp)
  exact Bool.false_ne_true (h1.symm.trans h2)

/-- Compactness makes the distance test robust uniformly over a continuum. -/
theorem realize {m : ℝ} (hm : 0 < m) (hp : ∑ y, p y = m)
    (hs : ∀ q ∈ S, ∑ y, q y = m) (hc : IsCompact S) (h : Avoids p S K) :
    BothVia (law p S) (truth S) (V K) := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨δ,hδ,hd⟩ := hc.exists_forall_le'
    (f := fun q => dist (F q) (F p))
    (F.continuous_of_finiteDimensional.dist continuous_const).continuousOn
    (a := (0 : ℝ)) (fun q hq => dist_pos.mpr (hF q hq))
  let f (v : V K) : Bool := if dist v (F p) < δ/2 then false else true
  have eq (i : Option S) : ∑ y, law p S i y = m := by
    cases i with
    | none => exact hp
    | some s => exact hs _ s.property
  refine linear_upper hm eq (fun k => (LinearMap.proj k).comp F) f (fun i => ?_)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ/2,by positivity,fun u hu => ?_⟩
  change dist u (F (law p S i)) < δ/2 at hu
  cases i with
  | none => exact if_pos hu
  | some s =>
    have he := dist_triangle (F s.val) u (F p)
    rw [dist_comm (F s.val) u] at he
    change dist u (F s.val) < δ/2 at hu
    exact if_neg (by linarith [hd _ s.property] : ¬dist u (F p) < δ/2)

/-- Eliminate the infinite-dimensional search over convex functions. -/
theorem iff_avoids (hp : ∀ y, 0 < p y) (hs : ∀ q ∈ S, ∀ y, 0 ≤ q y)
    {m : ℝ} (hm : 0 < m) (hm₀ : ∑ y, p y = m) (hm₁ : ∀ q ∈ S, ∑ y, q y = m)
    (hc : IsCompact S) : CalibratesVia (law p S) (truth S) (V K) ↔ Avoids p S K :=
  ⟨extract hp hs,fun h => (realize hm hm₀ hm₁ hc h).calibrate⟩

variable {J I : Type*} [Finite I]

def patches (v : J → I → V Y) : Set (V Y) := ⋃ j, convexHull ℝ (range (v j))

omit [Fintype Y] in
theorem compact [Finite J] (v : J → I → V Y) : IsCompact (patches v) :=
  isCompact_iUnion fun j => (finite_range (v j)).isCompact_convexHull ℝ

/-- One strict linear functional per patch, acting on the same measurements. -/
theorem bilinear (p : V Y) (v : J → I → V Y) :
    Avoids p (patches v) K ↔ ∃ (F : V Y →ₗ[ℝ] V K) (c : J → V K →ₗ[ℝ] ℝ),
      ∀ j i, c j (F p) < c j (F (v j i)) := by
  constructor
  · rintro ⟨F,hF⟩
    have sep (j : J) : ∃ g : V K →ₗ[ℝ] ℝ, ∀ i, g (F p) < g (F (v j i)) := by
      let A := convexHull ℝ (range (v j))
      have hn : F p ∉ F '' A := by
        rintro ⟨q,hq,he⟩
        exact hF _ (mem_iUnion.mpr ⟨j,hq⟩) he
      have ha : Convex ℝ (F '' A) := (convex_convexHull ℝ _).linear_image F
      have hc : IsCompact A := (finite_range (v j)).isCompact_convexHull ℝ
      obtain ⟨g,t,ht,hg⟩ := geometric_hahn_banach_point_closed ha
        (hc.image F.continuous_of_finiteDimensional).isClosed hn
      exact ⟨g.toLinearMap,fun i => ht.trans (hg _ ⟨_,subset_convexHull ℝ _ (mem_range_self i),rfl⟩)⟩
    choose c hc using sep
    exact ⟨F,c,hc⟩
  rintro ⟨F,c,hc⟩
  refine ⟨F,fun q hq he => ?_⟩
  obtain ⟨j,hj⟩ := mem_iUnion.mp hq
  have hh : c j (F p) < c j (F q) := by
    refine convexHull_min ?_ (convex_halfSpace_gt ((c j).comp F).isLinear (c j (F p))) hj
    rintro _ ⟨i,rfl⟩
    exact hc j i
  exact hh.ne (congrArg (c j) he.symm)

end ScalarDesign.Center
