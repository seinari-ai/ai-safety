import Approx.Roof

/-! # The inner ball test for full dimension

Measure the radius by the spread of action values in the image of the
difference map. Each direction calls for a law that rules out all actions
at least half a spread below a maximizer. These demands persist locally,
even when a maximizing action changes, and are convex in the law. Thus
one may continuously choose the laws without choosing any inverse of the
difference map. Antipodal laws then have disjoint acceptable sets.
-/

noncomputable section
open Module Filter Topology
open scoped Classical
namespace ConvexReports.Approx.Inball
open Rewards Targets Targets.Sphere

variable {A Y : Type*} [Fintype A] [Fintype Y] {R : A → Vector Y →ₗ[ℝ] ℝ} {o : A} {ε : ℝ}

abbrev V (R : A → Vector Y →ₗ[ℝ] ℝ) (o : A) := (diff R o).range

def body (R : A → Vector Y →ₗ[ℝ] ℝ) (o : A) := (diff R o).rangeRestrict '' stdSimplex ℝ Y

def inside (R : A → Vector Y →ₗ[ℝ] ℝ) (o : A) (r : ℝ) :=
  ∀ v : V R o, (∀ i j, v.val i - v.val j ≤ r) → v ∈ interior (body R o)

omit [Fintype Y] in
theorem extremes (x : Shell (V R o)) : ∃ i j, 0 < x.val.val i - x.val.val j ∧
    ∀ b a, x.val.val b - x.val.val a ≤ x.val.val i - x.val.val j := by
  let _ : Nonempty A := ⟨o⟩
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image x.val.val Finset.univ_nonempty
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_min_image x.val.val Finset.univ_nonempty
  have hx (b a : A) := sub_le_sub (hi b (Finset.mem_univ _)) (hj a (Finset.mem_univ _))
  refine ⟨i,j,?_,hx⟩
  by_contra! hn
  have hz : x.val.val o = 0 := by
    obtain ⟨p,hp⟩ := x.val.property
    rw [← hp]; simp [diff]
  have he : x.val = 0 := Subtype.ext (funext fun a =>
    (show x.val.val a = 0 by linarith [hx a o,hx o a]))
  have hh := mem_sphere_zero_iff_norm.mp x.property
  simp [he] at hh

def demands (ε : ℝ) (x : Shell (V R o)) :=
  {p ∈ stdSimplex ℝ Y | ∀ b a, (∀ i j, x.val.val i - x.val.val j ≤ 2*(x.val.val b - x.val.val a)) →
    ε < R b p - R a p}

theorem convex (ε : ℝ) (x : Shell (V R o)) : Convex ℝ (demands ε x) := by
  intro p hp q hq a b ha hb he
  refine ⟨convex_stdSimplex ℝ Y hp.1 hq.1 ha hb he, fun i j hij => ?_⟩
  exact convex_halfSpace_gt (R i - R j).isLinear ε (hp.2 i j hij) (hq.2 i j hij) ha hb he

theorem obtain_law (hε : 0 ≤ ε) (h : inside R o (2*ε)) (x : Shell (V R o)) :
    ∃ p, p ∈ demands ε x := by
  obtain ⟨i,j,hij,hmax⟩ := extremes x
  let t := 2*ε/(x.val.val i-x.val.val j)
  have ht : 0 ≤ t := div_nonneg (by positivity) hij.le
  have hm : t • x.val ∈ interior (body R o) := by
    refine h _ fun b a => ?_
    change t * x.val.val b - t * x.val.val a ≤ _
    rw [← mul_sub]
    exact (mul_le_mul_of_nonneg_left (hmax b a) ht).trans_eq (div_mul_cancel₀ _ hij.ne')
  have hc : Continuous (fun r : ℝ => r • x.val) := continuous_id.smul continuous_const
  have he : ∀ᶠ r in 𝓝 t, r • x.val ∈ body R o := hc.continuousAt (mem_interior_iff_mem_nhds.mp hm)
  obtain ⟨r,hr,p,hp,hx⟩ := he.exists_gt
  have hs := (div_lt_iff₀ hij).mp hr
  refine ⟨p,hp,fun b a ha => ?_⟩
  have hb (k : A) : R k p - R o p = r * x.val.val k := congrFun (congrArg Subtype.val hx) k
  linarith only [hb a,hb b,hs,mul_le_mul_of_nonneg_left (ha i j) (ht.trans hr.le)]

theorem local_law (hε : 0 ≤ ε) (h : inside R o (2*ε)) (x : Shell (V R o)) :
    ∃ p, ∀ᶠ z in 𝓝 x, p ∈ demands ε z := by
  obtain ⟨p,hp,hd⟩ := obtain_law hε h x
  refine ⟨p,Eventually.and (Eventually.of_forall (fun _ => hp)) (eventually_all.mpr fun b =>
    eventually_all.mpr fun a => ?_)⟩
  by_cases he : ε < R b p - R a p
  · exact Eventually.of_forall fun _ _ => he
  have hn := mt (hd b a) he
  push Not at hn
  obtain ⟨i,j,hs⟩ := hn
  have hc (k : A) : Continuous (fun z : Shell (V R o) => z.val.val k) :=
    (continuous_apply k).comp continuous_subtype_val.subtype_val
  have hg := (continuous_const.mul ((hc b).sub (hc a))).continuousAt.eventually_lt
    ((hc i).sub (hc j)).continuousAt hs
  exact hg.mono fun _ hlt hh => (hlt.not_ge (hh i j)).elim

theorem conflict (x : Shell (V R o)) {p q : Vector Y} (hp : p ∈ demands ε x)
    (hq : q ∈ demands ε (-x)) : Disjoint (near R ε p) (near R ε q) := by
  refine Set.disjoint_left.mpr fun a ha hb => ?_
  obtain ⟨i,j,_,hmax⟩ := extremes x
  by_cases h : x.val.val a - x.val.val j ≤ x.val.val i - x.val.val a
  · exact (hp.2 i a (fun b c => by linarith [hmax b c])).not_ge (ha i)
  refine (hq.2 j a (fun b c => ?_)).not_ge (hb j)
  change -x.val.val b - -x.val.val c ≤ 2*(-x.val.val j - -x.val.val a)
  linarith [hmax c b]

/-- The factor two applies to the full spread, not the largest coordinate. -/
theorem full [Nonempty A] (hε : 0 ≤ ε) (h : inside R o (2*ε)) : dim R hε = rank R o := by
  obtain ⟨f,hf⟩ := exists_continuous_forall_mem_convex_of_local_const (convex ε) (local_law hε h)
  let g (x : Shell (V R o)) : Law Y := ⟨f x,(hf x).1⟩
  refine le_antisymm (minimal hε (upper _ hε)) ?_
  simpa only [dim_coord,rank,V] using simplex g f.continuous
    (fun x => conflict x (hf x) (hf (-x))) (via (spec R hε))

end ConvexReports.Approx.Inball
