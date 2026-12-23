import ConvexReports.Rewards

/-!
# Finite decisions from binary feedback under a fixed query design

A law assigns mass m(y) ± x(y) to the two verdicts on query y. Comparing
linear rewards on x costs the rank of their differences. The lower bound
survives arbitrary strictly positive, query-dependent restrictions on the
magnitude of x, even with the full tie set excluded.
-/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Feedback

variable {Y I A : Type*} [Fintype A]

def tilt (Y : Type*) : Vector Y →ₗ[ℝ] Vector (Y × Bool) :=
  LinearMap.pi fun y => if y.2 then LinearMap.proj y.1 else -LinearMap.proj y.1

def signal (Y : Type*) : Vector (Y × Bool) →ₗ[ℝ] Vector Y :=
  LinearMap.pi fun y => (2 : ℝ)⁻¹ • ((LinearMap.proj (y,true) : Vector (Y × Bool) →ₗ[ℝ] ℝ) - LinearMap.proj (y,false))

def fair (m : Vector Y) (y : Y × Bool) := m y.1

def law (m x : Vector Y) := fair m + tilt Y x

theorem left_inv (x : Vector Y) : signal Y (tilt Y x) = x := by
  ext y
  simp [signal,tilt]; ring

theorem zero (m : Vector Y) : signal Y (fair m) = 0 := by ext; simp [signal,fair]

theorem read (m x : Vector Y) : signal Y (law m x) = x := by
  rw [law,map_add,zero,left_inv,zero_add]

variable [Fintype Y]

theorem mass (m x : Vector Y) : ∑ y, law m x y = 2 * ∑ y, m y := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,law,Pi.add_apply,fair,tilt,
    LinearMap.pi_apply,LinearMap.proj_apply,LinearMap.neg_apply,Bool.false_eq_true,if_false,
    if_true,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [Fintype Y] in
theorem positive {m ρ x : Vector Y} (hm : ∀ y, ρ y ≤ m y) (hx : ∀ y, |x y| < ρ y) :
    ∀ y, 0 < law m x y := by
  rintro ⟨y,b⟩
  obtain ⟨hl,hr⟩ := abs_lt.mp ((hx y).trans_le (hm y))
  cases b <;> simp [law,tilt,fair] <;> linarith

def criteria (W : A → Vector Y →ₗ[ℝ] ℝ) (a : A) := (W a).comp (signal Y)

variable {W : A → Vector Y →ₗ[ℝ] ℝ} {m ρ : Vector Y} {P : I → Vector (Y × Bool)}

omit [Fintype A] in
theorem rank (W : A → Vector Y →ₗ[ℝ] ℝ) (a : A) :
    Rewards.rank (criteria W) a = Rewards.rank W a := by
  have e : Rewards.diff (criteria W) a = (Rewards.diff W a).comp (signal Y) := by
    ext; rfl
  have hs : Function.Surjective (signal Y) := fun x => ⟨tilt Y x,left_inv x⟩
  unfold Rewards.rank
  rw [e,LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hs)]

/-- The allowed laws include all sufficiently small informative perturbations.
They may also include any of the remaining laws of the same total mass. -/
structure Rich (P : I → Vector (Y × Bool)) (W : A → Vector Y →ₗ[ℝ] ℝ) (m ρ : Vector Y) : Prop where
  radius : ∀ y, 0 < ρ y
  cap : ∀ y, ρ y ≤ m y
  total : ∀ i, ∑ y, P i y = 2 * ∑ y, m y
  contains : ∀ x : Vector Y, (∀ y, |x y| < ρ y) → ¬Rewards.tied W x → ∃ i, P i = law m x

omit [Fintype A] in
theorem small (hr : Rich P W m ρ) (x : Vector Y) (hx : ¬Rewards.tied W x) :
    ∃ (i : I) (t : ℝ), 0 < t ∧ (∀ y, 0 < P i y) ∧ P i = fair m + t • tilt Y x := by
  have hall : ∀ᶠ t : ℝ in 𝓝 0, ∀ y, |(t • x) y| < ρ y := by
    refine eventually_all.mpr fun y => ?_
    have hc : Continuous (fun t : ℝ => |t*x y|) := by fun_prop
    exact (isOpen_lt hc continuous_const).mem_nhds (by simpa using hr.radius y)
  obtain ⟨ε,hε,he⟩ := Metric.eventually_nhds_iff.mp hall
  let t := ε/2
  have ht : 0 < t := half_pos hε
  have hm := he (y := t) (by simp only [Real.dist_eq,sub_zero,abs_of_pos ht]; exact half_lt_self hε)
  have hn : ¬Rewards.tied W (t • x) := by
    refine fun h => hx (fun i j => ?_)
    have hh := h i j
    simp only [map_smul,smul_eq_mul] at hh
    exact mul_left_cancel₀ ht.ne' hh
  obtain ⟨i,hi⟩ := hr.contains _ hm hn
  exact ⟨i,t,ht,hi ▸ positive hr.cap hm,by rw [hi,law,map_smul]⟩

/-- The theorem counts real report coordinates, not queries or observations. -/
theorem exact [Nonempty Y] (a : A) (hr : Rich P W m ρ) :
    Exact P (fun i => Rewards.optimal (criteria W) (P i)) (Rewards.rank W a) := by
  let p := fair m
  let R := criteria W
  have hp (y : Y × Bool) : 0 < p y := (hr.radius y.1).trans_le (hr.cap _)
  have ht : Rewards.tied R p := fun i j => by simp [R,criteria,p,zero]
  have hm : 0 < 2 * ∑ y, m y := mul_pos two_pos <| Finset.sum_pos
    (fun y _ => (hr.radius y).trans_le (hr.cap y)) Finset.univ_nonempty
  refine ⟨?_,fun k h => ?_⟩
  · rw [← rank W a]
    exact Rewards.upper hm hr.total a (fun _ => Set.Subset.rfl)
  let D := Rewards.diff W a
  have hs : D.rangeRestrict.range = ⊤ := by
    rw [LinearMap.range_eq_top]; rintro ⟨_,x,rfl⟩; exact ⟨x,rfl⟩
  obtain ⟨U,hU⟩ := LinearMap.exists_rightInverse_of_surjective _ hs
  have hn (x : D.range) (hx : x ≠ 0) : ¬Rewards.tied W (U x) := by
    have hu : D (U x) = x.val := congrArg Subtype.val (LinearMap.congr_fun hU x)
    exact fun he => hx (Subtype.ext (hu.symm.trans ((Rewards.zero_iff a _).mpr he)))
  let J := {i : I // ∀ y, 0 < P i y}
  let f : J → I := Subtype.val
  have H : Radial (fun j => P (f j)) (fun j => Rewards.optimal R (P (f j))) p
      ((tilt Y).comp U) := by
    refine ⟨hp,fun j => j.property,fun x hx => ?_⟩
    obtain ⟨i,t,ht',hi,h₁⟩ := small hr _ (hn x hx)
    obtain ⟨j,s,hs',hj,h₂⟩ := small hr _ (hn (-x) (neg_ne_zero.mpr hx))
    rw [map_neg,map_neg,smul_neg,← sub_eq_add_neg] at h₂
    refine ⟨⟨i,hi⟩,⟨j,hj⟩,t,s,ht',hs',h₁,h₂,?_⟩
    change Disjoint (Rewards.optimal R (P i)) (Rewards.optimal R (P j))
    rw [h₁,h₂]
    apply Rewards.opposite ht _ ht' hs'
    simpa only [R,criteria,Rewards.tied,LinearMap.comp_apply,left_inv] using hn x hx
  simpa only [dim_coord,Rewards.rank,D] using H.rank (h.restrict f)

/-- A box of strictly positive preferences at the given design masses. -/
abbrev Box (ρ : Vector Y) := {x : Vector Y // ∀ y, |x y| < ρ y}

theorem fixed [Nonempty Y] (a : A) (W : A → Vector Y →ₗ[ℝ] ℝ)
    (hp : ∀ y, 0 < ρ y) (hm : ∀ y, ρ y ≤ m y) :
    Exact (fun x : Box ρ => law m x.val) (fun x => Rewards.optimal W x.val)
      (Rewards.rank W a) := by
  have hr : Rich (fun x : Box ρ => law m x.val) W m ρ :=
    ⟨hp,hm,fun _ => mass _ _,fun x hx _ => ⟨⟨x,hx⟩,rfl⟩⟩
  simpa only [criteria,Rewards.optimal,LinearMap.comp_apply,read] using exact a hr

end ConvexReports.Feedback
