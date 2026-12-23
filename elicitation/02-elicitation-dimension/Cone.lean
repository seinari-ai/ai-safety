import Rewards

/-! # A nonlinear report that recovers its own Bayes risk

On every open positive-mass patch, the report `(y/x, z+y²/x)` is directly
identifiable and elicitable by a smooth loss on all of ℝ². Its optimal loss
is a function of its second coordinate. Its fibers change direction on
every open set, excluding invertible reparameterizations of expectations.
-/
noncomputable section
open Set Module Filter
open scoped Topology Classical
namespace EDim.Cone

abbrev Chart := ℝ × ℝ × ℝ

def X : Chart →ₗ[ℝ] ℝ := LinearMap.fst ℝ _ _
def Y : Chart →ₗ[ℝ] ℝ := (LinearMap.fst ℝ _ _).comp (LinearMap.snd ℝ _ _)
def Z : Chart →ₗ[ℝ] ℝ := (LinearMap.snd ℝ _ _).comp (LinearMap.snd ℝ _ _)

def u (p : Chart) := Y p / X p
def t (p : Chart) := Z p + u p * Y p
def report (p : Chart) : Vec 2 := ![u p,t p]

def raw (a : ℝ) : Chart →ₗ[ℝ] ℝ := Z + (2*a) • Y - (a^2) • X
def slope (r : Vec 2) : Chart →ₗ[ℝ] ℝ := Real.exp (r 1) • raw (r 0)
def intercept (r : Vec 2) := Real.exp (r 1) * (1-r 1)
def score (r : Vec 2) (p : Chart) := slope r p + intercept r

def tests (r : Vec 2) : Chart →ₗ[ℝ] Vec 2 := LinearMap.pi ![Y - (r 0) • X,Z + (r 0) • Y]
def bias (r : Vec 2) : Vec 2 := ![0,-r 1]

lemma eqs {p : Chart} (hp : 0 < X p) (r : Vec 2) :
    tests r p + bias r = 0 ↔ r = report p := by
  rw [funext_iff,Fin.forall_fin_two,funext_iff (f := r),Fin.forall_fin_two]
  change Y p - r 0 * X p + 0 = 0 ∧ Z p + r 0 * Y p + -r 1 = 0 ↔ r 0 = u p ∧ r 1 = t p
  rw [add_zero,sub_eq_zero,← sub_eq_add_neg,sub_eq_zero]
  constructor
  · rintro ⟨h,e⟩
    have hu : u p = r 0 := (div_eq_iff hp.ne').mpr h
    exact ⟨hu.symm,by rw [t,hu,e]⟩
  · rintro ⟨h,e⟩
    exact ⟨(div_eq_iff hp.ne').mp h.symm,by rw [h,e,t]⟩

lemma raw_gap {p : Chart} (hp : 0 < X p) (a : ℝ) : t p - raw a p = X p * (u p-a)^2 := by
  have e : Y p = u p * X p := (div_mul_cancel₀ _ hp.ne').symm
  change Z p + u p * Y p - (Z p + 2*a * Y p - a^2 * X p) = _
  rw [e]; ring

lemma score_eq (r : Vec 2) (p : Chart) :
    score r p = (raw (r 0) p-r 1+1) * Real.exp (r 1) := by
  rw [score,slope,intercept,LinearMap.smul_apply,smul_eq_mul]; ring

lemma optimal {p : Chart} (hp : 0 < X p) : score (report p) p = Real.exp (t p) := by
  have e := raw_gap hp (u p)
  rw [sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,sub_eq_zero] at e
  rw [score_eq]
  change (raw (u p) p - t p + 1) * Real.exp (t p) = _
  rw [← e,sub_self,zero_add,one_mul]

/-- Strictness against every report in ℝ², including unattained reports. -/
theorem truth {p : Chart} (hp : 0 < X p) (r : Vec 2) (h : report p ≠ r) :
    score r p < score (report p) p := by
  rw [optimal hp,score_eq,← lt_div_iff₀ (Real.exp_pos _),← Real.exp_sub]
  have gap := raw_gap hp (r 0)
  by_cases ht : t p = r 1
  · have ne : u p ≠ r 0 := fun hu => h (funext_iff.mpr (Fin.forall_fin_two.mpr ⟨hu,ht⟩))
    have pos := mul_pos hp (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
    linarith [Real.add_one_le_exp (t p-r 1)]
  · have nn := mul_nonneg hp.le (sq_nonneg (u p-r 0))
    linarith [Real.add_one_lt_exp (sub_ne_zero.mpr ht)]

variable {U : Set Chart} (pos : ∀ p ∈ U, 0 < X p)

def mechanism : Scheme U report 2 where
  report := report
  a := slope
  b := intercept
  V := tests
  c := bias
  truth p hp q _ := truth (pos p hp) (report q)
  identify _ _ q hq := eqs (pos q hq) _
  link _ _ _ _ h := h

/-- Negating our reward gives a loss whose Bayes risk factors through the
second report coordinate. -/
theorem link {p : Chart} (hp : p ∈ U) :
    -(mechanism pos).value p = -Real.exp (report p 1) := congrArg Neg.neg (optimal (pos p hp))

def ray (a : ℝ) : Chart := (1,a,-a^2)

lemma same_ray {p : Chart} (hp : 0 < X p) (r : ℝ) (hq : 0 < X (p+r • ray (u p))) :
    report p = report (p+r • ray (u p)) := by
  have h : u (p+r • ray (u p)) = u p := by
    apply (div_eq_iff hq.ne').mpr
    rw [map_add,map_smul,map_add,map_smul]
    change Y p + r*u p = u p * (X p+r*1)
    linarith [show u p * X p = Y p from div_mul_cancel₀ _ hp.ne']
  apply funext_iff.mpr
  rw [Fin.forall_fin_two]
  refine ⟨h.symm,?_⟩
  change t p = t (p+r • ray (u p))
  rw [t,t,h,map_add,map_smul,map_add,map_smul]
  change Z p + u p * Y p = Z p + r*(-u p^2) + u p*(Y p+r*u p)
  ring

include pos in
/-- No linear observation of any dimension has these same fibers, even locally. -/
theorem turns (ho : IsOpen U) (hn : U.Nonempty) {F : Type*} [AddCommGroup F] [Module ℝ F]
    (M : Chart →ₗ[ℝ] F) (equiv : ∀ p ∈ U, ∀ q ∈ U, report p = report q ↔ M p = M q) : False := by
  obtain ⟨p,hp⟩ := hn
  have xp := pos p hp
  let d := ray (u p)
  obtain ⟨r,hr,hq⟩ := (along ho hp d).exists_gt
  have h := (equiv _ hp _ hq).mp (same_ray xp r (pos _ hq))
  rw [map_add,map_smul] at h
  have hd : M d = 0 := (smul_eq_zero_iff_right hr.ne').mp (add_left_cancel (h.symm.trans (add_zero _).symm))
  have all (q : Chart) (hq : q ∈ U) : u q = u p := by
    obtain ⟨s,hs,hsq⟩ := (along ho hq d).exists_gt
    have he := (equiv _ hq _ hsq).mpr (by rw [map_add,map_smul,hd,smul_zero,add_zero])
    have ht : u (q+s • d) = u q := (congrFun he 0).symm
    have he' := (div_eq_iff (pos _ hsq).ne').mp ht
    rw [map_add,map_smul,map_add,map_smul] at he'
    change Y q + s*u p = u q * (X q+s*1) at he'
    apply mul_left_cancel₀ hs.ne'
    linarith [show u q * X q = Y q from div_mul_cancel₀ _ (pos q hq).ne']
  obtain ⟨s,hs,hsq⟩ := (along ho hp (0,1,0)).exists_gt
  have he := (div_eq_iff (pos _ hsq).ne').mp (all _ hsq)
  rw [map_add,map_smul,map_add,map_smul] at he
  change Y p + s*1 = u p * (X p+s*0) at he
  linarith [show u p * X p = Y p from div_mul_cancel₀ _ xp.ne']

include pos in
/-- Both report coordinates are essential. -/
theorem cost_eq (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty) : cost U report = 2 := by
  have h : Feasible U report 2 := ⟨mechanism pos⟩
  obtain ⟨p,hp⟩ := hn
  obtain ⟨s⟩ := (feasible_iff ho hc).mp (cost_works U report)
  let l := X.comp (s.K p).subtype
  have inj : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨v,hv⟩ e
    change X v = 0 at e
    obtain ⟨r,hr,hq⟩ := (along ho hp v).exists_gt
    have he := s.refines _ hp _ hq ((s.cell _ hp _ hq).mpr
      (by rw [add_sub_cancel_left]; exact (s.K _).smul_mem _ hv))
    have hh := (eqs (pos _ hq) _).mpr he
    have hy := congrFun hh 0
    have hz := congrFun hh 1
    change Y (p+r • v) - u p * X (p+r • v) + 0 = 0 at hy
    change Z (p+r • v) + u p * Y (p+r • v) + -t p = 0 at hz
    simp only [map_add,map_smul,smul_eq_mul,e,t] at hy hz
    have vy : Y v = 0 := by
      apply mul_left_cancel₀ hr.ne'
      linarith [show u p * X p = Y p from div_mul_cancel₀ _ (pos p hp).ne']
    rw [vy] at hz
    have vz : Z v = 0 := by apply mul_left_cancel₀ hr.ne'; linarith
    exact Subtype.ext (Prod.ext e (Prod.ext vy vz))
  have h₁ := LinearMap.finrank_le_finrank_of_injective inj
  have h₂ := s.size _ hp
  simp only [Chart,finrank_prod,finrank_self] at h₁ h₂
  exact le_antisymm h.bound (by omega)

include pos in
/-- The Bayes risk of the eliciting loss also has exact cost two. -/
theorem risk_cost_eq (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty) :
    cost U (fun p => -(mechanism pos).value p) = 2 := by
  set f : Chart → ℝ := fun p => -(mechanism pos).value p
  have h : Feasible U f 2 :=
    ⟨{ mechanism pos with
        link := fun x hx y hy e => by
          change report x = report y at e
          dsimp only [f]
          rw [link pos hx, link pos hy, e] }⟩
  obtain ⟨p,hp⟩ := hn
  obtain ⟨q⟩ := cost_works U f
  have hv : Feasible U (mechanism pos).value (cost U f) :=
    ⟨{ q with link := fun x hx y hy e => neg_inj.mp (q.link x hx y hy e) }⟩
  have h₂ := ((mechanism pos).reward_iff ho hc).mp hv p hp
  let l := X.comp ((mechanism pos).cash p).subtype
  have inj : Function.Injective l := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    rintro ⟨v,hv'⟩ e
    change X v = 0 at e
    have ht : tests (report p) v = 0 := hv'.1
    have hy := congrFun ht 0
    have hz := congrFun ht 1
    change Y v - u p * X v = 0 at hy
    change Z v + u p * Y v = 0 at hz
    have vy : Y v = 0 := by rw [e, mul_zero, sub_zero] at hy; exact hy
    have vz : Z v = 0 := by rw [vy, mul_zero, add_zero] at hz; exact hz
    exact Subtype.ext (Prod.ext e (Prod.ext vy vz))
  have h₁ := LinearMap.finrank_le_finrank_of_injective inj
  simp only [Chart,finrank_prod,finrank_self] at h₁ h₂
  exact le_antisymm h.bound (by omega)

end EDim.Cone
