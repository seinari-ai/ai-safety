import Family

/-! # Line coefficients of arbitrary polynomial statistics

The inductive presentation by constants, addition and multiplication by an
arbitrary affine coordinate has the same induction principle as `MvPolynomial`.
The consecutive coefficients are coupled by a gradient identity: differentiation
in the velocity takes out one extra power of the line parameter.
-/
noncomputable section
open Set Module Filter Metric Polynomial
open scoped Topology Classical RealInnerProductSpace
namespace EDim

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

inductive Algebraic (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] : (F → ℝ) → Prop
  | const (c : ℝ) : Algebraic F (fun _ => c)
  | add {f g} : Algebraic F f → Algebraic F g → Algebraic F (fun x => f x + g x)
  | times {f} : Algebraic F f → (l : F →ₗ[ℝ] ℝ) → (c : ℝ) →
      Algebraic F (fun x => f x * (l x + c))

/-- In particular the theorem applies directly to mathlib multivariate polynomials. -/
theorem eval_algebraic {ι : Type} (L : ι → F →ₗ[ℝ] ℝ) (p : MvPolynomial ι ℝ) :
    Algebraic F (fun x => MvPolynomial.eval (fun i => L i x) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simpa only [MvPolynomial.eval_C] using Algebraic.const (F := F) c
  | add p q hp hq => simpa only [MvPolynomial.eval_add] using hp.add hq
  | mul_X p i hp => simpa only [MvPolynomial.eval_mul,MvPolynomial.eval_X,add_zero] using hp.times (L i) 0

lemma grad_mul {x : E} {f g : E → ℝ} {u v : E} (hf : HasGradientAt f u x) (hg : HasGradientAt g v x) :
    HasGradientAt (fun y => f y * g y) (f x • v + g x • u) x := by
  rw [hasGradientAt_iff_hasFDerivAt,map_add,map_smulₛₗ,map_smulₛₗ]
  simpa only [starRingEnd_apply,star_trivial] using hf.hasFDerivAt.fun_mul hg.hasFDerivAt

/-- Base derivative of the first row = velocity derivative of the next. -/
structure Edge (p q : E → E → ℝ) : Prop where
  analytic : ∀ u, AnalyticOnNhd ℝ (fun x => p x u) univ
  cont : ∀ x, Continuous (p x)
  pair : ∃ d : E → E → E, (∀ x, Continuous (d x)) ∧
    (∀ x u, HasGradientAt (fun y => p y u) (d x u) x) ∧
    (∀ x u, HasGradientAt (q x) (d x u) u)

namespace Edge
variable {p q s t : E → E → ℝ}

lemma const (a b : ℝ) : Edge (E := E) (fun _ _ => a) (fun _ _ => b) := by
  exact ⟨fun _ => analyticOnNhd_const,fun _ => continuous_const,fun _ _ => 0,
    fun _ => continuous_const,fun x _ => hasGradientAt_const x a,fun _ u => hasGradientAt_const u b⟩

lemma add (e : Edge p q) (h : Edge s t) :
    Edge (fun x u => p x u + s x u) (fun x u => q x u + t x u) := by
  obtain ⟨d,cd,dp,dq⟩ := e.pair
  obtain ⟨b,cb,bs,bt⟩ := h.pair
  exact ⟨fun u => (e.analytic u).add (h.analytic u),fun x => (e.cont x).add (h.cont x),
    fun x u => d x u + b x u,fun x => (cd x).add (cb x),
    fun x u => grad_add (dp x u) (bs x u),fun x u => grad_add (dq x u) (bt x u)⟩

/-- Product with the affine line `λ(x) + t μ(u)` with a common linear part. -/
lemma times (e : Edge p q) (h : Edge s p) (l : E →L[ℝ] ℝ) (a b : ℝ) :
    Edge (fun x u => (l x+a)*p x u + (l u+b)*s x u)
      (fun x u => (l x+a)*q x u + (l u+b)*p x u) := by
  obtain ⟨d,cd,dp,dq⟩ := e.pair
  obtain ⟨w,cw,ws,wp⟩ := h.pair
  let v := (InnerProductSpace.toDual ℝ E).symm l
  have gr (c : ℝ) (x : E) : HasGradientAt (fun y => l y+c) v x :=
    (l.hasFDerivAt.add_const c).hasGradientAt
  refine ⟨fun u => ?_,fun x => ?_,
    fun x u => ((l x+a) • d x u + p x u • v) + (l u+b) • w x u,
    fun x => ?_,fun x u => ?_,fun x u => ?_⟩
  · exact (((l.analyticOnNhd _).add analyticOnNhd_const).mul (e.analytic u)).add
      (analyticOnNhd_const.mul (h.analytic u))
  · exact (continuous_const.mul (e.cont x)).add ((l.continuous.add continuous_const).mul (h.cont x))
  · exact ((continuous_const.smul (cd x)).add ((e.cont x).smul continuous_const)).add
      ((l.continuous.add continuous_const).smul (cw x))
  · exact grad_add (grad_mul (gr a x) (dp x u)) (grad_scale _ (ws x u))
  · have hu := grad_add (grad_scale (l x+a) (dq x u)) (grad_mul (gr b u) (wp x u))
    rwa [add_comm ((l u+b) • w x u),← add_assoc] at hu

end Edge

/-- `prev p n` is the coefficient just below `n`, padded by zero at `n=0`. -/
def prev (p : E → E → ℝ[X]) : ℕ → E → E → ℝ
  | 0 => fun _ _ => 0
  | n+1 => fun x u => (p x u).coeff n

def Coupled (p : E → E → ℝ[X]) := ∀ n, Edge (prev p n) (fun x u => (p x u).coeff n)

lemma coupled_const (a : ℝ) : Coupled (E := E) (fun _ _ => C a) := by
  intro n
  cases n with
  | zero => exact Edge.const 0 ((C a).coeff 0)
  | succ n => exact Edge.const ((C a).coeff n) ((C a).coeff (n+1))

lemma coupled_add {p q : E → E → ℝ[X]} (hp : Coupled p) (hq : Coupled q) :
    Coupled (fun x u => p x u + q x u) := by
  intro n
  cases n with
  | zero => simpa only [prev,coeff_add,zero_add] using (hp 0).add (hq 0)
  | succ n => simpa only [prev,coeff_add] using (hp (n+1)).add (hq (n+1))

def extendLine (p : E → E → ℝ[X]) (l : E →L[ℝ] ℝ) (a b : ℝ) (x u : E) :=
  C (l x+a) * p x u + X * (C (l u+b) * p x u)

lemma coupled_times {p : E → E → ℝ[X]} (hp : Coupled p) (l : E →L[ℝ] ℝ) (a b : ℝ) :
    Coupled (extendLine p l a b) := by
  intro n
  cases n with
  | zero =>
    have h := (hp 0).times (Edge.const 0 0) l a b
    simpa only [prev,extendLine,coeff_add,coeff_C_mul,coeff_X_mul_zero,mul_zero,add_zero] using h
  | succ n =>
    have h := (hp (n+1)).times (hp n) l a b
    cases n <;> simpa only [prev,extendLine,coeff_add,coeff_C_mul,coeff_X_mul,coeff_X_mul_zero,
      mul_zero,add_zero] using h

/-- Uniformly bounded degree and coupled coefficients on every affine family of lines. -/
theorem Algebraic.lines [FiniteDimensional ℝ E] {f : F → ℝ} (hf : Algebraic F f)
    (c b : F) (j : E →ₗ[ℝ] F) :
    ∃ p : E → E → ℝ[X], Coupled p ∧ (∃ N, ∀ x u, (p x u).natDegree ≤ N) ∧
      ∀ x u r, (p x u).eval r = f (c+j x+r • (b+j u)) := by
  induction hf with
  | const a => exact ⟨fun _ _ => C a,coupled_const a,⟨0,fun _ _ => (natDegree_C _).le⟩,
      fun _ _ _ => eval_C⟩
  | add hf hg ih ig =>
    obtain ⟨p,hp,⟨n,hn⟩,ep⟩ := ih
    obtain ⟨q,hq,⟨m,hm⟩,eq⟩ := ig
    exact ⟨fun x u => p x u + q x u,coupled_add hp hq,
      ⟨max n m,fun x u => (natDegree_add_le _ _).trans (max_le_max (hn x u) (hm x u))⟩,
      fun x u r => by rw [eval_add,ep,eq]⟩
  | times hf l a ih =>
    obtain ⟨p,hp,⟨n,hn⟩,ep⟩ := ih
    let L := (l.comp j).toContinuousLinearMap
    refine ⟨extendLine p L (l c+a) (l b),coupled_times hp _ _ _,⟨n+1,fun x u => ?_⟩,fun x u r => ?_⟩
    · refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (natDegree_C_mul_le _ _).trans ((hn x u).trans (Nat.le_succ _))
      · refine natDegree_mul_le.trans ?_
        rw [natDegree_X,add_comm 1]
        exact Nat.succ_le_succ ((natDegree_C_mul_le _ _).trans (hn x u))
    · simp only [extendLine,eval_add,eval_mul,eval_C,eval_X,ep,map_add,map_smul,smul_eq_mul]
      rw [show L x = l (j x) from rfl,show L u = l (j u) from rfl]
      ring

end EDim
