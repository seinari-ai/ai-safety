import SmoothRates.Quadratic

/-!
# The least smooth majorant with a given curvature budget

For any family of convex obstacles, take every translated square of a fixed
curvature above all obstacles. Given even one admissible square, their infimum
is finite everywhere, convex and smooth. It meets every upper constraint that
can be met individually.
-/
noncomputable section
open Set Module
namespace SmoothRates.Caps

variable {J E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {D : J → E → ℝ} {M : ℝ}

structure Cap (D : J → E → ℝ) (M : ℝ) where
  center : E
  height : ℝ
  above : ∀ j u, D j u ≤ height + M * ‖u-center‖^2

def value (q : Cap D M) (x : E) := q.height + M * ‖x-q.center‖^2

def roof (D : J → E → ℝ) (M : ℝ) (x : E) := sInf (range (fun q : Cap D M => value q x))

omit [InnerProductSpace ℝ E] in
theorem lower [Nonempty (Cap D M)] (j : J) (x : E) : D j x ≤ roof D M x := by
  refine le_csInf (range_nonempty _) ?_
  rintro _ ⟨q,rfl⟩
  exact q.above j x

omit [InnerProductSpace ℝ E] in
theorem upper [Nonempty J] (q : Cap D M) (x : E) : roof D M x ≤ value q x := by
  refine csInf_le ⟨D (Classical.arbitrary J) x,?_⟩ (mem_range_self q)
  rintro _ ⟨p,rfl⟩
  exact p.above _ _

/-- Mixing centers and heights preserves admissibility: evaluate both original
caps at the same displacement from their own centers. -/
def mix (hc : ∀ j, ConvexOn ℝ univ (D j)) (p q : Cap D M)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) : Cap D M where
  center := a • p.center + b • q.center
  height := a * p.height + b * q.height
  above j u := by
    let h := u - (a • p.center + b • q.center)
    have he : a • (h+p.center) + b • (h+q.center) = u := by
      rw [smul_add,smul_add,add_add_add_comm,← add_smul,hab,one_smul,sub_add_cancel]
    have h₁ := p.above j (h+p.center)
    have h₂ := q.above j (h+q.center)
    rw [add_sub_cancel_right] at h₁ h₂
    have hj := (hc j).2 (mem_univ (h+p.center)) (mem_univ (h+q.center)) ha hb hab
    rw [he,smul_eq_mul,smul_eq_mul] at hj
    change D j u ≤ _ + M * ‖h‖^2
    linarith [mul_le_mul_of_nonneg_left h₁ ha,mul_le_mul_of_nonneg_left h₂ hb,
      congrArg (· * (M*‖h‖^2)) hab]

omit [InnerProductSpace ℝ E] in
theorem approx [Nonempty (Cap D M)] (x : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : Cap D M, value q x < roof D M x + ε := by
  obtain ⟨_,⟨q,rfl⟩,hq⟩ := exists_lt_of_csInf_lt
    (range_nonempty (fun q : Cap D M => value q x))
    (show roof D M x < roof D M x + ε by linarith)
  exact ⟨q,hq⟩

variable [Nonempty J] [Nonempty (Cap D M)]

theorem convex (hc : ∀ j, ConvexOn ℝ univ (D j)) (hM : 0 ≤ M) :
    ConvexOn ℝ univ (roof D M) := by
  refine ⟨convex_univ,fun x _ z _ a b ha hb hab => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨p,hp⟩ := approx (D := D) (M := M) x hε
  obtain ⟨q,hq⟩ := approx (D := D) (M := M) z hε
  apply (upper (mix hc p q ha hb hab) _).trans
  change a*p.height + b*q.height + M * ‖a • x + b • z - (a • p.center + b • q.center)‖^2 ≤ _
  rw [add_sub_add_comm,← smul_sub,← smul_sub,smul_eq_mul,smul_eq_mul]
  have hsq := (square_convex hM).2 (mem_univ (x-p.center)) (mem_univ (z-q.center)) ha hb hab
  rw [smul_eq_mul,smul_eq_mul] at hsq
  unfold value at hp hq
  linarith [mul_le_mul_of_nonneg_left hp.le ha,mul_le_mul_of_nonneg_left hq.le hb,
    congrArg (· * ε) hab]

theorem complement : ConvexOn ℝ univ (fun u => M*‖u‖^2 - roof D M u) := by
  refine ⟨convex_univ,fun x _ z _ a b ha hb hab => le_of_forall_pos_le_add fun ε hε => ?_⟩
  obtain ⟨p,hp⟩ := approx (D := D) (M := M) (a • x + b • z) hε
  have he (u : E) : M*‖u‖^2 - value p u =
      2*M*inner ℝ u p.center - (p.height + M*‖p.center‖^2) := by
    rw [value,norm_sub_sq_real]; ring
  have hv : M*‖a • x+b • z‖^2 - value p (a • x+b • z) =
      a*(M*‖x‖^2 - value p x) + b*(M*‖z‖^2 - value p z) := by
    rw [he,he,he,inner_add_left,real_inner_smul_left,real_inner_smul_left]
    linarith [congrArg (· * (p.height + M*‖p.center‖^2)) hab]
  rw [smul_eq_mul,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (upper p x) ha,mul_le_mul_of_nonneg_left (upper p z) hb]

variable [FiniteDimensional ℝ E]

theorem window (hc : ∀ j, ConvexOn ℝ univ (D j)) (hM : 0 ≤ M) : Window 0 M (roof D M) :=
  sandwich hM (convex hc hM) complement

omit [Nonempty (Cap D M)] in
/-- Testing upper marks independently is exact, including for infinite families. -/
theorem interpolate {I : Type*} [Nonempty I] {site : I → E} {height : I → ℝ}
    (hc : ∀ j, ConvexOn ℝ univ (D j)) (hM : 0 < M) :
    (∃ f : E → ℝ, Window 0 M f ∧ (∀ j u, D j u ≤ f u) ∧ ∀ i, f (site i) ≤ height i) ↔
    ∀ i, ∃ q : Cap D M, value q (site i) ≤ height i := by
  constructor
  · rintro ⟨f,hf,hl,hh⟩ i
    obtain ⟨g,hg⟩ := hf (site i)
    obtain ⟨c,b,he⟩ := complete_square hM (site i) g (f (site i))
    have hu (u : E) : f u ≤ b + M * ‖u-c‖^2 := by rw [← he]; linarith [(hg u).2]
    refine ⟨⟨c,b,fun j u => (hl j u).trans (hu u)⟩,?_⟩
    change b + M*‖site i-c‖^2 ≤ _
    rw [← he]; simpa using hh i
  · intro h
    have : Nonempty (Cap D M) := ⟨(h (Classical.arbitrary I)).choose⟩
    refine ⟨roof D M,window hc hM.le,lower,fun i => ?_⟩
    obtain ⟨q,hq⟩ := h i
    exact (upper q _).trans hq

end SmoothRates.Caps
