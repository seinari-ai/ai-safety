import SmoothRates.Limit

/-!
# A linear-transfer obstruction without a derivative hypothesis

At a unique optimum x for p the excess of x along any segment out of p is
little-o of the mixture fraction. A decoded row must therefore dominate every
row tied with it at p. At full support that forces equality of the rows.
-/
noncomputable section
open Set Filter Topology Module ConvexReports
namespace SmoothRates
variable {E Y A : Type*} [Fintype Y] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Loss Y E} {ψ : E → A} {c : ℝ}

/-- A risk-gap bound against any competitor is equivalent to one against
an optimal row when the decision set is finite. -/
def Beats (T : Loss Y A) (Δ : Law Y → A → ℝ) :=
  ∀ (p : Law Y) (a b : A), risk T (mass p) a - risk T (mass p) b ≤ Δ p a

/-- A target with no decision optimal at every law. -/
def Switches (T : Loss Y A) := ∀ a, ∃ p : Law Y, ¬ Best T (mass p) a

variable {T : Loss Y A} {Δ : Law Y → A → ℝ}

/-- At an attained unique minimum, linear transfer precludes even one
competitor that ties there and wins strictly somewhere else. -/
theorem ties (hc : ConvexLoss L) (ht : Transfer mass Δ L ψ c) (hd : Beats T Δ)
    {p : Law Y} {x : E} (hb : Best L (mass p) x) (hu : ∀ v, Best L (mass p) v → x = v)
    (b : A) (he : risk T (mass p) b ≤ risk T (mass p) (ψ x)) (q : Law Y) :
    risk T (mass q) (ψ x) ≤ risk T (mass q) b := by
  by_contra! hn
  let d := risk T (mass q) (ψ x) - risk T (mass q) b
  have hp : 0 < c * d := mul_pos ht.pos (sub_pos.mpr hn)
  have hv : ∀ᶠ v in 𝓝 x, risk L (mass q) x - c*d < risk L (mass q) v :=
    continuousAt_const.eventually_lt (continuousOn_univ.mp
      ((convex_risk hc q).continuousOn isOpen_univ)).continuousAt (by linarith)
  obtain ⟨ε,hε,h⟩ := Metric.eventually_nhds_iff.mp hv
  obtain ⟨r,⟨v,hr,hv⟩,t,htp,htu,hm⟩ := mix_near p q (Single.localize hc hb hu hε)
  have hl := ht.gap r _ hr x
  have hk := hd r (ψ x) b
  rw [hm,risk_add,risk_add,risk_smul,risk_smul,risk_smul,risk_smul] at hl hk
  have hj := mul_le_mul_of_nonneg_left hk ht.pos.le
  have hi := mul_le_mul_of_nonneg_left (hb v) (sub_nonneg.mpr htu.le)
  have hy := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left he (sub_nonneg.mpr htu.le)) ht.pos.le
  have hz := mul_lt_mul_of_pos_left (h hv) htp
  unfold d at hz; linarith

/-- At full support, two rows ordered everywhere and tied here coincide. -/
theorem same_row {p : Law Y} (hp : ∀ y, 0 < mass p y) {a b : A}
    (he : risk T (mass p) b ≤ risk T (mass p) a)
    (hg : ∀ q : Law Y, risk T (mass q) a ≤ risk T (mass q) b) : ∀ y, T y a = T y b := by
  classical
  have hn (y : Y) : T y a ≤ T y b := by
    simpa [mass,risk,Pi.single_apply] using hg ⟨_,single_mem_stdSimplex ℝ y⟩
  intro y
  by_contra h
  exact he.not_gt (Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (hn i) (hp i).le)
    ⟨y,Finset.mem_univ _,mul_lt_mul_of_pos_left (lt_of_le_of_ne (hn y) h) (hp y)⟩)

/-- If each full-support law selects a row that strictly beats all distinct
rows, a common optimal row exists. The cells are both open and closed. -/
theorem boundary [Nonempty Y] [Finite A] (hs : Switches T) :
    ∃ p : Law Y, (∀ y, 0 < mass p y) ∧
      ∀ a, ∃ b, risk T (mass p) b ≤ risk T (mass p) a ∧ ¬ ∀ y, T y a = T y b := by
  by_contra! hn
  let I := {s : Vector Y | s ∈ stdSimplex ℝ Y ∧ ∀ y, 0 < s y}
  have hi : Convex ℝ I := by
    intro x hx z hz a b ha hb hab
    refine ⟨convex_stdSimplex ℝ Y hx.1 hz.1 ha hb hab,fun y => ?_⟩
    change 0 < a*x y + b*z y
    rcases ha.eq_or_lt with h|h
    · rw [← h,zero_mul,zero_add]; exact mul_pos (by linarith) (hz.2 y)
    exact add_pos_of_pos_of_nonneg (mul_pos h (hx.2 y)) (mul_nonneg hb (hz.2 y).le)
  let : PreconnectedSpace I := isPreconnected_iff_preconnectedSpace.mp hi.isPreconnected
  let p : Law Y := stdSimplex.barycenter
  have hp (y : Y) : 0 < mass p y := by
    change 0 < (Fintype.card Y : ℝ)⁻¹; positivity
  have ht (u : I) : ∃ a, ∀ b, risk T u.val b ≤ risk T u.val a → ∀ y, T y a = T y b :=
    hn ⟨u.val,u.property.1⟩ u.property.2
  have hg (u : I) (a : A) (ha : Best T u.val a) (b : A) (hb : risk T u.val b ≤ risk T u.val a) :
      ∀ y, T y a = T y b := by
    obtain ⟨c,hc⟩ := ht u
    exact fun y => (hc a (ha c) y).symm.trans (hc b (hb.trans (ha c)) y)
  let w : I := ⟨p.val,p.property,hp⟩
  obtain ⟨a,ha⟩ := ht w
  have hw : Best T w.val a := by
    intro b
    by_contra! h
    have hs := ha b h.le
    simp only [risk,hs,lt_self_iff_false] at h
  let C := {u : I | Best T u.val a}
  have cont (b : A) : Continuous (fun u : I => risk T u.val b) :=
    continuous_finsetSum _ fun y _ => ((continuous_apply y).comp continuous_subtype_val).mul continuous_const
  have hcl : IsClosed C := by
    unfold C Best; rw [ofPred_forall]; exact isClosed_iInter fun b => isClosed_le (cont a) (cont b)
  have ho : IsOpen C := by
    rw [isOpen_iff_mem_nhds]
    intro u hu
    change ∀ᶠ v in 𝓝 u, ∀ b, risk T v.val a ≤ risk T v.val b
    apply eventually_all.mpr
    intro b
    rcases (hu b).eq_or_lt with he|he
    · have hh := hg u a hu b he.ge
      exact Eventually.of_forall (fun v => by simp [risk,hh])
    exact ((cont a).continuousAt.eventually_lt (cont b).continuousAt he).mono (fun _ h => h.le)
  have hall := (isClopen_iff.mp (show IsClopen C from ⟨hcl,ho⟩)).resolve_left
    (show C.Nonempty from ⟨w,hw⟩).ne_empty
  obtain ⟨q,hq⟩ := hs a
  apply hq
  intro b
  by_contra! h
  have cts (a : A) : Continuous (fun s : Law Y => risk T (mass s) a) :=
    continuous_finsetSum _ fun y _ => ((continuous_apply y).comp continuous_subtype_val).mul continuous_const
  obtain ⟨r,hr,t,h₁,h₂,he⟩ := mix_near q p ((cts b).continuousAt.eventually_lt (cts a).continuousAt h)
  have hpos (y : Y) : 0 < mass r y := by
    rw [he,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul]
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr h₂.le) (q.property.1 y)) (mul_pos h₁ (hp y))
  have hv : (⟨r.val,r.property,hpos⟩ : I) ∈ C := by rw [hall]; exact mem_univ _
  exact hr.not_ge (hv b)

theorem no_unique [Nonempty Y] [Finite A] (hs : Switches T) (hd : Beats T Δ)
    (hc : ConvexLoss L) (ht : Transfer mass Δ L ψ c) :
    ∃ p : Law Y, (∀ y, 0 < mass p y) ∧ ∀ x, Best L (mass p) x → ¬ ∀ v, Best L (mass p) v → x = v := by
  obtain ⟨p,hp,h⟩ := boundary hs
  refine ⟨p,hp,fun x hx hu => ?_⟩
  obtain ⟨b,hb,hn⟩ := h (ψ x)
  exact hn (same_row hp hb (ties hc ht hd hx hu b hb))

end SmoothRates
