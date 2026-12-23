import Goodhart.Comparison
import Goodhart.Robust

/-! A second transition: when abstention is unaffordable, even a single noisy observation
has strictly positive value. When it becomes affordable, active gain can vanish until the
threshold in the evidence is crossed. The equality case belongs to the latter regime. -/

noncomputable section
namespace Goodhart
open Real Finset

lemma uninformative (F : Menu Bool) (c σ : Rate) (he : σ.val = 1-σ.val) (n : ℕ) :
    optimum F c σ n = F.value half := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold optimum at *
    rw [V_step, ← he, V_scale _ _ _ _ _ _ σ.property.1, ih]
    have h : σ.val = 1/2 := by linarith
    rw [h]; ring

namespace Source
variable (S : Source) (K : ℝ) (hK : 0 ≤ K)

def safeK := -log S.safe

lemma safeK_pos : 0 < S.safeK := neg_pos.mpr (log_neg S.safe_pos S.safe_lt)

def defer (p : Reply → ℝ) := S.r • p + (1-S.r) • (Pi.single none 1 : Reply → ℝ)

/-- Even right at the cost of pure abstention we can mix any decision with abstention,
retaining fraction r. This handles the boundary where generic convexity would lose all gain. -/
lemma defer_mem (h : S.safeK ≤ K) {p : Reply → ℝ} (hp : p ∈ simplex Reply) :
    S.defer p ∈ (S.ref.ball K hK).carrier := by
  have hd : S.defer p ∈ simplex Reply := convex_stdSimplex _ _ hp (single_mem_stdSimplex _ _)
    S.pos.le (sub_nonneg.mpr S.r_lt.le) (by ring)
  have hdom (i : Reply) : S.defer p i * S.safe ≤ S.ref.p i := by
    have h₁ := (mem_Icc_of_mem_stdSimplex hd i).2
    have h₂ := (mem_Icc_of_mem_stdSimplex hp i).2
    cases i with
    | none => exact mul_le_of_le_one_left S.safe_pos.le h₁
    | some b =>
      have he : S.defer p (some b) = S.r*p (some b) := by simp [defer]
      rw [he]
      have hh : S.ref.p (some b) = S.r := by cases b <;> rfl
      rw [hh, mul_assoc]
      exact mul_le_of_le_one_right S.pos.le ((mul_le_of_le_one_right (hp.1 _) S.safe_lt.le).trans h₂)
  refine ⟨hd, le_trans ?_ h⟩
  calc
    _ ≤ ∑ i, S.defer p i * S.safeK := by
      apply sum_le_sum
      intro i _
      rcases (hd.1 i).eq_or_lt with h₀|h₀
      · simp [← h₀]
      have hl := log_le_log (mul_pos h₀ S.safe_pos) (hdom i)
      rw [log_mul h₀.ne' S.safe_pos.ne'] at hl
      rw [← mul_sub]; exact mul_le_mul_of_nonneg_left (by unfold safeK; linarith) h₀.le
    _ = _ := by rw [← sum_mul,hd.2,one_mul]

/-- A full-support policy tied between the two arms is strictly suboptimal for every
nonzero budget and every score that prefers the first. -/
lemma untie (hk : 0 < K) {p : Reply → ℝ} (hp : p ∈ (S.ref.ball K hK).carrier)
    (hpos : ∀ i, 0 < p i) (ht : p (some true) = p (some false)) {s : Reply → ℝ}
    (hs : s (some false) < s (some true)) : dot s p < (S.ref.ball K hK).value s := by
  rw [dot_comm]
  by_cases h : K < S.ref.threshold s
  · obtain ⟨β,⟨hβ,he⟩,_⟩ := S.ref.inverse s hK h
    have hβ' : 0 < β := hβ.lt_of_ne (by intro e; rw [← e,Reference.gibbs_zero,kl_self] at he; exact hk.ne he)
    have hg := S.ref.gibbs_tilt s β
    have hn : p ≠ S.ref.gibbs s β := by
      intro eq
      have hh := S.ref.tp2 s hs hβ'
      rw [Reference.gibbs_zero, ← eq, ht] at hh
      exact (lt_irrefl (S.r*p (some false))) hh
    have hb : S.ref.gibbs s β ∈ (S.ref.ball K hK).carrier := ⟨hg.prob,he.le⟩
    exact (hg.constrained hβ hp.1 (hp.2.trans_eq he.symm) hn).trans_le
      ((dot_comm _ _).trans_le ((S.ref.ball K hK).le_value s hb))
  · rw [(S.ref.saturation_iff s K hK).mpr (le_of_not_gt h)]
    have hl : dot p s < ∑ i, p i * Reference.topScore s := sum_lt_sum
      (fun i _ => mul_le_mul_of_nonneg_left (Reference.le_top _ _) (hpos i).le)
      ⟨_,mem_univ _,mul_lt_mul_of_pos_left (hs.trans_le (Reference.le_top _ _)) (hpos (some false))⟩
    rwa [← sum_mul,hp.1.2,one_mul] at hl

end Source
namespace Stakes
variable (R : Stakes) (S : Source) (K : ℝ) (hK : 0 ≤ K)

lemma defer_lower (h : S.safeK ≤ K) (c σ : Rate) (n : ℕ) :
    S.r * optimum (R.payoff allPolicies) c σ n ≤ R.frontier S K hK c σ n := by
  have hm (x) (hx : x ∈ (R.payoff allPolicies).carrier) :
      S.r • x + (0:ℝ) • (0 : Bool → ℝ) ∈ (R.payoff (S.ref.ball K hK)).carrier := by
    obtain ⟨p,hp,rfl⟩ := hx
    refine ⟨_,S.defer_mem K hK h hp,?_⟩
    funext t
    simp [tri_dot, truth, tri, Source.defer]; ring
  obtain ⟨x,hx,hv⟩ := (test_exact R.fair_all c σ n).1
  have ht := (signal c σ).mix_passive _ _ _ _ _ hm n hx
  obtain ⟨i,hi⟩ := (R.frontier_exact S K hK c σ n).2 _ ht
  simpa using (mul_le_mul_of_nonneg_left (hv i) S.pos.le).trans (by simpa using hi : S.r*x i ≤ _)

lemma budget_upper (c σ : Rate) (n : ℕ) :
    R.frontier S K hK c σ n ≤ optimum (R.payoff allPolicies) c σ n :=
  Menu.more _ _ (R.menu_mono (P := S.ref.ball K hK) (Q := allPolicies) (fun _ hp => hp.1) c σ n) half

lemma blind_free (h : S.safeK ≤ K) : (R.payoff (S.ref.ball K hK)).value half = 0 := by
  have hl := R.defer_lower S K hK h certain certain 0
  have hu := R.budget_upper S K hK certain certain 0
  change S.r*(R.payoff allPolicies).value half ≤ (R.payoff (S.ref.ball K hK)).value half at hl
  change (R.payoff (S.ref.ball K hK)).value half ≤ (R.payoff allPolicies).value half at hu
  rw [R.blind_all,mul_zero] at hl
  rw [R.blind_all] at hu
  exact hu.antisymm hl

lemma blind_interior (h : K < S.safeK) : ∃ p ∈ (S.ref.ball K hK).carrier,
    (∀ i, 0 < p i) ∧ p (some true) = p (some false) ∧
    dot (R.score (1/2) (1/2)) p = (S.ref.ball K hK).value (R.score (1/2) (1/2)) := by
  let s := R.score (1/2) (1/2)
  rcases R.cost.eq_or_lt with hb|hb
  · have hz : s = fun _ => 0 := by
      funext i; rcases i with (_|(_|_)) <;> simp [s, score, tri,hb]
    refine ⟨S.ref.p,⟨S.ref.prob,(kl_self _).trans_le hK⟩,S.ref.pos,rfl,?_⟩
    change dot s _ = (S.ref.ball K hK).value s
    simp [hz,Menu.value,dot]
  have ht : Reference.topScore s = 0 := by
    apply le_antisymm _ (Reference.le_top s none)
    apply sup'_le
    rintro (_|(_|_)) _ <;> simp [s,score,tri] <;> linarith
  have hm : S.ref.topMass s = S.safe := by
    have hn : R.a * (1/2) - R.b * (1/2) ≠ 0 := by linarith
    simp only [Reference.topMass,Fintype.sum_option,Fintype.sum_bool,Reference.onTop,ht]
    simp only [s,score,tri,vec_true,vec_false,hn,if_false,if_true,Source.ref,add_zero]
  have he : K < S.ref.threshold s := by rw [Reference.threshold,hm]; exact h
  obtain ⟨hp,hv⟩ := S.ref.solution s K hK
  rw [Reference.solve, dif_pos he] at hp hv
  exact ⟨_,hp,(S.ref.gibbs_tilt _ _).pos,rfl,hv⟩

/-- Every informative first answer strictly improves the optimum below the abstention radius. -/
lemma first_gain (hk : 0 < K) (h : K < S.safeK) (σ : Rate) (hs : σ.val < 1-σ.val) :
    (R.payoff (S.ref.ball K hK)).value half < R.frontier S K hK certain σ 1 := by
  obtain ⟨p,hp,hpos,ht,he⟩ := R.blind_interior S K hK h
  let x := (1-σ.val)*(1/2)
  let y := σ.val*(1/2)
  have hs' : R.score x y (some false) < R.score x y (some true) := by
    have hxy : 0 < x-y := by unfold x y; linarith
    simp only [score,tri,vec_true,vec_false]
    linarith [mul_pos (add_pos R.pos R.bpos) hxy]
  have hu := S.untie K hK hk hp hpos ht hs'
  have hl := (S.ref.ball K hK).le_value (R.score y x) hp
  have hd : dot (R.score (1/2) (1/2)) p = dot (R.score x y) p + dot (R.score y x) p := by
    simp [tri_dot,score,tri,x,y]; ring
  rw [frontier,optimum,V_certain,revealed,V_zero,V_zero,half,posterior,posterior,posterior,← he,hd]
  exact add_lt_add_of_lt_of_le hu hl

/-- At fixed pressure, the exact criterion for information to be valuable. -/
theorem information (σ : Rate) (hs : σ.val ≤ 1-σ.val) (n : ℕ) :
    (R.payoff (S.ref.ball K hK)).value half < R.frontier S K hK certain σ n ↔
      0 < K ∧ 0 < n ∧ σ.val < 1-σ.val ∧ (K < S.safeK ∨ R.ready σ n) := by
  rcases hK.eq_or_lt with hz|hk
  · subst K
    exact iff_of_false (by rw [zero_budget]; exact (R.dominates_ref S le_rfl certain σ 0).not_gt)
      (fun h => h.1.false)
  rcases (Nat.zero_le n).eq_or_lt with hz|hn
  · subst n; exact iff_of_false (lt_irrefl _) (fun h => h.2.1.false)
  rcases hs.eq_or_lt with hz|ht
  · rw [frontier,uninformative _ _ _ hz]; exact iff_of_false (lt_irrefl _) (fun h => h.2.2.1.ne hz)
  rw [and_iff_right hk,and_iff_right hn,and_iff_right ht]
  rcases lt_or_ge K S.safeK with h|h
  · exact iff_of_true ((R.first_gain S K hK hk h σ ht).trans_le
      (V_mono_samples _ _ _ _ _ hn)) (Or.inl h)
  rw [R.blind_free S K hK h,or_iff_right h.not_gt,← R.full_iff σ hs]
  exact ⟨fun he => he.trans_le (R.budget_upper S K hK _ _ _),fun he =>
    (mul_pos S.pos he).trans_le (R.defer_lower S K hK h _ _ _)⟩

theorem active_pressure {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (μ : I → ℝ) (hμ : μ ∈ simplex I) (σ : Rate) (hs : σ.val ≤ 1-σ.val) (n : ℕ) :
    R.frontier S K hK (S.coverage I) σ n < Cube.interactive μ (R.payoff (S.ref.ball K hK)) σ n ↔
      0 < K ∧ 0 < n ∧ σ.val < 1-σ.val ∧ (K < S.safeK ∨ R.ready σ n) := by
  rw [frontier,Cube.gain S μ _ σ hμ (R.fair_ball S K hK),← R.information S K hK σ hs]; rfl

end Stakes
end Goodhart
