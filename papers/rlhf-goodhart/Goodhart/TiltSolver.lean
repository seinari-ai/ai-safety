import Goodhart.Reversals

/-! An explicit scalar solver for every finite hard-KL problem, including ties, a flat
score, zero budget, and saturation. This makes the terminal optimization in the statistical
recursion a one-dimensional inversion, not an unspecified policy oracle. -/

noncomputable section
namespace Goodhart.Reference
open Real Filter Topology Finset Set
variable {A : Type} [Fintype A] [Nonempty A] (q : Reference A) (s : A → ℝ)

def topScore := Finset.univ.sup' univ_nonempty s

def onTop (i : A) := if s i = topScore s then q.p i else 0

def topMass := ∑ i, q.onTop s i

def restrict (i : A) := q.onTop s i / q.topMass s

def threshold := -log (q.topMass s)

lemma le_top (i : A) : s i ≤ topScore s := le_sup' s (mem_univ i)

lemma topMass_pos : 0 < q.topMass s := by
  obtain ⟨i,_,hi⟩ := exists_mem_eq_sup' (univ_nonempty (α := A)) s
  refine sum_pos' (fun j _ => ?_) ⟨i,mem_univ _,?_⟩
  · unfold onTop; split; exact (q.pos _).le; exact le_rfl
  · rw [onTop, if_pos (show s i = topScore s from hi.symm)]; exact q.pos i

lemma restrict_prob : q.restrict s ∈ simplex A := by
  constructor
  · intro i; apply div_nonneg _ (q.topMass_pos s).le
    unfold onTop; split; exact (q.pos _).le; exact le_rfl
  · simp only [restrict, div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ (q.topMass_pos s).ne'

lemma restrict_reward : dot (q.restrict s) s = topScore s := by
  calc
    _ = ∑ i, q.restrict s i * topScore s := by
      apply sum_congr rfl
      intro i _
      by_cases h : s i = topScore s
      · rw [h]
      · simp [restrict,onTop,h]
    _ = _ := by rw [← sum_mul, (q.restrict_prob s).2, one_mul]

lemma restrict_kl : kl (q.restrict s) q.p = q.threshold s := by
  calc
    _ = ∑ i, q.restrict s i * (-log (q.topMass s)) := by
      apply sum_congr rfl
      intro i _
      by_cases h : s i = topScore s
      · rw [restrict, onTop, if_pos h, log_div (q.pos i).ne' (q.topMass_pos s).ne']; ring
      · simp [restrict,onTop,h]
    _ = _ := by rw [← sum_mul,(q.restrict_prob s).2,one_mul]; rfl

lemma shifted (β c : ℝ) : q.gibbs (fun i => s i - c) β = q.gibbs s β := by
  apply (q.gibbs_tilt _ β).unique
  have h := q.gibbs_tilt s β
  obtain ⟨a,ha⟩ := h.offset
  refine ⟨h.prob,h.pos,a-β*c,fun i => ?_⟩
  rw [ha]; ring

theorem tilt_limit : Tendsto (q.gibbs s) atTop (𝓝 (q.restrict s)) := by
  let f := fun i => s i - topScore s
  have h (i : A) : Tendsto (fun β => q.p i * exp (β * f i)) atTop (𝓝 (q.onTop s i)) := by
    rcases (le_top s i).eq_or_lt with he|he
    · simp [f,onTop,he]
    · have ht : Tendsto (fun β => exp (β * f i)) atTop (𝓝 0) :=
        tendsto_exp_atBot.comp (tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr he))
      simpa [onTop,he.ne] using ht.const_mul (q.p i)
  have hz : Tendsto (q.Z f) atTop (𝓝 (q.topMass s)) := tendsto_finsetSum univ fun i _ => h i
  apply tendsto_pi_nhds.mpr
  intro i
  have e := (h i).div hz (q.topMass_pos s).ne'
  change Tendsto (fun β => q.gibbs f β i) atTop (𝓝 (q.restrict s i)) at e
  simpa only [f,shifted] using e

omit [Nonempty A] in
lemma gibbs_zero : q.gibbs s 0 = q.p := by
  funext i; simp [gibbs,Z,q.prob.2]

lemma radius_continuous : Continuous (fun β => kl (q.gibbs s β) q.p) := by
  apply (continuous_kl q.p).comp
  apply continuous_pi
  intro i
  unfold gibbs
  exact Continuous.div (by fun_prop) (by unfold Z; fun_prop) fun b => (q.Z_pos s b).ne'

lemma threshold_pos_witness (h : 0 < q.threshold s) : ∃ i j, s i < s j := by
  by_contra! hn
  have he (i : A) : s i = topScore s := (le_top s i).antisymm (sup'_le _ _ (fun j _ => hn i j))
  have hm : q.topMass s = 1 := by simp [topMass,onTop,he,q.prob.2]
  simp [threshold,hm] at h

/-- In the interior a strictly monotone scalar inversion is enough. -/
theorem inverse {K : ℝ} (hK : 0 ≤ K) (ht : K < q.threshold s) :
    ∃! β, 0 ≤ β ∧ kl (q.gibbs s β) q.p = K := by
  obtain ⟨i,j,hij⟩ := q.threshold_pos_witness s (hK.trans_lt ht)
  have hl : Tendsto (fun β => kl (q.gibbs s β) q.p) atTop (𝓝 (q.threshold s)) := by
    rw [← q.restrict_kl]; exact ((continuous_kl q.p).tendsto _).comp (q.tilt_limit s)
  obtain ⟨B,hB,hb⟩ := ((eventually_gt_atTop (0:ℝ)).and (hl.eventually_const_lt ht)).exists
  have hz : kl (q.gibbs s 0) q.p = 0 := by rw [gibbs_zero,kl_self]
  obtain ⟨β,hβ,e⟩ := intermediate_value_Icc hB.le (q.radius_continuous s).continuousOn
    (show K ∈ Set.Icc _ _ from ⟨hz.trans_le hK,hb.le⟩)
  exact ⟨β,⟨hβ.1,e⟩,fun γ hγ => (q.pressure_strict s hij).injOn hγ.1 hβ.1 (hγ.2.trans e.symm)⟩

def solve (K : ℝ) (hK : 0 ≤ K) : A → ℝ :=
  if h : K < q.threshold s then q.gibbs s (q.inverse s hK h).exists.choose else q.restrict s

theorem solution (K : ℝ) (hK : 0 ≤ K) :
    q.solve s K hK ∈ (q.ball K hK).carrier ∧ dot s (q.solve s K hK) = (q.ball K hK).value s := by
  have cert (p : A → ℝ) (hp : p ∈ (q.ball K hK).carrier)
      (he : ∀ x ∈ (q.ball K hK).carrier, dot x s ≤ dot p s) :
      p ∈ (q.ball K hK).carrier ∧ dot s p = (q.ball K hK).value s := by
    refine ⟨hp,((q.ball K hK).le_value s hp).antisymm ?_⟩
    exact (q.ball K hK).value_le s fun x hx => by rw [dot_comm s x,dot_comm s p]; exact he _ hx
  rw [solve]
  split
  next ht =>
    obtain ⟨hβ,he⟩ := (q.inverse s hK ht).exists.choose_spec
    have hg := q.gibbs_tilt s (q.inverse s hK ht).exists.choose
    refine cert _ ⟨hg.prob,he.le⟩ (fun x hx => ?_)
    by_cases h : x = q.gibbs s (q.inverse s hK ht).exists.choose
    · rw [h]
    exact (hg.constrained hβ hx.1 (hx.2.trans_eq he.symm) h).le
  next ht =>
    refine cert _ ⟨q.restrict_prob s,(q.restrict_kl s).trans_le (le_of_not_gt ht)⟩ (fun x hx => ?_)
    rw [restrict_reward]; exact dot_le hx.1 (le_top s)

/-- The saturation radius is necessary as well as sufficient, including when several
responses have the top score. -/
theorem saturation_iff (K : ℝ) (hK : 0 ≤ K) :
    (q.ball K hK).value s = topScore s ↔ q.threshold s ≤ K := by
  rw [← (q.solution s K hK).2,dot_comm,solve]
  split
  next h =>
    obtain ⟨i,j,hij⟩ := q.threshold_pos_witness s (hK.trans_lt h)
    have hg := q.gibbs_tilt s (q.inverse s hK h).exists.choose
    let p := q.gibbs s (q.inverse s hK h).exists.choose
    have hl : dot p s < ∑ k, p k * topScore s := sum_lt_sum
      (fun k _ => mul_le_mul_of_nonneg_left (le_top s k) (hg.pos k).le)
      ⟨i,mem_univ i,mul_lt_mul_of_pos_left (hij.trans_le (le_top s j)) (hg.pos i)⟩
    have hp : ∑ k, p k = 1 := hg.prob.2
    rw [← sum_mul,hp,one_mul] at hl
    exact iff_of_false hl.ne h.not_ge
  next h => exact iff_of_true (q.restrict_reward s) (le_of_not_gt h)

end Goodhart.Reference
