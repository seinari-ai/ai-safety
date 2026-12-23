import Goodhart.Transition

/-! One raw comparison across five prompts. Every policy value here is for the same
observation experiment; in particular the fitted ranking has above-chance accuracy. -/

noncomputable section
namespace Goodhart.ExampleCollapse
open Set

def R : Stakes := ⟨1,2,by norm_num,by norm_num⟩
def S : Source := ⟨1/4,by norm_num,by norm_num⟩
def σ : Rate := ⟨13/42,by norm_num⟩
def c := S.coverage (Fin 5)
def u := accuracy c σ 1

lemma coverage : c.val = 1/8 := by norm_num [c,Source.coverage,Source.hit,Source.safe,S]
lemma learned : u = 11/21 := by rw [u,accuracy_one _ _ (by norm_num [σ]),coverage]; norm_num [σ]
lemma better : 1/2 < u := by rw [learned]; norm_num
lemma top : R.high u = -3/7 := by rw [learned]; norm_num [R,Stakes.high]
lemma base : R.baseline S = -1/4 := by norm_num [R,S,Stakes.baseline]
lemma root : R.D S u (3/4) (3/4) = 0 := by
  rw [learned]; norm_num [R,S,Stakes.D,Stakes.high,Stakes.low,Source.safe]

/-- The minimax ranking curve strictly rises to -12/49, then falls to -3/7. -/
theorem peak : S.pressure (3/4) ∈ Ioo 0 S.limitK ∧
    (∀ (h : 0 ≤ S.pressure (3/4)), R.naive S u (S.pressure (3/4)) h = -12/49) ∧
    (∀ (K L : ℝ) (hK : 0 ≤ K) (hL : 0 ≤ L), K < L → L ≤ S.limitK →
      (L ≤ S.pressure (3/4) → R.naive S u K hK < R.naive S u L hL) ∧
      (S.pressure (3/4) ≤ K → R.naive S u L hL < R.naive S u K hK)) ∧
    ∀ (K : ℝ) (hK : 0 ≤ K), S.limitK ≤ K → R.naive S u K hK = -3/7 := by
  have ht := top.trans_lt (by norm_num : (-3:ℝ)/7 < 0)
  obtain ⟨z,hz,he,hp,hm⟩ := R.collapse S u better ht
  have eq := (R.D_mono S u better).injOn (Ioo_subset_Icc_self hz)
    (show (3:ℝ)/4 ∈ Icc 0 1 by norm_num) (he.trans root.symm)
  subst z
  refine ⟨hp,fun h => ?_,hm,fun _ hK hs => (R.naive_limit S u hK hs).trans top⟩
  have hk : S.atK _ h = 3/4 := S.pressure_strict.injOn (S.atK_mem h)
    (by norm_num) (by rw [S.atK_spec,min_eq_left hp.2.le])
  rw [Stakes.naive,hk,learned]
  norm_num [R,S,Stakes.result,Stakes.high,Stakes.low,Source.path,Source.denom,Source.safe,tri]

/-- Radius at which this curve first crosses its baseline, and the draw count at which
best-of-N does the same. -/
theorem crash : S.pressure (3/4) < S.pressure (5/9) ∧
    (∀ K hK, R.naive S u K hK < -1/4 ↔ S.pressure (5/9) < K) ∧
    R.search S u 0 = -1/4 ∧ R.search S u 1 = -25/112 ∧ R.search S u 2 = -115/448 ∧
    ∀ m : ℕ, 1 ≤ m → R.search S u (m+1) < R.search S u m := by
  have ht := top.trans_lt (by norm_num : (-3:ℝ)/7 < 0)
  have hc := (R.crossing S u better (by rw [top,base]; norm_num)).2.2
  have e : (R.baseline S-R.high u)/(R.baseline S-R.low u) = 5/9 := by
    rw [base,top,learned]; norm_num [R,Stakes.low]
  rw [e,base] at hc
  have h₁ : R.search S u 1 = -25/112 := by rw [Stakes.search_eq,learned]; norm_num [R,S,Stakes.high,Stakes.low]
  have h₂ : R.search S u 2 = -115/448 := by rw [Stakes.search_eq,learned]; norm_num [R,S,Stakes.high,Stakes.low]
  have h := (R.search_turn S u better ht 1).2.mp (by rw [h₁,h₂]; norm_num)
  exact ⟨S.pressure_strict (by norm_num) (by norm_num) (by norm_num),hc,(R.search_zero S u).trans base,h₁,h₂,
    fun m hm => (R.search_turn S u better ht m).2.mpr (h.trans_le (Nat.cast_le.mpr hm))⟩

lemma ceiling : optimum (R.payoff allPolicies) c σ 1 = 1/112 := by
  rw [optimum,V_step,coverage,V_zero,V_zero,V_zero,R.reject_value,R.reject_value,R.reject_value]
  norm_num [R,σ]

/-- Same five prompts and one observation, with arbitrary test weights and all randomized
learners, measured at saturation. -/
theorem raw (μ : Fin 5 → ℝ) (hμ : μ ∈ simplex (Fin 5)) (K : ℝ) (hK : 0 ≤ K) (hs : S.cap ≤ K) :
    let game := fun P => (S.sample (Fin 5) σ).passive (Survey.tasks μ (fun _ => R.payoff P)) 1
    (game (S.ref.ball K hK)).Exact (1/112) ∧
    (game (ranking (S.path (S.atK K hK)))).Exact (-3/7) ∧
    (game (ranking (S.tournament 1))).Exact (-25/112) ∧
    (game (ranking (S.tournament 2))).Exact (-115/448) := by
  have h := Stakes.scaling (Fin 5) R S σ 1 μ hμ
  have hf := h.1 K hK
  have hr : R.frontier S K hK c σ 1 = 1/112 := (R.plateau S hK hs c σ 1).trans ceiling
  have hn := peak.2.2.2 K hK ((le_max_left _ _).trans hs)
  rw [← hr,← hn,← crash.2.2.2.1,← crash.2.2.2.2.1]
  exact ⟨hf.1,hf.2,h.2.1 1,h.2.1 2⟩

end Goodhart.ExampleCollapse
