import Pure.ControlledPosterior
import Pure.ControlledPoles
import Pure.ControlledExtract

/-! Filter certificate for the original interpolation example. Track seven
posterior moments simultaneously; at the eighth, individual column norms
suffice. Thus the finite rational checks apply to every adaptive history. -/
namespace Controlled.Poles
open Machine Sharp Coin Finset
noncomputable section

private theorem pos (b : Bool) (w : Word) : 0 < (source b).law w :=
  (close b).positive (by norm_num) w

/-- Posterior expectation of the j-th centered column. -/
def post (b : Bool) (w : Word) (j : ℕ) :=
  (source b).eval w (((reset b).D ^ j) 1) / (source b).law w

def prob (b : Bool) (w : Word) (x : Bool × Bool) := (source b).law (w++[x]) / (source b).law w

private theorem lower (b : Bool) (w : Word) (x) : 499/1000 ≤ prob b w x := by
  refine (le_div_iff₀ (pos _ _)).mpr ?_
  have e := ((close b).extend w x).1
  norm_num at e; linarith

private theorem post_bound {b : Bool} {j : ℕ} {c : ℚ} (h : ∀ i, |iterate b j i| ≤ c) (w : Word) :
    |post b w j| ≤ (c:ℝ) := by
  let v := ((reset b).D ^ j) 1
  have e (i : I) : |v i| ≤ (c:ℝ) := by
    unfold v; simp only [powers]; exact_mod_cast h i
  rw [post,abs_div,abs_of_pos (pos _ _),div_le_iff₀ (pos _ _)]
  exact (source b).eval_bound w v e

private theorem origin (b : Bool) (j : ℕ) : post b [] j = (moment b j : ℝ) := by
  rw [post,law_nil,div_one,← read]; rfl

/-- Filtering a bit shifts the centered column by one and adds the reset. -/
theorem update (b : Bool) (w : Word) (x) (j : ℕ) :
    prob b w x * post b (w++[x]) j = (moment b j : ℝ)/2 + sign x * post b w (j+1) := by
  unfold post prob
  rw [eval_append,(reset b).split,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,eval_unit,
    mul_one,pow_succ',Module.End.mul_apply]
  have e : Machine.row (source b).initial (((reset b).D ^ j) 1) = (moment b j : ℝ) := read b j
  rw [e]; field_simp [(pos b w).ne',(pos b (w++[x])).ne']

private theorem abs_sign (x) : |sign x| = 1 := by unfold sign; split <;> norm_num

private theorem prob_eq (b : Bool) (w : Word) (x) : prob b w x = 1/2 + sign x * post b w 1 := by
  have e := update b w x 0
  have o : post b (w++[x]) 0 = 1 := by
    simp only [post,pow_zero,Module.End.one_apply,eval_unit,div_self (pos _ _).ne']
  have m : moment b 0 = 1 := by cases b <;> decide +kernel
  simpa only [o,m,mul_one,Rat.cast_one] using e

private theorem diff (w : Word) (x) :
    |prob false w x - prob true w x| = |post false w 1 - post true w 1| := by
  rw [prob_eq,prob_eq,add_sub_add_left_eq_sub,← mul_sub,abs_mul,abs_sign,one_mul]

private theorem terminal_gap (w : Word) : |post false w 8 - post true w 8| ≤ (budget 8 : ℝ) := by
  have e := (abs_sub _ _).trans (add_le_add (post_bound (terminal false) w) (post_bound (terminal true) w))
  exact e.trans (by norm_num [budget])

private theorem balance (w : Word) (x) (j : ℕ) : prob false w x * (post false (w++[x]) j - post true (w++[x]) j) =
    ((moment false j : ℝ) - moment true j)/2 + sign x * (post false w (j+1) - post true w (j+1)) +
    (prob true w x - prob false w x) * post true (w++[x]) j := by
  linarith only [update false w x j,update true w x j]

private theorem step (w : Word) (x) (i : Fin 7) (j : ℕ) (hj : j = i.val+1)
    (h₁ : |post false w 1 - post true w 1| ≤ (budget 1 : ℝ))
    (hn : |post false w (j+1) - post true w (j+1)| ≤ (budget (j+1) : ℝ)) :
    |post false (w++[x]) j - post true (w++[x]) j| ≤ (budget j : ℝ) := by
  have hq := lower false w x
  have pp : 0 < prob false w x := by linarith
  apply le_of_mul_le_mul_left _ pp
  rw [← abs_of_pos pp,← abs_mul,balance w x j]
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_add_le _ _) _).trans ?_)
  rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),abs_mul,abs_sign,one_mul,abs_mul,abs_sub_comm (prob true _ _),diff]
  have sm : |post true (w++[x]) j| ≤ ((1/1000 : ℚ)^j : ℚ) := by rw [hj]; exact post_bound (small i) _
  have cert := (Rat.cast_le (K := ℝ)).mpr (pass i)
  rw [← hj] at cert
  push_cast at cert
  have cost := mul_le_mul h₁ sm (abs_nonneg _) ((abs_nonneg _).trans h₁)
  push_cast at cost
  have nn : 0 ≤ (budget j : ℝ) := by
    have e : 0 ≤ budget (i.val+1) := (abs_nonneg _).trans (initial i)
    rw [hj]; exact_mod_cast e
  exact (add_le_add (add_le_add le_rfl hn) cost).trans (cert.trans
    (mul_le_mul_of_nonneg_right (hq.trans (le_abs_self _)) nn))

/-- Uniform over every finite history, with no lower cutoff on its probability. -/
theorem invariant (w : Word) (i : Fin 7) :
    |post false w (i.val+1) - post true w (i.val+1)| ≤ (budget (i.val+1) : ℝ) := by
  induction w using List.reverseRecOn generalizing i with
  | nil => rw [origin,origin]; exact_mod_cast initial i
  | append_singleton w x ih =>
    refine step w x i _ rfl (ih 0) ?_
    by_cases h : i.val+1 < 7
    · exact ih ⟨i.val+1,h⟩
    · rw [show i.val+1+1 = 8 by omega]
      exact terminal_gap _

private theorem close_chance (w : Word) (a : Bool) (b : Bool) : |(source b).chance w a - 1/2| ≤ 1/1000 := by
  simpa [chance] using ((close b).conditional (by norm_num) w a).2

theorem forward {h : ℝ} (hh : 103/10^28 ≤ h) : (source false).Below (source true) h := by
  refine ⟨pos _,pos _,fun w a => (channel_iff (by linarith)).mpr ?_⟩
  have e := (diff w (a,true)).trans_le (invariant w 0)
  change |(source false).chance w a - (source true).chance w a| ≤ (budget 1 : ℝ) at e
  obtain ⟨l,r⟩ := abs_le.mp (close_chance w a false)
  obtain ⟨l',r'⟩ := abs_le.mp (close_chance w a true)
  norm_num [budget] at e
  constructor <;> refine le_trans (b := (103/10^28:ℝ)*_) ?_ (mul_le_mul_of_nonneg_right hh (by linarith)) <;> linarith

theorem comparison : (source false).Below (source true) (155/10^28) := forward (by norm_num)

/-- Lower tolerances for each informative column. A degree-j gap becomes
visible after 5−j observations. -/
private def floorGap (j : ℕ) : ℚ :=
  (match j with
  | 1 => 9470 | 2 => 4760 | 3 => 2390 | 4 => 1200 | _ => 605) / 10^30

private theorem margin (i : Fin 5) : let j := i.val+1
    501/1000 * floorGap j + budget 1*(1/1000)^j ≤
      if j = 5 then |moment false j - moment true j|/2 - budget 6 else floorGap (j+1) := by
  revert i; decide +kernel

private theorem reverse_step (w : Word) (x) (j : ℕ) (i : Fin 5) (hi : j = i.val+1)
    (ih : j < 5 → (floorGap (j+1) : ℝ) ≤ |post false w (j+1) - post true w (j+1)|) :
    (floorGap j : ℝ) ≤ |post false (w++[x]) j - post true (w++[x]) j| := by
  have up : prob false w x ≤ 501/1000 := by
    refine (div_le_iff₀ (pos _ _)).mpr ?_
    have e := ((close false).extend w x).2
    norm_num at e; linarith
  have pp : 0 < prob false w x := by linarith [lower false w x]
  have sm : |post true (w++[x]) j| ≤ ((1/1000 : ℚ)^j : ℚ) := by
    rw [hi]; exact post_bound (small ⟨i.val,by omega⟩) _
  have dd : |prob true w x - prob false w x| ≤ (budget 1 : ℝ) := by
    rw [abs_sub_comm,diff]; exact invariant w 0
  have cost := mul_le_mul dd sm (abs_nonneg _) ((abs_nonneg _).trans dd)
  push_cast at cost
  have e := abs_sub (prob false w x * (post false (w++[x]) j - post true (w++[x]) j))
    ((prob true w x - prob false w x) * post true (w++[x]) j)
  conv_lhs at e => rw [balance,add_sub_cancel_right]
  rw [abs_mul,abs_of_pos pp,abs_mul] at e
  have bound := e.trans (add_le_add (mul_le_mul_of_nonneg_right up (abs_nonneg _)) cost)
  have cert := (Rat.cast_le (K := ℝ)).mpr (margin i)
  rw [← hi] at cert
  by_cases hj : j = 5
  · rw [if_pos hj] at cert
    push_cast at cert
    have u := abs_sub ((↑(moment false j) - ↑(moment true j))/2 +
      sign x * (post false w (j+1) - post true w (j+1)))
      (sign x * (post false w (j+1) - post true w (j+1)))
    rw [add_sub_cancel_right,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)] at u
    have l : |sign x * (post false w (j+1) - post true w (j+1))| ≤ (budget 6 : ℝ) := by
      rw [abs_mul,abs_sign,one_mul,hj]; exact invariant w 5
    linarith only [u,l,bound,cert]
  · rw [if_neg hj] at cert
    push_cast at cert
    have he : moment false j = moment true j := agree ⟨j,by omega⟩
    rw [he,sub_self,zero_div,zero_add,abs_mul,abs_sign,one_mul] at bound
    linarith only [bound,cert,ih (by omega)]

theorem informative (w : Word) (j : ℕ) (l : 1 ≤ j) (r : j ≤ 5) (h : 5 ≤ w.length+j) :
    (floorGap j : ℝ) ≤ |post false w j - post true w j| := by
  induction w using List.reverseRecOn generalizing j with
  | nil =>
    simp only [List.length_nil,zero_add] at h
    rw [le_antisymm r h,origin,origin]
    exact_mod_cast (show floorGap 5 ≤ |moment false 5 - moment true 5| by decide +kernel)
  | append_singleton w x ih =>
    simp only [List.length_append,List.length_singleton] at h
    exact reverse_step w x j ⟨j-1,by omega⟩ (by simp [l]) fun hj => ih _ (by omega) (by omega) (by omega)

/-- Any four-bit history suffices, including arbitrarily unlikely prefixes. -/
theorem reverse (w : Word) (h : 4 ≤ w.length) :
    (source false).Extracts (source true) w (high (94/10^28)) (low (94/10^28)) := by
  intro v hv
  have l := informative v 1 le_rfl (by decide) (by have := hv.length_le; omega)
  rw [← diff v (false,true)] at l
  change (floorGap 1 : ℝ) ≤ |(source false).chance v false - (source true).chance v false| at l
  norm_num [floorGap] at l
  obtain ⟨a,b⟩ := abs_le.mp (close_chance v false false)
  obtain ⟨c,d⟩ := abs_le.mp (close_chance v false true)
  refine ⟨false,extract ?_ (by norm_num) ?_ ?_ ?_ ?_⟩
  · exact sub_ne_zero.mp (abs_pos.mp (by linarith))
  all_goals linarith

open Filter

open scoped Topology

/-- The tighter comparison gives a stronger expected-duration bound on
this same pair, also for limits of randomized finite experiments. -/
theorem tightened (e : ∀ k, Experiment Bool Bool k) (a b n : ℝ)
    (pa : Tendsto (fun k => (source false).report (e k)) atTop (𝓝 a))
    (pb : Tendsto (fun k => (source true).report (e k)) atTop (𝓝 b))
    (pn : Tendsto (fun k => (source false).expected (e k)) atTop (𝓝 n))
    (ha : 1-1/20 ≤ a) (hb : b ≤ 1/20) : 124*10^50 < n := by
  exact cost (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((forward le_rfl).limit_lower (by norm_num) (by norm_num) e pa pb pn (by norm_num) (by norm_num) ha hb)

theorem finite {k : ℕ} (e : Experiment Bool Bool k) (ha : 1-1/20 ≤ (source false).report e)
    (hb : (source true).report e ≤ 1/20) : 124*10^50 < (source false).expected e :=
  cost (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    ((forward le_rfl).sample_lower (by norm_num) (by norm_num) e (by norm_num) (by norm_num) ha hb)

theorem original : Attains (source false) (source true) ∧
    (∀ k : ℕ, (∃ e : Experiment Bool Bool k, (source false).report e ≠ (source true).report e) ↔ 5 ≤ k) ∧
    (∀ k (e : Experiment Bool Bool k), 1-1/20 ≤ (source false).report e → (source true).report e ≤ 1/20 →
      55*10^50 < (source false).expected e) ∧
    ∀ (e : ∀ k, Experiment Bool Bool k) (a b n : ℝ),
      Tendsto (fun k => (source false).report (e k)) atTop (𝓝 a) →
      Tendsto (fun k => (source true).report (e k)) atTop (𝓝 b) →
      Tendsto (fun k => (source false).expected (e k)) atTop (𝓝 n) →
      1-1/20 ≤ a → b ≤ 1/20 → 55*10^50 < n := by
  refine ⟨sharp,sharp.adaptive,fun _ => comparison.five_percent,fun e a b n pa pb pn ha hb => ?_⟩
  exact lt_trans (by norm_num : (55:ℝ)*10^50 < 124*10^50) (tightened e a b n pa pb pn ha hb)

#print axioms finite
#print axioms tightened
#print axioms reverse
#print axioms comparison
#print axioms original
end
end Controlled.Poles
