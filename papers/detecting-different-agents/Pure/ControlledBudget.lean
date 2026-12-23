import Pure.ControlledSamples

/-! A single directed KL budget on observable histories. A nonnegative
potential permits bursts of information and charges unspent credit at stop. -/
namespace Controlled.Machine
open Coin Real Filter Topology
noncomputable section
variable {A S U : Type} [Fintype S] [Fintype U] {P : Machine A Bool S} {Q : Machine A Bool U}
  {c : ℝ} {V : List (A × Bool) → ℝ}

structure Budget (P : Machine A Bool S) (Q : Machine A Bool U) (c : ℝ)
    (V : List (A × Bool) → ℝ) : Prop where
  left : ∀ w, 0 < P.law w
  right : ∀ w, 0 < Q.law w
  nn : ∀ w, 0 ≤ V w
  step : ∀ w a, kl (P.chance w a) (Q.chance w a) +
      mix (P.chance w a) (V (w++[(a,true)])) (V (w++[(a,false)])) ≤ c + V w

theorem chance_open (p : ∀ w, 0 < P.law w) (w a) : P.chance w a ∈ Set.Ioo (0:ℝ) 1 := by
  have h := P.law_step w a
  rw [Fintype.sum_bool] at h
  exact ⟨div_pos (p _) (p _),(div_lt_one (p _)).mpr (by linarith [p (w++[(a,false)])])⟩

/-- A one-step comparison gives a zero-credit KL certificate. -/
theorem Below.budget {h} (g : P.Below Q h) (hh : 0 < h) (hu : h < 1) {c : ℝ}
    (cap : info h ≤ c) : P.Budget Q c (fun _ => 0) := by
  refine ⟨g.left,g.right,fun _ => le_rfl,fun w a => ?_⟩
  generalize hp : P.chance w a = p
  generalize hq : Q.chance w a = q
  have u := chance_open g.left w a
  have v := chance_open g.right w a
  have r := g.step w a
  rw [hp] at u r; rw [hq] at v r
  have b := (simulate r .yes .no).bound hh hu (div_pos u.1 v.1)
    (div_pos (sub_pos.mpr u.2) (sub_pos.mpr v.2))
  simp only [mix,mul_zero,mul_one,add_zero,one_mul] at b ⊢
  have f : score (p/q) ((1-p)/(1-q)) p q = kl p q := by
    rw [score,mix,mix,kl,mul_div_cancel₀ _ v.1.ne',mul_div_cancel₀ _ (sub_pos.mpr v.2).ne']
    ring
  rw [f] at b; exact b.trans cap

namespace Budget
variable (g : P.Budget Q c V)
include g

private theorem tree {k} (t : Test A Bool k) (w) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    score x y (P.accept t w / P.law w) (Q.accept t w / Q.law w) ≤ P.duration t w * c + V w := by
  induction t generalizing w x y with
  | stop b =>
    cases b <;> simp [accept,duration,score,mix,div_self (g.left w).ne',div_self (g.right w).ne'] <;>
      linarith [g.nn w,log_le_sub_one_of_pos hx,log_le_sub_one_of_pos hy]
  | ask a f ih =>
    have u := chance_open g.left w a
    have v := chance_open g.right w a
    rw [P.divide_accept g.left,Q.divide_accept g.right,duration,Coin.split u v hx hy]
    have l := div_pos v.1 u.1
    have r := div_pos (sub_pos.mpr v.2) (sub_pos.mpr u.2)
    have h := g.step w a
    have b := mul_le_mul_of_nonneg_left (ih true (w++[(a,true)]) (mul_pos l hx) (mul_pos l hy)) u.1.le
    have d := mul_le_mul_of_nonneg_left (ih false (w++[(a,false)]) (mul_pos r hx) (mul_pos r hy))
      (sub_nonneg.mpr u.2.le)
    unfold mix at h ⊢; linarith only [b,d,h]

theorem score_bound {k} (e : Experiment A Bool k) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    score x y (P.report e) (Q.report e) ≤ P.expected e * c + V [] := by
  let v := fun t : Test A Bool k => score x y (P.accept t []) (Q.accept t [])
  have l := e.pos (c • (fun t => P.duration t []) + (fun _ => V []) - v) fun t => by
    have h := g.tree t [] hx hy
    simp only [law_nil,div_one] at h
    exact sub_nonneg.mpr (h.trans_eq (by rw [mul_comm]; rfl))
  have cn : e.avg (fun _ => V []) = V [] := by
    rw [show (fun _ : Test A Bool k => V []) = V [] • (1 : Test A Bool k → ℝ) by ext; simp]
    simp [Experiment.total]
  rw [map_sub,map_add,map_smul,cn,sub_nonneg,smul_eq_mul,mul_comm] at l
  rwa [report,report,← avg_score,expected]

theorem limit (e : ∀ k, Experiment A Bool k) {a b n : ℝ}
    (pa : Tendsto (fun k => P.report (e k)) atTop (𝓝 a))
    (pb : Tendsto (fun k => Q.report (e k)) atTop (𝓝 b))
    (pn : Tendsto (fun k => P.expected (e k)) atTop (𝓝 n)) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    score x y a b ≤ n * c + V [] := by
  have l : Tendsto (fun k => score x y (P.report (e k)) (Q.report (e k))) atTop (𝓝 (score x y a b)) := by
    unfold score mix; exact (((pa.mul_const _).add ((pa.const_sub 1).mul_const _)).sub
      ((pb.mul_const _).add ((pb.const_sub 1).mul_const _))).add_const _
  exact le_of_tendsto_of_tendsto l ((pn.mul_const c).add_const _) (Eventually.of_forall fun k => g.score_bound (e k) hx hy)

#print axioms limit
end Budget
end
end Controlled.Machine
