import Pure.ControlledCoin
import Pure.ControlledExperiment

/-! Price stopped adaptive binary experiments with history-dependent
conditional probabilities. Decisions can use a common random tape. -/
namespace Controlled
open Coin Real Filter
open scoped Topology
noncomputable section
variable {A S U : Type} [Fintype S] [Fintype U] {k : ℕ}

namespace Machine
variable (P : Machine A Bool S) (Q : Machine A Bool U)

def chance (u : List (A × Bool)) (a : A) := P.law (u++[(a,true)]) / P.law u

def duration : {j : ℕ} → Test A Bool j → List (A × Bool) → ℝ
  | _, .stop _, _ => 0
  | _, .ask a next, u => 1 + mix (P.chance u a)
      (duration (next true) (u++[(a,true)])) (duration (next false) (u++[(a,false)]))

def expected (e : Experiment A Bool k) := e.avg (fun t => P.duration t [])

structure Below (h : ℝ) : Prop where
  left : ∀ u, 0 < P.law u
  right : ∀ u, 0 < Q.law u
  step : ∀ u a, Channel h (P.chance u a) (Q.chance u a)

theorem divide_accept (hp : ∀ u, 0 < P.law u) (a : A) (f : Bool → Test A Bool k) (u) :
    P.accept (.ask a f) u / P.law u = mix (P.chance u a)
    (P.accept (f true) (u++[(a,true)]) / P.law (u++[(a,true)]))
    (P.accept (f false) (u++[(a,false)]) / P.law (u++[(a,false)])) := by
  have l := P.law_step u a
  rw [Fintype.sum_bool] at l
  have e : 1 - P.chance u a = P.law (u++[(a,false)]) / P.law u := by
    unfold chance; field_simp [(hp u).ne']; linarith
  rw [accept,Fintype.sum_bool,mix,e,chance]
  field_simp [(hp u).ne',(hp (u++[(a,true)])).ne',(hp (u++[(a,false)])).ne']

variable {P Q} {h : ℝ}

theorem Below.simulation (g : P.Below Q h) (t : Test A Bool k) (u) :
    Procedure h (P.accept t u / P.law u) (Q.accept t u / Q.law u) (P.duration t u) := by
  induction t generalizing u with
  | stop b =>
    cases b <;> simp only [accept,duration,Bool.false_eq_true,if_false,if_true,zero_div,
      div_self (g.left u).ne',div_self (g.right u).ne']
    · exact .no
    · exact .yes
  | ask a f ih =>
    rw [P.divide_accept g.left,Q.divide_accept g.right,duration]
    exact simulate (g.step u a) (ih true _) (ih false _)

theorem avg_score (e : Experiment A Bool k) (x y : ℝ) (f g : Test A Bool k → ℝ) :
    e.avg (fun t => score x y (f t) (g t)) = score x y (e.avg f) (e.avg g) := by
  have eq : (fun t => score x y (f t) (g t)) =
      log x • f + log y • (1-f) - (x • g + y • (1-g)) + 1 := by
    ext t; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,Pi.one_apply,smul_eq_mul,score,mix]; ring
  rw [eq]
  simp only [map_add,map_sub,map_smul,e.total,smul_eq_mul]
  unfold score mix; ring

theorem Below.bound (g : P.Below Q h) (hh : 0 < h) (hu : h < 1)
    (e : Experiment A Bool k) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    score x y (P.report e) (Q.report e) ≤ P.expected e * info h := by
  let v := fun t : Test A Bool k => score x y (P.accept t []) (Q.accept t [])
  have le := e.pos (info h • (fun t => P.duration t []) - v) fun t => by
    have b := (g.simulation t []).bound hh hu hx hy
    simp only [law_nil,div_one] at b
    exact sub_nonneg.mpr (b.trans_eq (mul_comm _ _))
  rw [map_sub,map_smul,smul_eq_mul,sub_nonneg,mul_comm] at le
  rwa [report,report,← avg_score,expected]

theorem score_lower {a b ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (ha : 1-ε ≤ a) (hb : b ≤ ε) :
    (1-2*ε)*log ((1-ε)/ε) ≤ score ((1-ε)/ε) (((1-ε)/ε)⁻¹) a b := by
  let r := (1-ε)/ε
  have hr : 1 ≤ r := (one_le_div he).mpr (by linarith)
  have hp : 0 < r := by linarith
  have hl := mul_le_mul_of_nonneg_right ha (log_nonneg hr)
  have hv := mul_le_mul_of_nonneg_right hb (show 0 ≤ r-r⁻¹ by linarith [inv_le_one_of_one_le₀ hr])
  have eq : ε*r + (1-ε)*r⁻¹ = 1 := by
    have ne : 0 < 1-ε := by linarith
    unfold r; field_simp; ring
  unfold score mix; rw [log_inv]; change (1-2*ε)*log r ≤ _
  unfold r at *; linarith only [hl,hv,eq]

/-- Sample lower bound under the first hypothesis. The expected duration
includes every query before the event test stops. -/
theorem Below.sample_lower (g : P.Below Q h) (hh : 0 < h) (hu : h < 1)
    (e : Experiment A Bool k) {ε : ℝ} (he : 0 < ε) (he' : ε ≤ 1/2)
    (ha : 1-ε ≤ P.report e) (hb : Q.report e ≤ ε) :
    (1-2*ε)*log ((1-ε)/ε) ≤ P.expected e * info h := by
  have hr : 0 < (1-ε)/ε := div_pos (by linarith) he
  exact (score_lower he he' ha hb).trans (g.bound hh hu e hr (inv_pos.mpr hr))

/-- Limits of finite truncations allow unbounded stopping. No convergence
rate or fixed deterministic upper limit on the number of queries is used. -/
theorem Below.limit_lower (g : P.Below Q h) (hh : 0 < h) (hu : h < 1)
    (e : ∀ k, Experiment A Bool k) {a b n ε : ℝ}
    (pa : Tendsto (fun k => P.report (e k)) atTop (𝓝 a))
    (pb : Tendsto (fun k => Q.report (e k)) atTop (𝓝 b))
    (pn : Tendsto (fun k => P.expected (e k)) atTop (𝓝 n))
    (he : 0 < ε) (he' : ε ≤ 1/2) (ha : 1-ε ≤ a) (hb : b ≤ ε) :
    (1-2*ε)*log ((1-ε)/ε) ≤ n * info h := by
  have hr : 0 < (1-ε)/ε := div_pos (by linarith) he
  have s {x y : ℝ} : Tendsto (fun k => score x y (P.report (e k)) (Q.report (e k))) atTop
      (𝓝 (score x y a b)) := by
    unfold score mix; exact (((pa.mul_const _).add ((pa.const_sub 1).mul_const _)).sub
      ((pb.mul_const _).add ((pb.const_sub 1).mul_const _))).add_const _
  exact (score_lower he he' ha hb).trans (le_of_tendsto_of_tendsto s (pn.mul_const _)
    (Eventually.of_forall fun k => g.bound hh hu (e k) hr (inv_pos.mpr hr)))

#print axioms Below.simulation
#print axioms Below.sample_lower
#print axioms Below.limit_lower
end Machine
end
end Controlled
