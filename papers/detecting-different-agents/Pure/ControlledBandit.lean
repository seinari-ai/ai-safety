import Pure.ControlledSamples

/-! Reset queries of binary cells. Charge all alternative worlds at once,
under the same base-world query distribution, including adaptive stopping. -/
namespace Controlled.Bandit
open Coin Real Filter Finset
open scoped Topology
noncomputable section
variable {A I : Type} [Fintype I] {k : ℕ}

def win (p : A → ℝ) : {k : ℕ} → Test A Bool k → ℝ
  | _, .stop b => if b then 1 else 0
  | _, .ask a f => mix (p a) (win p (f true)) (win p (f false))

def time (p : A → ℝ) : {k : ℕ} → Test A Bool k → ℝ
  | _, .stop _ => 0
  | _, .ask a f => 1 + mix (p a) (time p (f true)) (time p (f false))

/-- A test may draw an independent private random tape and choose every
query and the stopping time from previous answers. -/
def report (e : Experiment A Bool k) (p : A → ℝ) := e.avg (win p)
def calls (e : Experiment A Bool k) (p : A → ℝ) := e.avg (time p)

/-- Includes arbitrary-depth truncations of an unbounded test. No bound
on convergence rates, no uniform integrability assumption across worlds. -/
structure Audit (A : Type) where
  depth : ℕ → ℕ
  tree : ∀ j, Experiment A Bool (depth j)
  accept : (A → ℝ) → ℝ
  expected : (A → ℝ) → ℝ

/-- Convergence is needed on promised worlds. Outside the promise a
procedure may continue forever. -/
def Audit.Converges (e : Audit A) (p : A → ℝ) :=
  Tendsto (fun j => report (e.tree j) p) atTop (𝓝 (e.accept p)) ∧
  Tendsto (fun j => calls (e.tree j) p) atTop (𝓝 (e.expected p))

def bounded (e : Experiment A Bool k) : Audit A where
  depth _ := k
  tree _ := e
  accept := report e
  expected := calls e

theorem bounded_converges (e : Experiment A Bool k) (p : A → ℝ) : (bounded e).Converges p :=
  ⟨tendsto_const_nhds,tendsto_const_nhds⟩

variable {p : A → ℝ} {q : I → A → ℝ} {c : ℝ}

private theorem tree_bound (hp : ∀ a, p a ∈ Set.Ioo (0:ℝ) 1)
    (hq : ∀ i a, q i a ∈ Set.Ioo (0:ℝ) 1) (hc : ∀ a, ∑ i, kl (p a) (q i a) ≤ c)
    (t : Test A Bool k) (x y : I → ℝ) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    ∑ i, score (x i) (y i) (win p t) (win (q i) t) ≤ time p t * c := by
  induction t generalizing x y with
  | stop b =>
    rw [time,zero_mul]
    apply sum_nonpos; intro i _
    cases b
    · simpa [win,score,mix] using (show log (y i) - y i + 1 ≤ 0 by linarith [log_le_sub_one_of_pos (hy i)])
    · simpa [win,score,mix] using (show log (x i) - x i + 1 ≤ 0 by linarith [log_le_sub_one_of_pos (hx i)])
  | ask a f ih =>
    have pa := (hp a).1
    have pb := sub_pos.mpr (hp a).2
    have l (i) := div_pos (hq i a).1 pa
    have r (i) := div_pos (sub_pos.mpr (hq i a).2) pb
    have L := ih true _ _ (fun i => mul_pos (l i) (hx i)) (fun i => mul_pos (l i) (hy i))
    have R := ih false _ _ (fun i => mul_pos (r i) (hx i)) (fun i => mul_pos (r i) (hy i))
    simp only [win,time]
    conv_lhs => enter [2,i]; rw [Coin.split (hp a) (hq i a) (hx i) (hy i)]
    simp only [mix,sum_add_distrib,← mul_sum]
    linarith only [hc a,mul_le_mul_of_nonneg_left L pa.le,mul_le_mul_of_nonneg_left R pb.le]

private theorem finite_bound (e : Experiment A Bool k) (hp : ∀ a, p a ∈ Set.Ioo (0:ℝ) 1)
    (hq : ∀ i a, q i a ∈ Set.Ioo (0:ℝ) 1) (hc : ∀ a, ∑ i, kl (p a) (q i a) ≤ c)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∑ i, score x y (report e p) (report e (q i)) ≤ calls e p * c := by
  let g (i : I) := fun t : Test A Bool k => score x y (win p t) (win (q i) t)
  have h := e.pos (c • time p - ∑ i, g i) fun t => by
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,sub_nonneg]
    exact (tree_bound hp hq hc t (fun _ => x) (fun _ => y) (fun _ => hx) (fun _ => hy)).trans_eq (mul_comm _ _)
  rw [map_sub,map_smul,map_sum,sub_nonneg,smul_eq_mul,mul_comm] at h
  simpa only [g,Machine.avg_score,report,calls] using h

/-- Composite change-of-measure inequality. The alternatives may share
arbitrarily many cells; the price is the maximum aggregate one-step KL. -/
theorem simultaneous (e : Audit A) (cp : e.Converges p) (cq : ∀ i, e.Converges (q i))
    (hp : ∀ a, p a ∈ Set.Ioo (0:ℝ) 1)
    (hq : ∀ i a, q i a ∈ Set.Ioo (0:ℝ) 1) (hc : ∀ a, ∑ i, kl (p a) (q i a) ≤ c)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    ∑ i, score x y (e.accept p) (e.accept (q i)) ≤ e.expected p * c := by
  have conv (i : I) : Tendsto (fun j => score x y (report (e.tree j) p) (report (e.tree j) (q i)))
      atTop (𝓝 (score x y (e.accept p) (e.accept (q i)))) := by
    have pa := cp.1
    have pb := (cq i).1
    unfold score mix; exact (((pa.mul_const _).add ((pa.const_sub 1).mul_const _)).sub
      ((pb.mul_const _).add ((pb.const_sub 1).mul_const _))).add_const _
  exact le_of_tendsto_of_tendsto (tendsto_finsetSum _ fun i _ => conv i) (cp.2.mul_const c)
    (Eventually.of_forall fun j => finite_bound (e.tree j) hp hq hc hx hy)

def confidence (δ : ℝ) := (1-2*δ)*log ((1-δ)/δ)

theorem lower (e : Audit A) (cp : e.Converges p) (cq : ∀ i, e.Converges (q i))
    (hp : ∀ a, p a ∈ Set.Ioo (0:ℝ) 1)
    (hq : ∀ i a, q i a ∈ Set.Ioo (0:ℝ) 1) (hc : ∀ a, ∑ i, kl (p a) (q i a) ≤ c)
    {δ : ℝ} (hd : 0 < δ) (hu : δ ≤ 1/2)
    (risk : (1-δ ≤ e.accept p ∧ ∀ i, e.accept (q i) ≤ δ) ∨
      (e.accept p ≤ δ ∧ ∀ i, 1-δ ≤ e.accept (q i))) :
    Fintype.card I * confidence δ ≤ e.expected p * c := by
  have h : 0 < (1-δ)/δ := div_pos (by linarith) hd
  rw [show (Fintype.card I : ℝ) * confidence δ = ∑ _ : I, confidence δ by simp]
  rcases risk with ⟨a,b⟩ | ⟨a,b⟩
  · exact (sum_le_sum fun i _ => Machine.score_lower hd hu a (b i)).trans (simultaneous e cp cq hp hq hc h (inv_pos.mpr h))
  refine le_trans ?_ (simultaneous e cp cq hp hq hc (inv_pos.mpr h) h)
  apply sum_le_sum; intro i _
  have v := Machine.score_lower (a := 1-e.accept p) (b := 1-e.accept (q i)) hd hu (by linarith) (by linarith [b i])
  unfold score mix at *; unfold confidence; linarith only [v]

#print axioms lower
end
end Controlled.Bandit
