import Pure.UniversalPrior.LimitArithmetic

/-! Any uniformly lower-computable stochastic binary kernel on prefixes
gives computable cylinder masses, including unreachable histories. -/
namespace UniversalPrior
open Primrec Filter
open scoped Topology
namespace PrefixKernel
private abbrev Q := ℕ × ℕ
private abbrev Row := Word × Bool
private abbrev Acc := Word × Q × Q
private def update (a : Row × ℕ → Q) (n : ℕ) (s : Acc) (b : Bool) : Acc :=
  let p := a ((s.1,b),n)
  (s.1++[b],qmul p s.2.1,qadd (a ((s.1,!b),n)) (qmul p s.2.2))
private def run (a : Row × ℕ → Q) (n : ℕ) (x : Word) :=
  x.foldl (update a n) ([],(1,0),(0,0))

private theorem run_word (a n x) : (run a n x).1 = x := by
  induction x using List.reverseRecOn with
  | nil => rfl
  | append_singleton x b ih =>
    unfold run at ih
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil,update,ih]

private theorem prim_run {a : Row × ℕ → Q} (ha : Primrec a) :
    Primrec (fun z : Word × ℕ => run a z.2 z.1) := by
  let Z := (Word × ℕ) × Acc × Bool
  have hw : Primrec (fun z : Z => z.2.1.1) := fst.comp (fst.comp snd)
  have hb : Primrec (fun z : Z => z.2.2) := snd.comp snd
  have hn : Primrec (fun z : Z => z.1.2) := snd.comp fst
  have hp := ha.comp ((hw.pair hb).pair hn)
  have hq := ha.comp ((hw.pair (Primrec.not.comp hb)).pair hn)
  have ht : Primrec (fun z : Z => z.2.1.2) := snd.comp (fst.comp snd)
  exact list_foldl (h := fun (z : Word × ℕ) (p : Acc × Bool) => update a z.2 p.1 p.2)
    fst (const ([],(1,0),(0,0))) ((list_append.comp hw (list_cons.comp hb (const []))).pair
      ((prim_qmul.comp hp (fst.comp ht)).pair (prim_qadd.comp hq (prim_qmul.comp hp (snd.comp ht)))))

theorem source {μ : Word → ℝ} {p : Word → Bool → ℝ} (root : μ [] = 1)
    (step : ∀ x b, μ (x++[b]) = p x b * μ x) (rows : ∀ x, p x false + p x true = 1)
    (lower : Lower (fun z : Word × Bool => p z.1 z.2)) : Source μ := by
  obtain ⟨a,ha,ht⟩ := Oracle.lower_sequence lower
  have nn (x b) : 0 ≤ p x b := (val_nonneg _).trans ((ht (x,b)).1 0)
  have comp (x b) : 1 - p x b * μ x = p x (!b) + p x b * (1-μ x) := by
    cases b <;> simp only [Bool.not_false,Bool.not_true] <;> linarith [rows x]
  have approx (x : Word) : (∀ n, val (run a n x).2.1 ≤ μ x ∧ val (run a n x).2.2 ≤ 1-μ x) ∧
      Tendsto (fun n => val (run a n x).2.1) atTop (𝓝 (μ x)) ∧
      Tendsto (fun n => val (run a n x).2.2) atTop (𝓝 (1-μ x)) := by
    induction x using List.reverseRecOn with
    | nil => simp [run,val,root]
    | append_singleton x b ih =>
      have e (n) : run a n (x++[b]) = update a n (run a n x) b := by simp [run,List.foldl_append]
      simp only [e,update,run_word,val_qadd,val_qmul,step,comp]
      have low := ht (x,b)
      have high := ht (x,!b)
      refine ⟨fun n => ?_,low.2.mul ih.2.1,high.2.add (low.2.mul ih.2.2)⟩
      exact ⟨mul_le_mul (low.1 n) (ih.1 n).1 (val_nonneg _) (nn x b),
        add_le_add (high.1 n) (mul_le_mul (low.1 n) (ih.1 n).2 (val_nonneg _) (nn x b))⟩
  have hr := snd.comp (prim_run ha)
  refine ⟨fun x => (val_nonneg _).trans ((approx x).1 0).1,root,fun x => ?_,
    ⟨_,fst.comp hr,fun x n => ((approx x).1 n).1,fun x q h => ((approx x).2.1.eventually_const_lt h).exists⟩,
    ⟨_,snd.comp hr,fun x n => ((approx x).1 n).2,fun x q h => ((approx x).2.2.eventually_const_lt h).exists⟩⟩
  rw [step,step,← add_mul,rows,one_mul]
end PrefixKernel
end UniversalPrior
