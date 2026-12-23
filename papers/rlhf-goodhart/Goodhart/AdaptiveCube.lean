import Goodhart.Uniform

/-! Active oversight over the full prompt cube. Each paid query selects a prompt and asks
for a comparison between its distinct alternatives. The next prompt may depend on all answers.
A random relabelling converts any Bayes solution into a minimax equalizer. -/

noncomputable section
namespace Goodhart.Cube
open Finset Function
variable {I : Type} [Fintype I]

def flip (s θ : I → Bool) (i : I) := θ i ^^ s i

omit [Fintype I] in
lemma perm (θ : I → Bool) : Involutive (fun s => flip s θ) := by
  intro s; funext i; simp [flip]

def Invariant (M : Menu (I → Bool)) : Prop :=
  ∀ s x, x ∈ M.carrier → x ∘ flip s ∈ M.carrier

variable [DecidableEq I]
lemma Invariant.equalize {M : Menu (I → Bool)} (h : Invariant M) {x} (hx : x ∈ M.carrier) :
    (fun _ => dot (uniform (I → Bool)) x) ∈ M.carrier := by
  have hw := uniform_prob (I → Bool)
  have ha := M.convex.sum_mem (fun i _ => hw.1 i) hw.2 (fun s _ => h s x hx)
  convert ha using 1
  funext θ
  simp only [dot, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Function.comp_apply, uniform, ← mul_sum]
  exact congrArg (_ * ·) (Equiv.sum_comp ((perm θ).toPerm _) x).symm

theorem Invariant.exact {M : Menu (I → Bool)} (h : Invariant M) :
    M.Exact (M.value (uniform (I → Bool))) := by
  refine ⟨⟨_, h.equalize (M.best_mem _),fun _ => le_rfl⟩, fun x hx => ?_⟩
  obtain ⟨θ,hθ⟩ := exists_le_dot (uniform_prob _) x
  exact ⟨θ,hθ.trans (M.le_value _ hx)⟩

omit [DecidableEq I] in
lemma tasks_inv (μ : I → ℝ) (F : I → Menu Bool) (hf : ∀ i, Fair (F i)) :
    Invariant (Survey.tasks μ F) := by
  rintro s _ ⟨g,hg,rfl⟩
  refine ⟨fun i b => g i (b ^^ s i), fun i => ?_, rfl⟩
  change (fun b => g i (b ^^ s i)) ∈ (F i).carrier
  cases h : s i
  · simpa using hg i
  · simp only [Bool.xor_true]; exact hf i _ (hg i)

def ask (σ : I → Rate) (i : I) : Channel (I → Bool) Bool where
  law θ y := if y = θ i then 1-(σ i).val else (σ i).val
  prob := by
    intro θ
    refine ⟨fun _ => by dsimp; split; exact sub_nonneg.mpr (σ i).property.2; exact (σ i).property.1, ?_⟩
    cases h : θ i <;> simp

omit [Fintype I] [DecidableEq I] in
lemma ask_inv {M : Menu (I → Bool)} (h : Invariant M) (σ : I → Rate) (i : I) :
    Invariant ((ask σ i).observe M) := by
  rintro s _ ⟨f,hf,rfl⟩
  refine ⟨fun y => f (y ^^ s i) ∘ flip s, fun y => h s _ (hf _), ?_⟩
  funext θ
  simp only [Channel.run, comp_apply, Fintype.sum_bool, ask]
  have e : flip s θ i = (θ i ^^ s i) := rfl
  rw [e]; cases θ i <;> cases s i <;> simp [add_comm]

variable [Nonempty I]

omit [DecidableEq I] in
lemma active_inv {M : Menu (I → Bool)} (h : Invariant M) (σ : I → Rate) (n : ℕ) :
    Invariant (active (ask σ) M n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [active]
    rintro s _ ⟨⟨p,f⟩,⟨hp,hf⟩,rfl⟩
    exact ⟨(p, fun i => f i ∘ flip s), ⟨hp, fun i => ask_inv ih σ i s _ (hf i)⟩, rfl⟩

/-- The prior optimization disappears even with adaptive prompt choice. -/
theorem adaptive (μ : I → ℝ) (F : I → Menu Bool) (hf : ∀ i, Fair (F i)) (σ : I → Rate) (n : ℕ) :
    (active (ask σ) (Survey.tasks μ F) n).Exact
      (bellman (ask σ) (Survey.tasks μ F) n (uniform (I → Bool))) := by
  rw [← active_value]; exact (active_inv (tasks_inv μ F hf) σ n).exact

variable (M : Menu (I → Bool)) (D : Survey I)

def blank := ∑ i, D.freq i * (1-(D.cover i).val)

omit [DecidableEq I] [Nonempty I] in
lemma blank_nonneg : 0 ≤ blank D :=
  sum_nonneg fun i _ => mul_nonneg (D.prob.1 i) (sub_nonneg.mpr (D.cover i).property.2)

omit [DecidableEq I] [Nonempty I] in
lemma visible : 1-blank D = ∑ i, D.freq i * (D.cover i).val := by
  simp only [blank, mul_sub, mul_one, sum_sub_distrib, D.prob.2, sub_sub_cancel]

omit [DecidableEq I] [Nonempty I] in
lemma blank_le : blank D ≤ 1 := sub_nonneg.mp (by rw [visible]; exact sum_nonneg fun i _ => mul_nonneg (D.prob.1 i) (D.cover i).property.1)

omit [Nonempty I] in
/-- One passive trial is either blank or a paid response to a randomly selected query. -/
lemma decompose (w : (I → Bool) → ℝ) :
    (D.data.observe M).value w = blank D * M.value w +
      ∑ i, D.freq i * (D.cover i).val * ((ask D.noise i).observe M).value w := by
  rw [Channel.observe_value, Fintype.sum_prod_type, blank, sum_mul, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  have h₀ : D.data.update w (i,none) = fun θ => D.freq i * (1-(D.cover i).val) * w θ := by
    funext θ; simp only [Channel.update,Survey.data, Survey.localTest, signal,tri]; ring
  have he (y) : D.data.update w (i,some y) = fun θ =>
      D.freq i * (D.cover i).val * (ask D.noise i).update w y θ := by
    funext θ
    simp only [Channel.update,Survey.data, Survey.localTest, signal, tri, ask]
    cases y <;> cases θ i <;> simp <;> ring
  rw [Fintype.sum_option,h₀,Menu.value_scale _ _ (mul_nonneg (D.prob.1 i) (sub_nonneg.mpr (D.cover i).property.2)),
    Channel.observe_value, mul_sum]
  simp only [he, Menu.value_scale _ _ (mul_nonneg (D.prob.1 i) (D.cover i).property.1)]

lemma increases (σ : I → Rate) (w : (I → Bool) → ℝ) :
    Monotone (fun n => (active (ask σ) M n).value w) := by
  apply monotone_nat_of_le_succ
  intro n
  apply Menu.more
  intro x hx
  rw [active]
  exact Menu.into_mix _ (Classical.arbitrary I) ⟨fun _ => x, fun _ => hx, Channel.run_const _ _⟩

/-- Simulate any passive query in the active experiment and keep the lost term for a history
consisting entirely of erasures. The guarantee holds at arbitrary (also unnormalized) priors. -/
theorem offline_bound (n : ℕ) (w : (I → Bool) → ℝ) :
    (D.data.passive M n).value w ≤ blank D ^ n * M.value w +
      (1-blank D ^ n) * (active (ask D.noise) M n).value w := by
  induction n generalizing w with
  | zero => simp [Channel.passive]
  | succ n ih =>
    let A := fun n => active (ask D.noise) M n
    have ih' (v) : (D.data.passive M n).value v ≤ (A n).value v := by
      have he : M.value v ≤ (A n).value v := increases M D.noise v (Nat.zero_le n)
      linarith [ih v,mul_le_mul_of_nonneg_left he (pow_nonneg (blank_nonneg D) n)]
    have hb (i) : ((ask D.noise i).observe (D.data.passive M n)).value w ≤ (A (n+1)).value w := by
      apply le_trans _ (Menu.more ((ask D.noise i).observe (A n)) (A (n+1))
        (fun _ h => Menu.into_mix _ i h) w)
      rw [Channel.observe_value,Channel.observe_value]
      exact sum_le_sum fun _ _ => ih' _
    rw [Channel.passive, decompose]
    have h₁ : (D.data.passive M n).value w ≤ blank D ^ n * M.value w +
        (1-blank D ^ n) * (A (n+1)).value w :=
      (ih w).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (increases M D.noise w (Nat.le_succ n)) (sub_nonneg.mpr (pow_le_one₀ (blank_nonneg D) (blank_le D)))))
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left h₁ (blank_nonneg D)) (sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_left (hb i) (mul_nonneg (D.prob.1 i) (D.cover i).property.1)))
    rw [← sum_mul, ← visible, pow_succ]
    unfold A; exact le_of_eq (by ring)

/-- Exact criterion: if blanks have positive probability, any adaptive advantage over the
blind decision already implies strict advantage over the whole passive experiment. -/
theorem outperforms_iff (h : 0 < blank D) (n : ℕ) (w : (I → Bool) → ℝ) :
    (D.data.passive M n).value w < (active (ask D.noise) M n).value w ↔
    M.value w < (active (ask D.noise) M n).value w := by
  constructor
  · intro hl
    apply lt_of_le_of_lt _ hl
    apply Menu.more
    intro x hx
    clear hl
    induction n with
    | zero => exact hx
    | succ n ih => exact ⟨fun _ => x,fun _ => ih,Channel.run_const _ _⟩
  · intro he
    linarith [offline_bound M D n w,mul_pos (pow_pos h n) (sub_pos.mpr he)]

end Goodhart.Cube
