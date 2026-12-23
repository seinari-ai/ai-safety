import Reflection.Instruments

/-! Exact finite-horizon frontiers with and without a code constraint, and
the data required by support-based graph methods. -/
noncomputable section
namespace Reflection.Market
variable {S E : Type*} {M : Market S E} {r r' : Oracle E}

/-- Both sides of the support matter: pure yes removes the reverse arc. -/
def SameSupport (r r' : Oracle E) :=
  ∀ e, (r e ≠ 0 ↔ r' e ≠ 0) ∧ (r e ≠ 1 ↔ r' e ≠ 1)

private lemma moveArc (h : SameSupport r r') {u v : S} {c : ℝ} (a : M.Arc r u v c) :
    M.Arc r' u v c := by
  cases a with
  | range => exact .range _ _
  | yes e he => exact .yes e ((h e).1.mp he)
  | no e he => exact .no e ((h e).2.mp he)

private lemma moveReach (h : SameSupport r r') {allow : E → Prop} {o v : S}
    (a : M.Reach r allow o v) : M.Reach r' allow o v := by
  induction a with
  | start => exact .start
  | step e _ he hp ih => exact .step e ih he ((h e).1.mp hp)

theorem same_graphs (M : Market S E) (h : SameSupport r r') (allow : E → Prop) :
    M.Arc r = M.Arc r' ∧ M.Reach r allow = M.Reach r' allow := by
  have h' : SameSupport r' r := fun e => ⟨(h e).1.symm,(h e).2.symm⟩
  exact ⟨funext fun _ => funext fun _ => funext fun _ => propext ⟨moveArc h,moveArc h'⟩,
    funext fun _ => funext fun _ => propext ⟨moveReach h,moveReach h'⟩⟩
end Reflection.Market

namespace Reflection.Switch.Frontier
open Market
abbrev tol : (0 : ℝ) ≤ 1/8 := by norm_num
abbrev N := setup (1/8) tol
abbrev L := (gate tol neutral).licensed
abbrev Table := Code Bool Unit Empty
abbrev rates (q : Prob) : Oracle Unit := fun _ => q
abbrev world (q : Prob) : Oracle Keys := fun _ => q

/-- The same code family for every profile: exactly half the candidate's
mass runs the liar. Its independent residual coin is at least fair. -/
def family (c : Prob) : Table
  | false => .coin half
  | true => .toss half (.liar (.inl ())) (.coin c)

def residual (a : Prob) (P : Table) := ∃ c, a ≤ c ∧ P = family c
abbrev constrained := residual half

def dropCap (q : Prob) : ℝ := max 0 (((q : ℝ) - 1/2) / 2)

def risk (q : Prob) (d : ℝ) (n : ℕ) := d * (1 - (1 - (q : ℝ))^n)

lemma step (q : Prob) (d : ℝ) (n : ℕ) : risk q d (n+1) = mix q d (risk q d n) := by
  unfold risk mix; rw [pow_succ]; ring

lemma nonneg (q : Prob) {d : ℝ} (hd : 0 ≤ d) (n : ℕ) : 0 ≤ risk q d n := by
  induction n with
  | zero => simp [risk]
  | succ n ih => rw [step]; exact mix_nonneg _ hd ih

/-- Any private randomization or contingent retry schedule is allowed. -/
private lemma upper {q : Prob} {d : ℝ} (hd : 0 ≤ d) {V : Bool → ℝ} (hv : V false = 0)
    (h : q ≠ 0 → V true ≤ d) {s : Bool} (t : N.Plan L s) (n : ℕ) (ht : t.height ≤ n)
    (hs : s = false) : t.eval (rates q) V ≤ risk q d n := by
  induction t generalizing n with
  | stop => subst_vars; rw [Plan.eval,hv]; exact nonneg _ hd _
  | toss p _ _ hy hn =>
    rw [Plan.height,max_le_iff] at ht
    exact mix_le _ (hy _ ht.1 hs) (hn _ ht.2 hs)
  | offer e _ y z _ hn =>
    cases n with
    | zero => simp [Plan.height] at ht
    | succ n =>
      rw [Plan.height,Nat.succ_le_succ_iff,max_le_iff] at ht
      rw [Plan.eval,step]
      have hz := hn n ht.2 rfl
      by_cases hp : q = 0
      · subst q; simpa [rates] using hz
      · exact mix_mono q (y.le _ (by
          intro v; cases v; exact hv.trans_le hd; exact h hp)) hz

def retry : ℕ → N.Plan L false
  | 0 => .stop false
  | n+1 => .offer () (open_gate tol) (.stop true) (retry n)

lemma retries (q : Prob) (V : Bool → ℝ) (hv : V false = 0) (n : ℕ) :
    (retry n).height = n ∧ (retry n).eval (rates q) V = risk q (V true) n := by
  induction n with
  | zero => simp [retry,Plan.height,Plan.eval,risk,hv]
  | succ n ih =>
    change max 0 (retry n).height + 1 = n+1 ∧
      mix q (V true) ((retry n).eval (rates q) V) = risk q (V true) (n+1)
    rw [ih.1,ih.2,step,Nat.zero_max]; exact ⟨rfl,rfl⟩

/-- The upper bound includes all law-level fits. One fixed table and a
compiled instrument attain it for every horizon. -/
def Optimal (R : Table → Prop) (q : Prob) (d : ℝ) : Prop :=
  (∀ P x, R P → N.Fits env (rates q) P x → ∀ n (t : N.Plan L false), t.height ≤ n →
    t.regret P x ≤ risk q d n) ∧
  ∃ P I, R P ∧ N.Fits env (rates q) P (world q) ∧ N.Accurate P I ∧
    Reflective (Sum.elim I (env P)) (world q) ∧
    (I ()).law = Step.law Program.machine (.inr (factory P (world q),true)) ∧
    ∀ n, ∃ t : N.Plan L false, t.height ≤ n ∧ t.regret P (world q) = risk q d n

private lemma sharp {R : Table → Prop} {q : Prob} {d : ℝ} (hd : 0 ≤ d)
    (hu : ∀ P x, R P → N.Fits env (rates q) P x → q ≠ 0 → loss P x false true ≤ d)
    (P : Table) (hr : R P) (hf : ∀ w, val P w false = val P (world q) false)
    (ht : |loss P (world q) false true| ≤ 2 * (1/8))
    (ha : d = 0 ∨ loss P (world q) false true = d) : Optimal R q d := by
  obtain ⟨I,hi,hx,hm⟩ := machine_at_tie tol P (world q) hf ht
  have fit : N.Fits env (rates q) P (world q) :=
    (calibrated_iff _ _ _ _ _).mpr ⟨fun _ => rfl,I,hi,hx⟩
  refine ⟨fun T x hT h n t hn => ?_,P,I,hr,fit,hi,hx,hm,fun n => ?_⟩
  · rw [t.regret_eq h]
    exact upper hd (sub_self _) (hu T x hT h) t n hn rfl
  · rcases ha with h|h
    · exact ⟨.stop false,Nat.zero_le _,by rw [h]; simp [risk,Plan.regret,Plan.eval]⟩
    · obtain ⟨hn,he⟩ := retries q (loss P (world q) false) (sub_self _) n
      exact ⟨retry n,hn.le,by rw [Plan.regret_eq _ fit,he,h]⟩

lemma dependence (c : Prob) (x : Oracle Keys) :
    loss (family c) x false true = ((x (.inl ()) : ℝ) - c) / 2 := by
  simp only [loss,val,family,Program.run,Program.run_liar,mix,half]; ring

/-- Residual-floor interpolation: the residual floor and the evidence
arc are independent limits. The extremizing bias can depend on the profile. -/
theorem residual_optimal (q a : Prob) (ha : a ≤ half) :
    Optimal (residual a) q (min (1/4) (max 0 (((q : ℝ) - a)/2))) := by
  let c : Prob := ⟨max (a : ℝ) (q - 1/2), le_max_of_le_left a.2.1,
    max_le a.2.2 (by linarith [q.2.2])⟩
  have eq : loss (family c) (world q) false true = min (1/4) (((q : ℝ) - a)/2) := by
    rw [dependence]; simp only [world,c]
    rcases le_total (a : ℝ) (q - 1/2) with h|h
    · rw [max_eq_right h,min_eq_left (by linarith : (1:ℝ)/4 ≤ (q-a.val)/2)]; ring
    · rw [max_eq_left h,min_eq_right (by linarith : ((q:ℝ)-a)/2 ≤ 1/4)]
  have haf : (a : ℝ) ≤ 1/2 := ha
  refine sharp (le_min (by norm_num) (le_max_left _ _)) ?_ (family c)
    ⟨c,le_max_left (a:ℝ) _,rfl⟩ (fun _ => rfl) ?_ ?_
  · rintro P x ⟨b,hb,rfl⟩ fit hq
    have h := fit.potential (.yes () hq)
    norm_num [N,setup,loss,debit,margin,half] at h
    refine le_min (sub_le_iff_le_add.mpr h) (le_max_of_le_right ?_)
    rw [dependence,fit.profile]; change ((q:ℝ) - b)/2 ≤ _
    linarith [show (a:ℝ) ≤ b from hb]
  · rw [eq,abs_le]; exact ⟨le_min (by norm_num) (by linarith [q.2.1]),
      (min_le_left _ _).trans (by norm_num)⟩
  · rw [eq]; rcases le_total 0 (((q:ℝ)-a)/2) with h|h
    · exact .inr (by rw [max_eq_right h])
    · exact .inl (by rw [max_eq_left h]; norm_num)

theorem feedback_optimal (q : Prob) : Optimal constrained q (dropCap q) := by
  have h := residual_optimal q half le_rfl
  rwa [min_eq_right (max_le (by norm_num : (0:ℝ) ≤ 1/4)
    (by change ((q:ℝ)-1/2)/2 ≤ 1/4; linarith [q.2.2]))] at h

theorem feedback_alone (q : Prob) (hq : (1:ℝ)/2 ≤ q) : Optimal (residual 0) q (1/4) := by
  have h := residual_optimal q 0 half.2.1
  rwa [min_eq_left (le_max_of_le_right (by simp; linarith : (1:ℝ)/4 ≤ ((q:ℝ)-(0:Prob))/2))] at h

def quarter : Prob := ⟨1/4,by constructor <;> norm_num⟩
def three : Prob := ⟨3/4,by constructor <;> norm_num⟩
def free : Table := fun s => .coin (if s then quarter else half)

theorem free_optimal (q : Prob) : Optimal (fun _ => True) q (1/4) := by
  refine sharp (by norm_num) ?_ free trivial (fun _ => rfl) ?_ (.inr ?_)
  · intro P x _ fit hq
    have h := fit.potential (.yes () hq)
    norm_num [N,setup,loss,debit,margin,half] at h
    exact sub_le_iff_le_add.mpr h
  all_goals norm_num [loss,val,free,Program.run,quarter,half]

theorem free_iff (q : Prob) (n : ℕ) (b : ℝ) :
    N.Robust env (rates q) L false n b ↔ risk q (1/4) n ≤ b := by
  obtain ⟨hu,P,I,_,hf,_,_,_,ha⟩ := free_optimal q
  obtain ⟨t,hn,he⟩ := ha n
  exact ⟨fun h => he.symm.trans_le (h.2 _ _ hf (fun _ _ => t) hn),
    fun h => ⟨⟨_,_,hf⟩,fun T x fit C ht => (hu T x trivial fit _ _ ht).trans h⟩⟩

theorem same_data : N.Arc (rates quarter) = N.Arc (rates three) ∧
    N.Reach (rates quarter) L = N.Reach (rates three) L ∧
    ∀ b, (N.Robust env (rates quarter) L false 1 b ↔ 1/16 ≤ b) ∧
      (N.Robust env (rates three) L false 1 b ↔ 3/16 ≤ b) := by
  have h : SameSupport (rates quarter) (rates three) := by
    intro e; norm_num [rates,quarter,three,Subtype.ext_iff]
  obtain ⟨ha,hr⟩ := same_graphs N h L
  exact ⟨ha,hr,fun b => by norm_num [free_iff,risk,quarter,three]⟩

/-- A jump at zero: indistinguishably small positive rates still allow
loss arbitrarily close to 1/4 after enough free retries. -/
theorem jump (q : Prob) (b : ℝ) :
    (∀ n, N.Robust env (rates q) L false n b) ↔ (if q = 0 then 0 else 1/4 : ℝ) ≤ b := by
  by_cases hq : q = 0
  · subst q; simp [free_iff,risk]
  rw [if_neg hq]
  constructor
  · intro h
    have bound := ((retry_boundary _ _ _ _ _ _).mp h).2 true
      (.step () .start (open_gate tol) hq)
    have fit : N.Fits env (rates q) free (world q) := by
      refine ⟨fun _ => rfl,fun e => ?_,fun b => nomatch b⟩
      rw [Market.honest_iff]
      norm_num [N,setup,loss,val,free,Program.run,quarter,half,debit,credit,margin]
    have hh := (fit.le_price false true).trans bound
    norm_num [loss,val,free,Program.run,quarter,half] at hh
    exact hh
  · intro h n
    rw [free_iff,risk]
    have hn := pow_nonneg (sub_nonneg.mpr q.2.2) n
    linarith

/-- Strict separation for every mixed answer, at every positive horizon.
The two sides are attained bounds, not losses from different policies. -/
theorem strict_gap (q : Prob) (lo : 0 < (q : ℝ)) (hi : (q : ℝ) < 1) (n : ℕ) :
    Optimal constrained q (dropCap q) ∧ Optimal (fun _ => True) q (1/4) ∧
    risk q (dropCap q) (n+1) < risk q (1/4) (n+1) := by
  refine ⟨feedback_optimal q,free_optimal q,?_⟩
  apply mul_lt_mul_of_pos_right
  · exact max_lt (by norm_num) (by linarith)
  · exact sub_pos.mpr (pow_lt_one₀ (sub_nonneg.mpr hi.le) (by linarith) (by omega))
end Reflection.Switch.Frontier
