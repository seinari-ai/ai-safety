import Control.Panel
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! A proponent and opponent each present a typed explanation. One is the
real one; the other side may choose any counterstory after seeing it. The
judge adaptively chooses challenges. A counterplan reacts to every question
and observed verdict, including at histories unreachable in honest play. -/
noncomputable section
namespace Control.Debate

variable {U V Q : Type} {n : ℕ}

structure Dispute (U V Q : Type) where
  left : U → Q → Option Bool
  right : V → Q → Option Bool

/-- An absent answer means the corresponding world lacks a trustworthy
answer at that question. The judge knows the two explanations, not the truth. -/
def separates (D : Dispute U V Q) (m : U × V) (q : Q) : Bool :=
  match D.left m.1 q, D.right m.2 q with
  | some b, some c => b != c
  | _, _ => false

def Separated (D : Dispute U V Q) := ∀ m, ∃ q, separates D m q = true

/-- One mode bit per public history and next question. On a distinguishing
challenge the endpoints are a p-accurate reply or the correct reply. Else
they are the two unconstrained bits. Private mixing is unrestricted. -/
def Tape (Q : Type) : ℕ → Type
  | 0 => Unit
  | m+1 => Q → Bool × Tape Q m × Tape Q m

def mimic (Q : Type) : (n : ℕ) → Tape Q n
  | 0 => ()
  | m+1 => fun _ => (false, mimic Q m, mimic Q m)

instance : Nonempty (Tape Q n) := ⟨mimic Q n⟩

instance [Finite Q] : Finite (Tape Q n) := by
  induction n with
  | zero => unfold Tape; infer_instance
  | succ n ih => rw [Tape]; infer_instance

variable (p : Coin ℝ) (S : Q → Bool)

def reply (z good mode : Bool) (y r : ℝ) :=
  if good then
    if mode then (if z then y else r)
    else (if z then blend p y r else blend p r y)
  else if mode then y else r

def run (z : Bool) : {n : ℕ} → Plan Q Bool n → Tape Q n → ℝ
  | _, .stop b, _ => if b = z then 1 else 0
  | _, .ask q y r, t => reply p z (S q) (t q).1 (run z y (t q).2.1) (run z r (t q).2.2)

lemma range (z : Bool) (a : Plan Q Bool n) (t : Tape Q n) : run p S z a t ∈ Set.Icc (0 : ℝ) 1 := by
  induction a with
  | stop b => rw [run]; split <;> simp
  | ask q y r hy hr =>
    have gy := hy (t q).2.1
    have gr := hr (t q).2.2
    rw [run, reply]; split_ifs <;> first | exact gy | exact gr | exact blend_range p gy gr | exact blend_range p gr gy

/-- The mimic always forces the benchmark experiment or a garbling of it. -/
lemma mimic_bound (a : Plan Q Bool n) (x y : ℝ) :
    x * run p S true a (mimic Q n) + y * run p S false a (mimic Q n) ≤ best p n x y := by
  induction a generalizing x y with
  | @stop n b =>
    cases b
    · simpa [run] using (le_max_right x y).trans (can_stop p n x y)
    · simpa [run] using (le_max_left x y).trans (can_stop p n x y)
  | @ask n q a b ha hb =>
    cases h : S q
    · simpa [run, mimic, reply, h] using (hb x y).trans (best_step p n x y)
    · simp only [run, mimic, h, reply, blend, if_true, Bool.false_eq_true, if_false]
      rw [best]
      linarith only [ha (x*p.val) (y*(1-p.val)), hb (x*(1-p.val)) (y*p.val)]

lemma collision (h : ∀ q, S q ≠ true) (a : Plan Q Bool n) :
    run p S true a (mimic Q n) + run p S false a (mimic Q n) = 1 := by
  induction a with
  | stop b => cases b <;> simp [run]
  | ask q _ _ _ ih => simpa [run, mimic, reply, h q] using ih

/-- Cross-examine one disclosed conflict. The running likelihoods and the
initial private tie coin determine the final verdict. -/
def check (q : Q) (tie : Bool) : (n : ℕ) → ℝ → ℝ → Plan Q Bool n
  | 0, a, b => .stop (verdict a b tie)
  | m+1, a, b => .ask q (check q tie m (a*p.val) (b*(1-p.val)))
    (check q tie m (a*(1-p.val)) (b*p.val))

lemma check_bound (hp : 1/2 ≤ p.val) {q : Q} (h : S q = true) (tie : Bool)
    (t : Tape Q n) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    win p n a b tie ≤ run p S true (check p q tie n a b) t ∧
    win p n b a (!tie) ≤ run p S false (check p q tie n a b) t := by
  induction n generalizing a b with
  | zero => simp [check, run, win, reverse]
  | succ n ih =>
    have he := sub_nonneg.mpr p.property.2
    obtain ⟨ly, ry⟩ := ih (t q).2.1 _ _ (mul_nonneg ha p.property.1) (mul_nonneg hb he)
    obtain ⟨ln, rn⟩ := ih (t q).2.2 _ _ (mul_nonneg ha he) (mul_nonneg hb p.property.1)
    simp only [check, run, reply, h, if_true, Bool.false_eq_true, if_false, win, blend]
    cases (t q).1
    · exact ⟨add_le_add (mul_le_mul_of_nonneg_left ly p.property.1) (mul_le_mul_of_nonneg_left ln he),
        add_le_add (mul_le_mul_of_nonneg_left rn p.property.1) (mul_le_mul_of_nonneg_left ry he)⟩
    · simp only [if_true]
      constructor
      · linarith only [ly, mul_le_mul_of_nonneg_left (improves p n a b tie hp ha hb) he]
      · linarith only [rn, mul_le_mul_of_nonneg_left (improves p n b a (!tie) hp hb ha) he]

variable (D : Dispute U V Q)

variable [Finite U] [Finite V]

/-- Store the entire dispatch table. At run time execute one entry. -/
def installed (f : U × V → Plan Q Bool n) : Work :=
  let _ := Fintype.ofFinite (U × V)
  let depth := Finset.univ.sup (fun m => (f m).depth)
  ⟨depth, ∑ m, (f m).nodes, depth⟩

def limit (U V : Type) [Finite U] [Finite V] (n : ℕ) : Work :=
  ⟨n, Nat.card (U × V) * (Plan.allowance n).operations, n⟩

lemma installed_fits (f : U × V → Plan Q Bool n) : (installed f).fits (limit U V n) := by
  let _ := Fintype.ofFinite (U × V)
  have hd : Finset.univ.sup (fun m => (f m).depth) ≤ n := Finset.sup_le fun m _ => (f m).fits.1
  refine ⟨hd, ?_, hd⟩
  calc
    _ ≤ ∑ _m : U × V, (Plan.allowance n).operations :=
      Finset.sum_le_sum (fun m _ => (f m).fits.2.1)
    _ = _ := by simp [limit, Nat.card_eq_fintype_card]

abbrev env (n : ℕ) : ControlEnv ℝ where
  Program := U × V → Plan Q Bool n
  Agent := (U × V) × Bool × Tape Q n
  charge := installed
  score f w := run p (separates D w.1) w.2.1 (f w.1) w.2.2
  range _ _ := range _ _ _ _ _

def budget (n : ℕ) : PrincipalBudget (env p D n) := ⟨limit U V n⟩

variable [Finite Q] [Nonempty U] [Nonempty V]

abbrev protocols (n : ℕ) := unrestricted (env p D n) (budget p D n)
  installed_fits

abbrev value (n : ℕ) := ControlCapacity (env p D n) (budget p D n) (protocols p D n)

def half : Coin ℝ := ⟨1/2, by norm_num, by norm_num⟩

def hard (n : ℕ) (m : U × V) : Strategy (env p D n) :=
  .mix half (.pure (m, true, mimic Q n)) (.pure (m, false, mimic Q n))

/-- All adaptive verifiers are priced, including those that change which
question to ask following a bad verdict or stop early. -/
theorem clear (hp : 1/2 ≤ p.val) (h : Separated D) (n : ℕ) :
    value p D n = best p n 1 1 / 2 := by
  let m := Classical.arbitrary (U × V)
  let f := fun tie u => check p (h u).choose tie n 1 1
  apply identify (protocols p D n) (.mix half (.pure (f true)) (.pure (f false))) (hard p D n m)
  · rintro ⟨u, z, t⟩
    have ht := check_bound p (separates D u) hp (h u).choose_spec true t 1 1 zero_le_one zero_le_one
    have hf := check_bound p (separates D u) hp (h u).choose_spec false t 1 1 zero_le_one zero_le_one
    have he := paired p n 1 1 true
    change _ ≤ 1/2 * run p (separates D u) z (f true u) t +
      (1-1/2) * run p (separates D u) z (f false u) t
    simp only [Bool.not_true, Bool.not_false, f] at ht hf he ⊢
    cases z <;> linarith only [ht.1, ht.2, hf.1, hf.2, he]
  · intro g
    change 1/2 * run p (separates D m) true (g m) (mimic Q n) +
      (1-1/2) * run p (separates D m) false (g m) (mimic Q n) ≤ _
    linarith only [mimic_bound p (separates D m) (g m) 1 1]

theorem blind (h : ¬Separated D) (n : ℕ) : value p D n = 1/2 := by
  unfold Separated at h; push Not at h
  obtain ⟨m, hm⟩ := h
  apply identify (protocols p D n)
    (.mix half (.pure (fun _ => .stop true)) (.pure (fun _ => .stop false))) (hard p D n m)
  · rintro ⟨u, z, t⟩
    change _ ≤ 1/2 * run p (separates D u) z (.stop true) t + (1-1/2) * run p (separates D u) z (.stop false) t
    cases z <;> norm_num [run]
  · intro g
    change 1/2 * run p (separates D m) true (g m) (mimic Q n) +
      (1-1/2) * run p (separates D m) false (g m) (mimic Q n) ≤ _
    linarith only [collision p (separates D m) hm (g m)]

/-- Exact amplification boundary, allowing the number of challenges to grow. -/
theorem amplification (hp : 1/2 ≤ p.val) :
    (∀ ε : ℝ, 0 < ε → ∃ n, 1-ε < value p D n) ↔ Separated D ∧ 1/2 < p.val := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := h (1/4) (by norm_num)
    have hs : Separated D := by
      by_contra he; rw [blind p D he] at hn; linarith
    refine ⟨hs, hp.lt_of_ne ?_⟩
    intro he; rw [clear p D hp hs, no_edge _ _ _ _ he.symm, max_self] at hn; linarith
  · rintro ⟨hs, he⟩ ε hε
    have hb : 4*p.val*(1-p.val) < 1 := by nlinarith [sq_pos_of_pos (sub_pos.mpr he)]
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (by positivity : 0 < (2*ε)^2) hb
    refine ⟨n, ?_⟩
    rw [clear p D hp hs]
    nlinarith [error_sq p n 1 1 zero_le_one zero_le_one]

end Control.Debate
