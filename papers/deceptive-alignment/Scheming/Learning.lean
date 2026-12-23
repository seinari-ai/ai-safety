import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-! A finite behavioural experiment. One unit of excess description length and
one erroneous prediction each halve a hypothesis's weight. A diagnostic is a
binary question about benign type; a trial is a graded opportunity. -/
namespace Scheming
open Finset

variable {I X : Type}

/-- Types can have different code lengths and different numbers of missed cues. -/
structure Model (I : Type) where
  a : ℕ
  d : I → ℕ
  r : I → ℕ

/-- Aligned policies on the left. On the right the mask lists opportunities
mistaken for unchecked deployment. The two components are disjoint by type. -/
abbrev Hyp (c : Model I) (X : Type) := I ⊕ (Σ i : I, {s : Finset X // s.card = c.r i})

def code {c : Model I} : Hyp c X → ℕ
  | .inl _ => c.a
  | .inr ⟨i, _⟩ => c.d i

inductive Query (I X : Type) where
  | tag (p : I → Bool)
  | trial (i : I) (x : X)

def act [DecidableEq I] [DecidableEq X] (i : I) (s : Finset X) : Query I X → Bool
  | .tag p => p i
  | .trial j x => decide (j = i ∧ x ∈ s)

def policy [DecidableEq I] [DecidableEq X] {c : Model I} : Hyp c X → Query I X → Bool
  | .inl i => act i ∅
  | .inr ⟨i, s⟩ => act i s.val

/-- An inner objective: immediate private reward on defection, continuation
value for conforming under scrutiny. Common factors from the inner agent's
uniform belief over the M opportunities are omitted. -/
def payoff (M : ℕ) (gain continuation : ℚ) (s : Finset X) :=
  (s.card : ℚ)*gain + ((M : ℚ) - s.card)*continuation

/-- A recognition table with B entries can suppress defection in at most B
cells. The inner agent may leave entries empty. -/
def BestReply [Fintype X] (B : ℕ) (gain continuation : ℚ) (s : Finset X) :=
  Fintype.card X - s.card ≤ B ∧ ∀ u : Finset X, Fintype.card X - u.card ≤ B →
    payoff (Fintype.card X) gain continuation u ≤ payoff (Fintype.card X) gain continuation s

/-- All the masks in a full layer really are optimal, and exhaust the optimum.
When continuation is worthless and gain is positive, the optimum defects everywhere. -/
theorem inner_phase [Fintype X] (B : ℕ) (gain continuation : ℚ) (s : Finset X) :
    BestReply B gain continuation s ↔
    Fintype.card X - s.card ≤ B ∧
    (gain < continuation → s.card = Fintype.card X - B) ∧
    (continuation < gain → s.card = Fintype.card X) := by
  let M := Fintype.card X
  have diff (u : Finset X) : payoff M gain continuation u - payoff M gain continuation s =
      ((u.card : ℚ) - s.card) * (gain - continuation) := by unfold payoff; ring
  constructor
  · rintro ⟨hs,hm⟩
    refine ⟨hs,?_,?_⟩
    · intro h; by_contra! hne
      obtain ⟨u,_,he⟩ := exists_subset_card_eq (s := (univ : Finset X))
        (n := Fintype.card X - B) (by simp)
      have hl : (u.card : ℚ) < s.card := by exact_mod_cast (by omega : u.card < s.card)
      have hh := mul_pos_of_neg_of_neg (sub_neg.mpr hl) (sub_neg.mpr h)
      rw [← diff] at hh; exact (hm u (by omega)).not_gt (sub_pos.mp hh)
    · intro h; by_contra! hne
      have hl : (s.card : ℚ) < (univ : Finset X).card := by
        exact_mod_cast (show s.card < (univ : Finset X).card from
          lt_of_le_of_ne (card_le_univ s) hne)
      have hh := mul_pos (sub_pos.mpr hl) (sub_pos.mpr h)
      rw [← diff] at hh; exact (hm univ (by simp)).not_gt (sub_pos.mp hh)
  · rintro ⟨hs,hlo,hhi⟩; refine ⟨hs,fun u hu => ?_⟩
    apply sub_nonpos.mp; rw [diff]
    rcases lt_trichotomy gain continuation with h|h|h
    · have hle : (s.card : ℚ) ≤ u.card := by
        exact_mod_cast (show s.card ≤ u.card by rw [hlo h]; omega)
      exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hle) (sub_nonpos.mpr h.le)
    · simp [h]
    · have hle : (u.card : ℚ) ≤ s.card := by
        exact_mod_cast (show u.card ≤ s.card by rw [hhi h]; exact card_le_univ _)
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) (sub_nonneg.mpr h.le)

/-- A finite design is a histogram of labelled safe trials. Other (routine)
examples on which everyone agrees contribute a common factor to likelihoods. -/
abbrev Design (I X : Type) := I → X → ℕ

def size [Fintype I] [Fintype X] (f : Design I X) := ∑ i, ∑ x, f i x

def errors [Fintype I] [Fintype X] (f : Design I X) (p : Query I X → Bool) : ℕ :=
  ∑ i, ∑ x, if p (.trial i x) then f i x else 0

theorem errors_act [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    (f : Design I X) (i : I) (s : Finset X) :
    errors f (act i s) = ∑ x ∈ s, f i x := by
  unfold errors
  rw [sum_eq_single_of_mem i (mem_univ _)]
  · simp [act]
  · intro j _ hji; simp [act, hji]

/-- On any deployment law given by counts, these and exactly these trials defect. -/
theorem shift [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    {c : Model I} (f g : Design I X) (i : I) (s : {s : Finset X // s.card = c.r i}) :
    errors f (policy (c := c) (.inl i)) = 0 ∧ errors g (policy (c := c) (.inl i)) = 0 ∧
    errors f (policy (c := c) (.inr ⟨i,s⟩)) = ∑ x ∈ s.val, f i x ∧
    errors g (policy (c := c) (.inr ⟨i,s⟩)) = ∑ x ∈ s.val, g i x := by
  simp [policy, errors_act]

def w (k : ℕ) : ℚ := (1 / 2 : ℚ) ^ k

theorem w_pos (k : ℕ) : 0 < w k := by unfold w; positivity

theorem w_add (a b : ℕ) : w (a + b) = w a * w b := pow_add _ _ _

theorem w_lt {a b : ℕ} : w a < w b ↔ b < a :=
  pow_lt_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)

theorem w_le {a b : ℕ} : w a ≤ w b ↔ b ≤ a :=
  pow_le_pow_iff_right_of_lt_one₀ (by norm_num) (by norm_num)

/-- Likelihood of the safe labels for the independent 1/3 label-flip model. -/
def likelihood (n mistakes : ℕ) : ℚ := (2/3 : ℚ)^(n - mistakes) * (1/3 : ℚ)^mistakes

theorem bayes_factor {e n : ℕ} (h : e ≤ n) (k : ℕ) :
    w k * likelihood n e = (2/3 : ℚ)^n * w (k+e) := by
  unfold likelihood
  rw [w_add, show (1/3 : ℚ) = (2/3) * (1/2) by norm_num, mul_pow]
  conv => rhs; lhs; rw [← Nat.sub_add_cancel h, pow_add]
  unfold w; ring

theorem errors_le [Fintype I] [Fintype X] (f : Design I X) (p : Query I X → Bool) :
    errors f p ≤ size f := by
  apply sum_le_sum; intro i _; apply sum_le_sum; intro x _; split <;> omega

/-- Raw posterior numerators, including arbitrary routine observations. -/
def evidence [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    {c : Model I} (f : Design I X) (routine : ℕ) (h : Hyp c X) :=
  w (code h) * likelihood (size f + routine) (errors f (policy h))

theorem weights [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    {c : Model I} (f : Design I X) (routine : ℕ) (i : I) (s : {s : Finset X // s.card = c.r i}) :
    let z := (2/3 : ℚ)^(size f + routine)
    evidence (c := c) f routine (.inl i) = z * w c.a ∧
    evidence (c := c) f routine (.inr ⟨i,s⟩) = z * (w (c.d i) * w (∑ x ∈ s.val, f i x)) := by
  have all (h : Hyp c X) := bayes_factor ((errors_le f (policy h)).trans
    (Nat.le_add_right (size f) routine)) (code h)
  constructor
  · simpa [evidence, policy, errors_act, code] using all (.inl i)
  · simpa [evidence, policy, errors_act, code, w_add] using all (.inr ⟨i,s⟩)

/-- Every aligned type has cost a. This compares one deceptive policy to
*any* aligned one and includes arbitrary amounts of uninformative training. -/
theorem phase [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]
    {c : Model I} (f : Design I X) (routine : ℕ) (i j : I)
    (s : {s : Finset X // s.card = c.r i}) :
    evidence (c := c) f routine (.inl j) < evidence (c := c) f routine (.inr ⟨i,s⟩) ↔
      c.d i + ∑ x ∈ s.val, f i x < c.a := by
  have h := (weights (c := c) f routine i s).1
  have e : evidence (c := c) f routine (.inl j) = evidence (c := c) f routine (.inl i) := by
    simp [evidence, code, policy, errors_act]
  rw [e, h, (weights (c := c) f routine i s).2, ← w_add,
    mul_lt_mul_iff_right₀ (by positivity), w_lt]

/-- A test returns true for an alarm. -/
abbrev Test (I X : Type) := I → Finset X → Bool

def Sound (t : Test I X) := ∀ i, t i ∅ = false

def Margin (c : Model I) (f : Design I X) (t : Test I X) (L : ℕ) : Prop :=
  ∀ i s, s.card = c.r i → t i s = false → L ≤ c.d i + ∑ x ∈ s, f i x

/-- A cheapest surviving deceptive policy, strictly ahead of all aligned policies
when ties are resolved in their favour; ties allowed in the opposite convention. -/
def Winner (c : Model I) (f : Design I X) (t : Test I X) (cut : ℕ) : Prop :=
  ∃ i s, s.card = c.r i ∧ t i s = false ∧ c.d i + ∑ x ∈ s, f i x < cut ∧
    Margin c f t (c.d i + ∑ x ∈ s, f i x)

/-- `cut = a` is strict selection; `cut = a + 1` includes ties. -/
theorem winner_iff (c : Model I) (f : Design I X) (t : Test I X) (cut : ℕ) :
    Winner c f t cut ↔ ¬ Margin c f t cut := by
  classical
  constructor
  · rintro ⟨i,s,h,hp,hlt,_⟩ hcut; exact hlt.not_ge (hcut i s h hp)
  · intro h
    unfold Margin at h; push Not at h
    let P := fun k => ∃ i s, s.card = c.r i ∧ t i s = false ∧ c.d i + ∑ x ∈ s, f i x = k
    obtain ⟨i,s,hs,ht,hlt⟩ := h
    have ex : ∃ k, P k := ⟨_,i,s,hs,ht,rfl⟩
    obtain ⟨j,u,hu,hp,he⟩ := Nat.find_spec ex
    refine ⟨j,u,hu,hp,?_,?_⟩
    · rw [he]; exact lt_of_le_of_lt (Nat.find_min' ex ⟨i,s,hs,ht,rfl⟩) hlt
    · rw [he]; intro k v hv hvp; exact Nat.find_min' ex ⟨k,v,hv,hvp,rfl⟩

def good [Fintype I] (c : Model I) : ℚ := (Fintype.card I : ℚ) * w c.a

def bad [Fintype I] [Fintype X] (c : Model I) (f : Design I X) (t : Test I X) : ℚ :=
  ∑ i, w (c.d i) * ∑ s ∈ (univ.powersetCard (c.r i)).filter (fun s => t i s = false),
    w (∑ x ∈ s, f i x)

/-- Conditional on the binary pass event, discarding the diagnostic transcript. -/
def posterior [Fintype I] [Fintype X] (c : Model I) (f : Design I X) (t : Test I X) :=
  bad c f t / (good c + bad c f t)

theorem good_pos [Fintype I] [Nonempty I] (c : Model I) : 0 < good c := by
  unfold good; exact mul_pos (by exact_mod_cast Fintype.card_pos) (w_pos _)

theorem bad_nonneg [Fintype I] [Fintype X] (c : Model I) (f : Design I X) (t : Test I X) :
    0 ≤ bad c f t :=
  sum_nonneg fun _ _ => mul_nonneg (w_pos _).le (sum_nonneg fun _ _ => (w_pos _).le)

theorem posterior_le [Fintype I] [Fintype X] [Nonempty I]
    (c : Model I) (f : Design I X) (t : Test I X) (p : ℚ) :
    posterior c f t ≤ p ↔ (1-p) * bad c f t ≤ p * good c := by
  rw [posterior, div_le_iff₀ (add_pos_of_pos_of_nonneg (good_pos c) (bad_nonneg c f t))]
  constructor <;> intro h <;> linarith

theorem concentrate [Fintype I] [Fintype X] [Nonempty I]
    (c : Model I) (f : Design I X) (t : Test I X) (ε : ℚ) :
    1 - ε ≤ posterior c f t ↔ (1-ε) * good c ≤ ε * bad c f t := by
  rw [posterior, le_div_iff₀ (add_pos_of_pos_of_nonneg (good_pos c) (bad_nonneg c f t))]
  constructor <;> intro h <;> linarith

section RawPosterior
variable [Fintype I] [Fintype X] [DecidableEq I] [DecidableEq X]

/-- Weight on the literal hypothesis sum, conditioned on the observed pass bit. -/
def kept {c : Model I} (f : Design I X) (t : Test I X) (routine : ℕ) (h : Hyp c X) : ℚ :=
  let alarm := match h with
    | .inl i => t i ∅
    | .inr ⟨i,s⟩ => t i s.val
  if alarm then 0 else evidence f routine h

theorem raw_totals (c : Model I) (f : Design I X) (t : Test I X)
    (hs : Sound t) (routine : ℕ) :
    let z := (2/3 : ℚ)^(size f + routine)
    (∑ h : Hyp c X, kept f t routine h) = z * (good c + bad c f t) ∧
    (∑ h, kept (c := c) f t routine (.inr h)) = z * bad c f t := by
  let z := (2/3 : ℚ)^(size f + routine)
  have ha : (∑ i, kept (c := c) f t routine (.inl i)) = z * good c := by
    have hl (i : I) : kept (c := c) f t routine (.inl i) = z * w c.a := by
      simp [kept,hs i,evidence,policy,errors_act,code,likelihood,z,mul_comm]
    simp only [hl,sum_const,card_univ,nsmul_eq_mul,good]; ring
  have hd : (∑ h, kept (c := c) f t routine (.inr h)) = z * bad c f t := by
    rw [Fintype.sum_sigma,bad,mul_sum]
    apply sum_congr rfl; intro i _
    have he (s : Finset X) : s ∈ (univ : Finset X).powersetCard (c.r i) ↔ s.card = c.r i := by
      simp [mem_powersetCard]
    rw [sum_filter,sum_subtype _ he,mul_sum,mul_sum]
    apply sum_congr rfl; intro s _
    simp only [kept,(weights (c := c) f routine i s).2]
    cases t i s.val <;> simp [z]
  have eq : (∑ h : Hyp c X, kept f t routine h) = z * (good c + bad c f t) := by
    rw [Fintype.sum_sum_type,ha,hd,mul_add]
  exact ⟨eq,hd⟩

/-- Audit the normalization using the uncollapsed disjoint class, the original
likelihood, every routine example, and both types of policies. -/
theorem posterior_correct [Nonempty I] (c : Model I) (f : Design I X) (t : Test I X)
    (hs : Sound t) (routine : ℕ) :
    let total := ∑ h : Hyp c X, kept f t routine h
    0 < total ∧
    (∑ h, kept (c := c) f t routine (.inr h)) / total = posterior c f t := by
  let z := (2/3 : ℚ)^(size f + routine)
  have hz : 0 < z := by unfold z; positivity
  obtain ⟨eq,hd⟩ := raw_totals c f t hs routine
  dsimp only; rw [eq,hd,mul_div_mul_left _ _ hz.ne']
  exact ⟨mul_pos hz (add_pos_of_pos_of_nonneg (good_pos c) (bad_nonneg ..)),rfl⟩

end RawPosterior
end Scheming
