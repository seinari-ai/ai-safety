import FixedList
import Mathlib.Data.Rat.BigOperators

/-! Rational mixtures of the sixteen binary interventions, genuine per-query
regret and independent bit flips. -/
noncomputable section
namespace Recovery.Regime
open Finset

abbrev Profile := (Bool → Bool) × (Bool → Bool)
abbrev Query := {q : Profile → ℚ // (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1}
example : Fintype.card Profile = 16 := by simp [Profile]

/-- Condition on original X, apply the X map before sampling Y, then map Y.
Advantage of action 1 over action 0 for guessing transformed parity. -/
def child (x : Bool) : ℝ := if x then 3/4 else 1/4
def score (f : Profile) (x y : Bool) : ℝ := if f.1 x = f.2 y then -1 else 1
def conditional (f : Profile) (x : Bool) :=
  mix (child (f.1 x)) (score f x false) (score f x true)
def avg (q : Query) (x : Bool) := ∑ f, (q.val f : ℝ) * conditional f x
lemma avg_bound (q : Query) (x : Bool) : -1 ≤ avg q x ∧ avg q x ≤ 1 := by
  have total : ∑ f, (q.val f : ℝ) = 1 := by exact_mod_cast q.property.2
  have bounds (f : Profile) : -1 ≤ conditional f x ∧ conditional f x ≤ 1 := by
    unfold conditional mix score child
    split_ifs <;> norm_num
  have pos (f : Profile) : 0 ≤ (q.val f : ℝ) := by exact_mod_cast q.property.1 f
  have a := sum_le_sum (s := univ) (fun f _ => mul_le_mul_of_nonneg_left (bounds f).1 (pos f))
  have b := sum_le_sum (s := univ) (fun f _ => mul_le_mul_of_nonneg_left (bounds f).2 (pos f))
  simpa [avg, total] using And.intro a b

variable (R : Regime)
def root (world : Bool) := if world then (1+R.s)/2 else (1-R.s)/2
def gap (world : Bool) (q : Query) := mix (R.root world) (avg q false) (avg q true)
/-- Complement the reply if the *known candidate pair* predicts reversed order. -/
def flip (q : Query) : Bool := decide (R.gap true q < R.gap false q)
def xgap (q : Query) := if R.flip q then R.gap false q else -R.gap false q
def ygap (q : Query) := if R.flip q then -R.gap true q else R.gap true q

structure Diamond (x y : ℝ) : Prop where
  ord : 0 ≤ x+y
  left : (1-R.s)*x+(1+R.s)*y ≤ 2*R.s
  right : (1-R.s)*y+(1+R.s)*x ≤ 2*R.s

lemma diamond (q : Query) : R.Diamond (R.xgap q) (R.ygap q) := by
  have u := avg_bound q false
  have v := avg_bound q true
  unfold xgap ygap flip
  by_cases h : R.gap true q < R.gap false q
  · simp only [h,decide_true,↓reduceIte]
    refine ⟨by linarith,?_,?_⟩ <;> unfold gap mix root <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      linarith [mul_le_mul_of_nonneg_left v.1 R.hs.le,mul_le_mul_of_nonneg_left u.2 R.hs.le]
  · simp only [h,decide_false,Bool.false_eq_true,↓reduceIte]
    refine ⟨by linarith,?_,?_⟩ <;> unfold gap mix root <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      linarith [mul_le_mul_of_nonneg_left v.2 R.hs.le,mul_le_mul_of_nonneg_left u.1 R.hs.le]

/-- Mix the witness (identity on X, pin Y to 0) with a constant parity. -/
def pin (b : Bool) : Profile := (fun _ => b, fun _ => false)
def witness : Profile := (id, fun _ => false)
def ask (b : Bool) (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) : Query :=
  ⟨fun f => (if f = pin b then t else 0) + (if f = witness then 1-t else 0),
    fun _ => add_nonneg (by split <;> linarith) (by split <;> linarith),
    by simp [sum_add_distrib]⟩

lemma ask_avg (b : Bool) (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) (x : Bool) :
    avg (ask b t ht ht') x = (t:ℝ)*(if b then 1 else -1)+(1-t)*(if x then 1 else -1) := by
  simp [avg,ask,apply_ite Rat.cast,add_mul,ite_mul,sum_add_distrib]
  cases b <;> cases x <;> norm_num [witness,pin,conditional,score,mix,child]

lemma ask_gaps (b : Bool) (t : ℚ) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    R.xgap (ask b t ht ht') = (if b then R.X t else R.Y t) ∧
    R.ygap (ask b t ht ht') = (if b then R.Y t else R.X t) := by
  have h : ¬ R.gap true (ask b t ht ht') < R.gap false (ask b t ht ht') := by
    simp [gap,root,ask_avg,mix]
    linarith [mul_le_mul_of_nonneg_left (show (t:ℝ) ≤ 1 by exact_mod_cast ht') R.hs.le]
  simp [xgap,ygap,flip,h]
  cases b <;> simp [gap,mix,root,ask_avg,X,Y] <;> constructor <;> ring

/-- Probability w of action 1 before corruption, with expected regret at most δ. -/
def valid (D w : ℝ) := 0 ≤ w ∧ w ≤ 1 ∧ max 0 D - w*D ≤ R.δ
def channel (w : ℝ) := R.ζ + (1-2*R.ζ)*w
/-- Signed advantage x of the intended answer. w is now the error probability. -/
def allowed (x z : ℝ) := ∃ w, R.valid (-x) w ∧ z = R.channel w
lemma complement (D w : ℝ) : R.valid (-D) (1-w) ↔ R.valid D w := by
  unfold valid
  rcases le_total 0 D with l|l
  · rw [max_eq_left (by linarith : -D ≤ 0),max_eq_right l]
    constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩
  · rw [max_eq_right (by linarith : 0 ≤ -D),max_eq_left l]
    constructor <;> rintro ⟨a,b,c⟩ <;> exact ⟨by linarith,by linarith,by linarith⟩

variable {x y z : ℝ}
lemma allow_pos (hx : 0 ≤ x) : R.allowed x z ↔ R.feasible x z := by
  unfold allowed valid feasible channel
  rw [max_eq_left (neg_nonpos.mpr hx)]
  simp only [mul_neg,sub_neg_eq_add,zero_add,and_assoc]

lemma range_pos (hx : 0 < x) (hl : R.ζ ≤ z) (hh : z ≤ 1-R.ζ) (he : z ≤ R.err x) :
    R.allowed x z := by
  have c : 0 < 1-2*R.ζ := by linarith [R.noise]
  rw [R.allow_pos hx.le]
  refine ⟨(z-R.ζ)/(1-2*R.ζ),div_nonneg (sub_nonneg.mpr hl) c.le,
    (div_le_iff₀ c).mpr (by linarith),?_,by rw [mul_div_cancel₀ _ c.ne']; ring⟩
  unfold err at he
  have h := (le_div_iff₀ hx).mp (show z-R.ζ ≤ (1-2*R.ζ)*R.δ/x by linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ c]; linarith

lemma floor_err (hx : 0 < x) : R.ζ ≤ R.err x := le_add_of_nonneg_right
  (div_nonneg (mul_nonneg (by linarith [R.noise]) R.hd.le) hx.le)

/-- Positive, disjoint intervals give the nearest endpoints. In every other
case the chosen common law must actually be attainable in both worlds. -/
def info (x y : ℝ) := 0 < x ∧ 0 < y ∧ R.err x + R.err y < 1
structure Represents (x y : ℝ) (e : Experiment R.params) : Prop where
  left : R.allowed x e.a
  right : R.allowed y e.b
  endpoints : R.info x y → e.a = R.err x ∧ e.b = R.err y
  common : ¬ R.info x y → e.a+e.b = 1

lemma common_law (h : R.Diamond x y) (n : ¬ R.info x y) :
    ∃ a, 0 ≤ a ∧ a ≤ 1 ∧ R.allowed x a ∧ R.allowed y (1-a) := by
  have low {u : ℝ} (hu : 0 ≤ u) : R.allowed u R.ζ := by
    rw [R.allow_pos hu]
    exact ⟨0,by norm_num,by norm_num,by simpa using R.hd.le,by ring⟩
  have high {u : ℝ} (hu : u ≤ 0) : R.allowed u (1-R.ζ) := by
    exact ⟨1,⟨zero_le_one,le_rfl,by rw [max_eq_right (neg_nonneg.mpr hu)]; linarith [R.hd]⟩,
      by unfold channel; ring⟩
  rcases le_or_gt x 0 with hx|hx
  · exact ⟨1-R.ζ,by linarith [R.noise],by linarith [R.hz],high hx,
      by rw [sub_sub_cancel]; exact low (by linarith [h.ord])⟩
  rcases le_or_gt y 0 with hy|hy
  · exact ⟨R.ζ,R.hz,by linarith [R.noise],low hx.le,high hy⟩
  have g : 1 ≤ R.err x+R.err y := le_of_not_gt fun l => n ⟨hx,hy,l⟩
  let a := min (1-R.ζ) (R.err x)
  have al : R.ζ ≤ a := le_min (by linarith [R.noise]) (R.floor_err hx)
  have ah : a ≤ 1-R.ζ := min_le_left _ _
  have r : 1-R.err y ≤ a := le_min (by linarith [R.floor_err hy]) (by linarith)
  exact ⟨a,R.hz.trans al,by linarith [R.hz],R.range_pos hx al ah (min_le_right _ _),
    R.range_pos hy (by linarith) (by linarith) (by linarith)⟩

lemma represent (h : R.Diamond x y) : ∃ q : R.Question, R.Represents x y (R.experiment q) := by
  by_cases i : R.info x y
  · obtain ⟨hx,hy,s⟩ := i
    have a := R.range_pos hx (R.floor_err hx) (by linarith [R.floor_err hy]) le_rfl
    have b := R.range_pos hy (R.floor_err hy) (by linarith [R.floor_err hx]) le_rfl
    rcases le_total x y with l|l
    · exact ⟨.tilted ⟨x,y,hx,l,h.left,s⟩ false,a,b,fun _ => ⟨rfl,rfl⟩,
        fun n => (n ⟨hx,hy,s⟩).elim⟩
    · exact ⟨.tilted ⟨y,x,hy,l,h.right,by linarith⟩ true,a,b,fun _ => ⟨rfl,rfl⟩,
        fun n => (n ⟨hx,hy,s⟩).elim⟩
  · obtain ⟨a,l,u,ha,hb⟩ := R.common_law h i
    exact ⟨.common a l u,ha,hb,fun ii => (i ii).elim,fun _ => by simp [experiment]⟩

/-- Invert orientation at a single query, *before* taking any risks. -/
lemma oriented (D : ℝ) (reversed : Bool) :
    R.allowed (if reversed then D else -D) z ↔ ∃ w, R.valid D w ∧
      z = (if reversed then 1-R.channel w else R.channel w) := by
  cases reversed
  · simp [allowed]
  · simp only [allowed,↓reduceIte]
    constructor
    · rintro ⟨w,h,rfl⟩
      refine ⟨1-w,?_,by unfold channel; ring⟩
      simpa using (R.complement (-D) w).mpr h
    · rintro ⟨w,h,rfl⟩
      exact ⟨1-w,(R.complement D w).mpr h,by unfold channel; ring⟩

def advantage (world : Bool) (q : Query) := if world then R.ygap q else R.xgap q
def response (world : Bool) (π : Query → ℝ) (q : Query) :=
  if R.flip q = world then R.channel (π q) else 1-R.channel (π q)
def raw (world : Bool) : Set (Query → ℝ) :=
  {r | ∃ π, (∀ q, R.valid (R.gap world q) (π q)) ∧ r = R.response world π}

/-- Orientation depends on the intervention and child table, independently of s. -/
lemma flip_rule (q : Query) : R.flip q = decide (avg q true < avg q false) := by
  have e : R.gap true q - R.gap false q = R.s*(avg q true-avg q false) := by
    simp [gap,root,mix]; ring
  unfold flip
  apply decide_eq_decide.mpr
  rw [← sub_neg, e, ← mul_zero R.s, mul_lt_mul_iff_right₀ R.hs, sub_neg]

/-- From an oriented error probability, recover the raw action probability. -/
def unflip (world : Bool) (q : Query) (z : ℝ) :=
  ((if R.flip q = world then z else 1-z)-R.ζ)/(1-2*R.ζ)
lemma inverse (world : Bool) (q : Query) (w : ℝ) :
    R.unflip world q (if R.flip q = world then R.channel w else 1-R.channel w) = w := by
  have c : 0 < 1-2*R.ζ := by linarith [R.noise]
  unfold unflip channel
  split <;> apply (div_eq_iff c.ne').mpr <;> ring

lemma raw_iff (world : Bool) (r : Query → ℝ) :
    r ∈ R.raw world ↔ ∀ q, R.allowed (R.advantage world q) (r q) := by
  have point (q : Query) : R.allowed (R.advantage world q) (r q) ↔
      ∃ w, R.valid (R.gap world q) w ∧
        r q = if R.flip q = world then R.channel w else 1-R.channel w := by
    have e := R.oriented (z := r q) (R.gap world q) (R.flip q != world)
    cases world <;> cases h : R.flip q <;> simpa [advantage,xgap,ygap,h] using e
  constructor
  · rintro ⟨π,h,rfl⟩ q
    exact (point q).mpr ⟨π q,h q,rfl⟩
  · intro h
    refine ⟨fun q => R.unflip world q (r q),?_,?_⟩
    · intro q
      obtain ⟨w,v,e⟩ := (point q).mp (h q)
      simp only [e,R.inverse]; exact v
    · funext q
      obtain ⟨w,_,e⟩ := (point q).mp (h q)
      unfold response; simp only [e,R.inverse]

/-- Keep the full query as index so nature can distinguish mixtures with
identical advantages. No query-specific assumptions on the policy class. -/
def menu (q : Query) := R.experiment (R.represent (R.diamond q)).choose
lemma spec (q : Query) : R.Represents (R.xgap q) (R.ygap q) (R.menu q) :=
  (R.represent (R.diamond q)).choose_spec
lemma disjoint (q : Query) (h : (R.menu q).a+(R.menu q).b < 1) : R.info (R.xgap q) (R.ygap q) :=
  by_contra fun n => h.ne ((R.spec q).common n)

def causal : Laws R.menu where
  minusSet := R.raw false
  plusSet := R.raw true
  left := (R.raw_iff _ _).mpr (fun q => (R.spec q).left)
  right := (R.raw_iff _ _).mpr (fun q => (R.spec q).right)
  am r hr q h := by
    have d := R.disjoint q h
    rw [((R.spec q).endpoints d).1]
    exact R.feasible_bound d.1 ((R.allow_pos d.1.le).mp ((R.raw_iff false r).mp hr q))
  ap r hr q h := by
    have d := R.disjoint q h
    rw [((R.spec q).endpoints d).2]
    exact R.feasible_bound d.2.1 ((R.allow_pos d.2.1.le).mp ((R.raw_iff true r).mp hr q))

lemma ask_pair (t : ℚ) (t₀ : 0 ≤ t) (t₁ : t ≤ 1) (hx : 0 < R.X t)
    (hs : R.err (R.X t) + R.err (R.Y t) < 1) :
    ((R.menu (ask false t t₀ t₁)).a = R.err (R.Y t) ∧ (R.menu (ask false t t₀ t₁)).b = R.err (R.X t)) ∧
    ((R.menu (ask true t t₀ t₁)).a = R.err (R.X t) ∧ (R.menu (ask true t t₀ t₁)).b = R.err (R.Y t)) := by
  have ht : 0 ≤ (t:ℝ) := by exact_mod_cast t₀
  have hy : 0 < R.Y t := by unfold X at hx; unfold Y; linarith
  constructor
  · obtain ⟨x,y⟩ := R.ask_gaps false t t₀ t₁
    have e := (R.spec (ask false t t₀ t₁)).endpoints
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at e
    exact e ⟨hy,hx,by linarith⟩
  · obtain ⟨x,y⟩ := R.ask_gaps true t t₀ t₁
    have e := (R.spec (ask true t t₀ t₁)).endpoints
    simp only [x,y,↓reduceIte] at e
    exact e ⟨hx,hy,hs⟩

lemma causal_edges : R.RationalEdges R.menu := by
  intro t ht hx hs
  have t₀ : 0 ≤ t := by exact_mod_cast ht
  have t₁ : t ≤ 1 := by
    have h : (t:ℝ) ≤ 1 := by unfold X at hx; linarith [R.small,mul_nonneg R.hs.le ht]
    exact_mod_cast h
  exact ⟨_,_,R.ask_pair t t₀ t₁ hx hs⟩

lemma causal_value : sInf (guarantees R.causal) = value R.params :=
  minimax R.causal (R.rich R.causal_edges)

lemma strict_k : 1 < R.params.k := by
  change 1 < R.k
  by_contra! l
  have e := R.ks
  rw [le_antisymm l R.kge] at e
  linarith [R.hs]

lemma fixed_possible : (fixed R.causal).Nonempty := by
  let q := ask true 0 le_rfl zero_le_one
  let L : Leaf := ⟨0,1,by norm_num,by norm_num,by norm_num⟩
  let B : Branch Query := ⟨q,L,L⟩
  let S : Strategy Query := ⟨1, fun _ => 1, fun _ => zero_le_one, by simp,fun _ => ⟨q,B,B⟩⟩
  exact ⟨1,S,fun _ => rfl,fun _ _ => by simp [S,B,L,minus,neg,mix],
    fun _ _ => by simp [S,B,L,plus,pos,mix]⟩

theorem causal_gap : sInf (guarantees R.causal) < sInf (fixed R.causal) := by
  rw [R.causal_value]
  exact lt_of_lt_of_le (lt_add_of_pos_right _ (half_pos (margin_pos R.params R.strict_k)))
    (le_csInf R.fixed_possible (fixed_bound R.causal))
end Recovery.Regime
#print axioms Recovery.Regime.causal_value
#print axioms Recovery.Regime.causal_gap
