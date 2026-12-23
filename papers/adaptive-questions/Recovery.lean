import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Instances.Rat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two adaptive calls in oriented experiment coordinates

Work in the oriented experiment coordinates of the two-world diamond. Set
`k = √((1+s)/(1-s))`, `h = d(1-s)/2`. On the arc, `u = k*y/x` and the
endpoint errors are `p + h*k*(u-k)` and `p - h*(1-k/u)`.
The key comparison uses the *secant* of this arc, without derivatives.

`Regime.rational_diamond` proves the exact two-call minimax value with rational
mixtures of the four vertices, and `Regime.full_diamond` proves it on the full
real diamond. `Regime.diamond_two_query` allows arbitrary query identities and
policy classes with the indicated endpoints, including restricted laws on common
questions. The input is the oriented gap diamond; the causal reduction from the
16 interventions is formalized in `Causal.lean`. Losses are divided by `s`.
Constant leaves can pad a stopped tree. The upper bound uses a deterministic
adaptive tree; the lower bound works seed by seed and `bound` sums finite
private mixtures.
-/

noncomputable section
namespace Recovery
open Real Finset

structure Params where
  p : ℝ
  k : ℝ
  h : ℝ
  hk : 1 ≤ k
  hh : 0 < h
  noise : (1+k^2)*h ≤ p
  active : (1+k^2)*p < 1

variable (P : Params)
lemma kp : 0 < P.k := by linarith [P.hk]
lemma hp : P.h ≤ P.p := by linarith [P.noise, mul_nonneg (sq_nonneg P.k) P.hh.le]
lemma pp : 0 < P.p := P.hh.trans_le (hp P)
lemma half : 2*P.p < 1 := by
  have t : 1 ≤ P.k^2 := by nlinarith [P.hk]
  linarith [P.active, mul_le_mul_of_nonneg_right t (pp P).le]

def hi (u : ℝ) := P.p + P.h*P.k*(u-P.k)
def lo (u : ℝ) := P.p - P.h*(1-P.k/u)
/-- Improvement over a balanced second question, in units of h. -/
def gain (x y u : ℝ) := (1-P.k/u)*y - P.k*(u-P.k)*x
def best (x y : ℝ) := max P.k (√(y/x))
def cost (x y : ℝ) := P.p*(x+y) - P.h*gain P x y (best P x y)

variable {P} {x y u v a b : ℝ}
lemma best_ge (P : Params) (x y : ℝ) : P.k ≤ best P x y := le_max_left _ _
lemma best_pos (P : Params) (x y : ℝ) : 0 < best P x y := (kp P).trans_le (best_ge P x y)

lemma lo_pos (hu : P.k ≤ u) : 0 < lo P u := by
  have h := div_pos (kp P) ((kp P).trans_le hu)
  unfold lo
  linarith [hp P, mul_pos P.hh h]
lemma lo_le (hu : P.k ≤ u) : lo P u ≤ P.p := by
  unfold lo
  exact sub_le_self _ (mul_nonneg P.hh.le (sub_nonneg.mpr ((div_le_one ((kp P).trans_le hu)).mpr hu)))
lemma le_hi (hu : P.k ≤ u) : P.p ≤ hi P u := by
  unfold hi
  exact le_add_of_nonneg_right (mul_nonneg (mul_pos P.hh (kp P)).le (sub_nonneg.mpr hu))

lemma gain_max (hx : 0 < x) (hy : 0 ≤ y) (hu : P.k ≤ u) :
    gain P x y u ≤ gain P x y (best P x y) := by
  have h := kp P
  have up := h.trans_le hu
  have sq := Real.sq_sqrt (div_nonneg hy hx.le)
  unfold best gain
  rcases le_total (√(y/x)) P.k with l|l
  · rw [max_eq_left l, div_self h.ne']
    have hyx : y ≤ P.k^2*x := (div_le_iff₀ hx).mp (by nlinarith [Real.sqrt_nonneg (y/x)])
    have hyu : y ≤ P.k*u*x := hyx.trans (by
      exact mul_le_mul_of_nonneg_right (by nlinarith [mul_le_mul_of_nonneg_left hu h.le]) hx.le)
    field_simp
    linarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hyu)]
  · rw [max_eq_right l]
    have r := h.trans_le l
    have er := (eq_div_iff hx.ne').mp sq
    generalize √(y/x) = t at *
    rw [← er]
    field_simp
    nlinarith only [mul_nonneg h.le (sq_nonneg (u-t))]

lemma follow (hx : 0 < x) (hy : x ≤ y) (hu : P.k ≤ u) :
    cost P x y ≤ x * hi P u + y * lo P u ∧ cost P x y ≤ x * lo P u + y * hi P u := by
  have g := mul_le_mul_of_nonneg_left (gain_max hx (hx.le.trans hy) hu) P.hh.le
  have e : cost P x y ≤ x * hi P u + y * lo P u := by
    unfold cost hi lo
    unfold gain at *
    linarith
  exact ⟨e, e.trans (by linarith [mul_nonneg (sub_nonneg.mpr hy) (sub_nonneg.mpr ((lo_le hu).trans (le_hi hu)))])⟩

/-- The secant from the witness dominates the ratio of posterior square roots. -/
lemma secant (hu : P.k ≤ u) :
    P.k^2 * hi P u * (P.p - lo P u) ≤ lo P u * (hi P u - P.p) := by
  have h := kp P
  have up := h.trans_le hu
  have e : u*lo P u - P.k*hi P u = (u-P.k)*(P.p - (1+P.k^2)*P.h) := by
    unfold lo hi
    field_simp
    ring
  have l : 0 ≤ P.p - (1+P.k^2)*P.h := sub_nonneg.mpr P.noise
  have aux : P.k * hi P u ≤ u * lo P u := by linarith [mul_nonneg (sub_nonneg.mpr hu) l]
  have d : P.k*u*(P.p-lo P u) = hi P u - P.p := by
    unfold lo hi
    field_simp
    ring
  rw [← d]
  linarith [mul_le_mul_of_nonneg_right aux (mul_nonneg h.le (sub_nonneg.mpr (lo_le hu)))]

private lemma ratio (hb : 0 < b) (hba : b ≤ a) (hs : a+b ≤ 1) :
    best P b (1-a) * b ≤ best P a (1-b) * a := by
  have ha := hb.trans_le hba
  have l : 0 ≤ 1-a := by linarith
  have r : 0 ≤ 1-b := by linarith
  rw [best, best, max_mul_of_nonneg _ _ hb.le, max_mul_of_nonneg _ _ ha.le]
  apply max_le_max (mul_le_mul_of_nonneg_left hba (kp P).le)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt (div_nonneg l hb.le), Real.sq_sqrt (div_nonneg r ha.le),
    show (1-a)/b*b^2 = (1-a)*b by field_simp,
    show (1-b)/a*a^2 = (1-b)*a by field_simp]
  linarith

private lemma comparison (hu : P.k ≤ u) (hv : P.k ≤ v) (hr : 0 ≤ x)
    (hs : P.k^2 * u * x ≤ v * y) :
    (P.k*(u-P.k)+1-P.k/v)*x ≤ (1-P.k/u+P.k*(v-P.k))*y := by
  have h := kp P
  have up := h.trans_le hu
  have vp := h.trans_le hv
  have hn : 0 ≤ 1-P.k/u+P.k*(v-P.k) :=
    add_nonneg (sub_nonneg.mpr ((div_le_one up).mpr hu)) (mul_nonneg h.le (sub_nonneg.mpr hv))
  have fac : v*(P.k*(u-P.k)+1-P.k/v) ≤ P.k^2*u*(1-P.k/u+P.k*(v-P.k)) := by
    have e : P.k^2*u*(1-P.k/u+P.k*(v-P.k)) - v*(P.k*(u-P.k)+1-P.k/v) =
        (v-P.k)*(P.k^2-1)*(P.k*u+1) := by field_simp; ring
    rw [← sub_nonneg, e]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hv) (by nlinarith [P.hk])) (by positivity)
  apply le_of_mul_le_mul_left _ vp
  linarith only [mul_le_mul_of_nonneg_right fac hr, mul_le_mul_of_nonneg_left hs hn]

lemma first (ht : P.k ≤ u) (hs : hi P u + lo P u ≤ 1) :
    2 * cost P P.p (1-P.p) ≤ cost P (lo P u) (1-hi P u) + cost P (hi P u) (1-lo P u) := by
  have hb := lo_pos ht
  have ha := le_hi ht
  have l := lo_le ht
  have r := ratio (P := P) hb (l.trans ha) hs
  have g := secant ht
  generalize hi P u = a, lo P u = b at *
  have hn : 0 ≤ 1-P.p := by linarith [half P]
  have g₁ := gain_max (pp P) hn (best_ge P b (1-a))
  have g₂ := gain_max (pp P) hn (best_ge P a (1-b))
  have s := comparison (y := a-P.p) (best_ge P b (1-a)) (best_ge P a (1-b))
    (sub_nonneg.mpr l) (by
      apply le_of_mul_le_mul_left _ hb
      linarith only [mul_le_mul_of_nonneg_left g (best_pos P a (1-b)).le,
        mul_le_mul_of_nonneg_right r (mul_nonneg (sq_nonneg P.k) (sub_nonneg.mpr l))])
  have sum : gain P b (1-a) (best P b (1-a)) + gain P a (1-b) (best P a (1-b)) ≤
      2*gain P P.p (1-P.p) (best P P.p (1-P.p)) := by
    unfold gain at *
    linarith only [s,g₁,g₂]
  unfold cost
  linarith only [mul_le_mul_of_nonneg_left sum P.hh.le]

/-- The nominal error pair can be a common law, or lie behind either arc. -/
structure Experiment (P : Params) where
  a : ℝ
  b : ℝ
  h₀ : 0 ≤ a
  h₁ : 0 ≤ b
  ordered : a+b ≤ 1
  covered : a+b = 1 ∨ ∃ u, P.k ≤ u ∧
    ((hi P u ≤ a ∧ lo P u ≤ b) ∨ (lo P u ≤ a ∧ hi P u ≤ b))

def mix (t x y : ℝ) := (1-t)*x+t*y
lemma mix_mono {a b x y : ℝ} (hab : a ≤ b) (h : x ≤ y) : mix a x y ≤ mix b x y := by
  unfold mix
  linarith [mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h)]
/-- Reduce an arbitrary root experiment without assuming the two continuation
losses are ordered. In the wrong order, a constant continuation is at least as good. -/
lemma reduce (q : Experiment P) {L A B C D : ℝ}
    (h₀ : L ≤ A+B) (h₁ : L ≤ C+D)
    (arc : ∀ u, P.k ≤ u → hi P u + lo P u ≤ 1 →
      L ≤ mix (hi P u) A C + mix (lo P u) D B ∧
      L ≤ mix (lo P u) A C + mix (hi P u) D B) :
    L ≤ mix q.a A C + mix q.b D B := by
  have ha := q.h₀
  have hb := q.h₁
  have hs := q.ordered
  have aux {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : L ≤ mix t A C + mix (1-t) D B := by
    unfold mix
    linarith [mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr ht'), mul_le_mul_of_nonneg_left h₁ ht]
  rcases le_total A C with ac|ac
  · rcases le_total D B with db|db
    · rcases q.covered with e|⟨u,hu,h|h⟩
      · rw [show q.b = 1-q.a by linarith]; exact aux ha (by linarith)
      · exact (arc u hu (by linarith [h.1,h.2])).1.trans
          (add_le_add (mix_mono h.1 ac) (mix_mono h.2 db))
      · exact (arc u hu (by linarith [h.1,h.2])).2.trans
          (add_le_add (mix_mono h.1 ac) (mix_mono h.2 db))
    · apply (aux ha (by linarith)).trans
      unfold mix
      linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr db)]
  · apply (aux (t := 1-q.b) (by linarith) (by linarith)).trans
    unfold mix
    linarith [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr ac)]

/-- Any metric estimate gives these two normalized losses by the triangle inequality. -/
structure Leaf where
  m : ℝ
  p : ℝ
  hm : 0 ≤ m
  hp : 0 ≤ p
  triangle : 1 ≤ m+p

lemma terminal (l : Leaf) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min x y ≤ x*l.m + y*l.p := by
  have e := mul_le_mul_of_nonneg_left l.triangle (le_min hx hy)
  linarith only [e,mul_le_mul_of_nonneg_right (min_le_left x y) l.hm,
    mul_le_mul_of_nonneg_right (min_le_right x y) l.hp]

lemma last (q : Experiment P) (l r : Leaf) {x y L : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hl : L ≤ x) (hr : L ≤ y)
    (f : ∀ u, P.k ≤ u → L ≤ x*hi P u+y*lo P u ∧ L ≤ x*lo P u+y*hi P u) :
    L ≤ x*mix q.a l.m r.m + y*mix q.b r.p l.p := by
  have e (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) (h : L ≤ x*a+y*b) :
      L ≤ mix a (x*l.m) (x*r.m) + mix b (y*r.p) (y*l.p) := by
    have l₀ := terminal l (mul_nonneg hx (show 0 ≤ 1-a by linarith)) (mul_nonneg hy hb)
    have r₀ := terminal r (mul_nonneg hx ha) (mul_nonneg hy (show 0 ≤ 1-b by linarith))
    have h' : L ≤ x*(1-a)+y*(1-b) := by
      rcases le_total x y with l|l
      · linarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 1-b by linarith),mul_nonneg hx (sub_nonneg.mpr hab)]
      · linarith [mul_nonneg (sub_nonneg.mpr l) (show 0 ≤ 1-a by linarith),mul_nonneg hy (sub_nonneg.mpr hab)]
    unfold mix
    rcases le_total (x*(1-a)) (y*b) with e|e <;>
      rcases le_total (x*a) (y*(1-b)) with g|g <;>
      simp only [min_eq_left e, min_eq_right e, min_eq_left g, min_eq_right g] at l₀ r₀ <;>
      linarith only [l₀,r₀,hl,hr,h,h']
  have s := reduce q ((le_min hl hr).trans (terminal l hx hy)) ((le_min hl hr).trans (terminal r hx hy))
    (fun u hu hs => ⟨e _ _ ((pp P).le.trans (le_hi hu)) (lo_pos hu).le hs (f u hu).1,
      e _ _ (lo_pos hu).le ((pp P).le.trans (le_hi hu)) (by linarith) (f u hu).2⟩)
  unfold mix at *
  linarith only [s]

structure Branch (Q : Type) where
  query : Q
  zero : Leaf
  one : Leaf
structure Tree (Q : Type) where
  query : Q
  zero : Branch Q
  one : Branch Q

variable {Q : Type}
def neg (r : Q → ℝ) (t : Branch Q) := mix (r t.query) t.zero.m t.one.m
def pos (r : Q → ℝ) (t : Branch Q) := mix (r t.query) t.one.p t.zero.p
def minus (r : Q → ℝ) (t : Tree Q) := mix (r t.query) (neg r t.zero) (neg r t.one)
def plus (r : Q → ℝ) (t : Tree Q) := mix (r t.query) (pos r t.one) (pos r t.zero)

def value (P : Params) := cost P P.p (1-P.p)

lemma exact_cost (P : Params) (x y : ℝ) :
    cost P x y = x*hi P (best P x y) + y*lo P (best P x y) := by
  unfold cost hi lo gain; ring

lemma ignore (ht : P.k ≤ u) (hs : hi P u + lo P u ≤ 1) :
    cost P (lo P u) (1-hi P u) ≤ lo P u ∧ cost P (hi P u) (1-lo P u) ≤ hi P u := by
  constructor
  · exact (follow (lo_pos ht) (by linarith : lo P u ≤ 1-hi P u) ht).1.trans (by linarith)
  · exact (follow ((pp P).trans_le (le_hi ht)) (by linarith : hi P u ≤ 1-lo P u) ht).2.trans (by linarith)

lemma basic (P : Params) : hi P P.k = P.p ∧ lo P P.k = P.p := by
  simp [hi, lo, div_self (kp P).ne']

lemma value_le (P : Params) : value P ≤ P.p := by
  obtain ⟨a,b⟩ := basic P
  simpa [value,a,b] using (ignore (P := P) le_rfl (by linarith [half P])).1

/-- Fixed adversary for every seed, every adaptive decision tree and every leaf. -/
theorem lower (E : Q → Experiment P) (t : Tree Q) :
    2*value P ≤ minus (fun q => (E q).a) t + plus (fun q => (E q).b) t := by
  let m := neg (fun q => (E q).a)
  let p := pos (fun q => (E q).b)
  have br (w : Branch Q) {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) (hc : cost P x y ≤ x) :
      cost P x y ≤ x*m w+y*p w ∧ cost P x y ≤ y*m w+x*p w := by
    refine ⟨last (E w.query) w.zero w.one hx.le (hx.le.trans hy) hc (hc.trans hy)
      (fun _ hu => follow hx hy hu), last (E w.query) w.zero w.one (hx.le.trans hy) hx.le
      (hc.trans hy) hc ?_⟩
    intro v hv
    obtain ⟨f,g⟩ := follow hx hy hv
    constructor <;> linarith
  have weak (w : Branch Q) : 2*value P ≤ m w+p w := by
    have h := last (E w.query) w.zero w.one (x := 1) (y := 1) (L := 2*value P)
      (by norm_num) (by norm_num) (by linarith [value_le P,half P]) (by linarith [value_le P,half P])
      (fun v hv => by
        have t := secant hv
        have l := lo_le hv
        have a := le_hi hv
        have h : 1 ≤ P.k^2 := by nlinarith [P.hk]
        have g : lo P v ≤ P.k^2*hi P v := by
          linarith [mul_le_mul_of_nonneg_right h ((pp P).le.trans a)]
        have z : P.p-lo P v ≤ hi P v-P.p := by
          apply le_of_mul_le_mul_left _ (lo_pos hv)
          exact (mul_le_mul_of_nonneg_right g (sub_nonneg.mpr l)).trans t
        constructor <;> linarith [value_le P])
    simpa [m,p,neg,pos] using h
  apply reduce (E t.query) (weak t.zero) (weak t.one)
  intro u ht hs
  obtain ⟨l,r⟩ := ignore ht hs
  have bl := br t.zero (lo_pos ht) (show lo P u ≤ 1-hi P u by linarith) l
  have br₀ := br t.zero ((pp P).trans_le (le_hi ht)) (show hi P u ≤ 1-lo P u by linarith) r
  have cl := br t.one (lo_pos ht) (show lo P u ≤ 1-hi P u by linarith) l
  have cr := br t.one ((pp P).trans_le (le_hi ht)) (show hi P u ≤ 1-lo P u by linarith) r
  have f := first ht hs
  unfold mix value
  constructor <;> linarith only [f,bl.2,br₀.2,cl.1,cr.1]

/-- Finite private mixtures of two-call decision trees. The two functions
quantify over one fixed assignment per world; repeated visits use that same
assignment. -/
structure Strategy (Q : Type) where
  n : ℕ
  w : Fin n → ℝ
  nonneg : ∀ i, 0 ≤ w i
  total : ∑ i, w i = 1
  t : Fin n → Tree Q

/-- Arbitrary sets of precommitted error functions. Each contains the endpoint
assignment, and on informative experiments it lies below that endpoint. Common
laws need no ordering away from the endpoint. -/
structure Laws (E : Q → Experiment P) where
  minusSet : Set (Q → ℝ)
  plusSet : Set (Q → ℝ)
  left : (fun q => (E q).a) ∈ minusSet
  right : (fun q => (E q).b) ∈ plusSet
  am : ∀ r ∈ minusSet, ∀ q, (E q).a + (E q).b < 1 → 0 ≤ r q ∧ r q ≤ (E q).a
  ap : ∀ r ∈ plusSet, ∀ q, (E q).a + (E q).b < 1 → 0 ≤ r q ∧ r q ≤ (E q).b

def guarantees {E : Q → Experiment P} (F : Laws E) : Set ℝ := {z | ∃ S : Strategy Q,
  (∀ r ∈ F.minusSet, ∑ i, S.w i * minus r (S.t i) ≤ z) ∧
  (∀ r ∈ F.plusSet, ∑ i, S.w i * plus r (S.t i) ≤ z)}

lemma bound {E : Q → Experiment P} (F : Laws E) : value P ∈ lowerBounds (guarantees F) := by
  rintro z ⟨S,h₀,h₁⟩
  specialize h₀ _ F.left
  specialize h₁ _ F.right
  have l := sum_le_sum (s := univ) (fun i _ =>
    mul_le_mul_of_nonneg_left (lower E (S.t i)) (S.nonneg i))
  simp only [← sum_mul, S.total, one_mul, mul_add, sum_add_distrib] at l
  linarith

/-- Ask w, then ask l on 0 and r on 1; report the second bit. -/
abbrev adaptive (w l r : Q) : Strategy Q where
  n := 1
  w _ := 1
  nonneg _ := zero_le_one
  total := by simp
  t _ :=
    let f (q : Q) : Branch Q := ⟨q,⟨0,1,by norm_num,by norm_num,by norm_num⟩,
      ⟨1,0,by norm_num,by norm_num,by norm_num⟩⟩
    ⟨w,f l,f r⟩

lemma upper {E : Q → Experiment P} (F : Laws E) (w l r : Q) (hw : (E w).a = P.p ∧ (E w).b = P.p)
    (hu : P.k ≤ u) (hs : hi P u + lo P u < 1) (hl : (E l).a = lo P u ∧ (E l).b = hi P u)
    (hr : (E r).a = hi P u ∧ (E r).b = lo P u) :
    P.p*hi P u+(1-P.p)*lo P u ∈ guarantees F := by
  have h {a b c : ℝ} (ha : 0 ≤ a) (ha' : a ≤ P.p) (hb : b ≤ lo P u) (hc : c ≤ hi P u) :
      mix a b c ≤ P.p*hi P u+(1-P.p)*lo P u := by
    have hn : a ≤ 1 := by linarith [half P]
    have g := mix_mono ha' ((lo_le hu).trans (le_hi hu))
    unfold mix at *
    linarith [mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hn),mul_le_mul_of_nonneg_left hc ha]
  have aw : (E w).a + (E w).b < 1 := by linarith [hw.1,hw.2,half P]
  have al : (E l).a + (E l).b < 1 := by linarith [hl.1,hl.2]
  have ar : (E r).a + (E r).b < 1 := by linarith [hr.1,hr.2]
  refine ⟨adaptive w l r, ?_, ?_⟩
  · intro t hmem
    have ht := F.am t hmem
    dsimp only [adaptive]
    erw [Fin.sum_univ_one]
    simpa [minus,neg,mix] using h (ht w aw).1 ((ht w aw).2.trans_eq hw.1)
      ((ht l al).2.trans_eq hl.1) ((ht r ar).2.trans_eq hr.1)
  · intro t hmem
    have ht := F.ap t hmem
    dsimp only [adaptive]
    erw [Fin.sum_univ_one]
    simpa [plus,pos,mix] using h (ht w aw).1 ((ht w aw).2.trans_eq hw.2)
      ((ht r ar).2.trans_eq hr.2) ((ht l al).2.trans_eq hl.2)

def opt (P : Params) := best P P.p (1-P.p)
lemma opt_spec (P : Params) : P.k < opt P ∧ opt P ^ 2 * P.p = 1-P.p := by
  have hp := pp P
  have h : P.k^2 < (1-P.p)/P.p := (lt_div_iff₀ hp).mpr (by linarith [P.active])
  have sq := Real.sq_sqrt (div_nonneg (by linarith [half P] : 0 ≤ 1-P.p) hp.le)
  have hk : P.k < √((1-P.p)/P.p) := by nlinarith [kp P, Real.sqrt_nonneg ((1-P.p)/P.p)]
  rw [opt,best,max_eq_right hk.le]
  exact ⟨hk,(eq_div_iff hp.ne').mp sq⟩

lemma informative (P : Params) : hi P (opt P) + lo P (opt P) < 1 := by
  have h := (opt_spec P).1.le
  have e := value_le P
  rw [value,exact_cost] at e
  change P.p*hi P (opt P)+(1-P.p)*lo P (opt P) ≤ P.p at e
  apply lt_of_mul_lt_mul_left _ (pp P).le
  linarith [mul_pos (sub_pos.mpr (half P)) (lo_pos h)]

/-- Questions may be a dense subset, for example rational intervention mixtures.
The hypothesis concerns the menu, independent of any actual response policy. -/
def Rich (E : Q → Experiment P) : Prop :=
  (∃ w, (E w).a = P.p ∧ (E w).b = P.p) ∧
  ∀ u, P.k < u → hi P u + lo P u < 1 → ∀ ε : ℝ, 0 < ε → ∃ v l r, P.k ≤ v ∧ hi P v + lo P v < 1 ∧
    ((E l).a = lo P v ∧ (E l).b = hi P v) ∧ ((E r).a = hi P v ∧ (E r).b = lo P v) ∧
    |v-u| < ε

open Filter Topology

theorem minimax {E : Q → Experiment P} (F : Laws E) (h : Rich E) : sInf (guarantees F) = value P := by
  obtain ⟨⟨w,hw⟩,dense⟩ := h
  specialize dense _ (opt_spec P).1 (informative P)
  have attain (ε : ℝ) (hε : 0 < ε) : ∃ t ∈ guarantees F, t < value P + ε := by
    have hn := ((kp P).trans (opt_spec P).1).ne'
    have cont : ContinuousAt (fun x => P.p*hi P x+(1-P.p)*lo P x) (opt P) := by
      unfold hi lo
      fun_prop
    obtain ⟨δ,hd,close⟩ := Metric.continuousAt_iff.mp cont ε hε
    obtain ⟨v,l,r,hv,hs,hl,hr,hc⟩ := dense δ hd
    refine ⟨_,upper F w l r hw hv hs hl hr,?_⟩
    have g := close (x := v) (by rwa [Real.dist_eq])
    rw [Real.dist_eq] at g
    rw [value,exact_cost]
    unfold opt at g
    linarith [(abs_lt.mp g).2]
  obtain ⟨t,ht,_⟩ := attain 1 zero_lt_one
  refine le_antisymm ?_ (le_csInf ⟨t,ht⟩ (bound F))
  by_contra! h
  obtain ⟨r,hr,lt⟩ := attain _ (sub_pos.mpr h)
  linarith [csInf_le ⟨_,bound F⟩ hr]


/-- Original positive-regret, active regime of (4). -/
structure Regime where
  s : ℝ
  δ : ℝ
  ζ : ℝ
  hs : 0 < s
  small : s ≤ 1/8
  hd : 0 < δ
  regret : δ < s/2
  hz : 0 ≤ ζ
  noise : ζ < 1/2
  active : s < 1-2*(ζ+(1-2*ζ)*δ/s)

namespace Regime
variable (R : Regime)
def d := (1-2*R.ζ)*R.δ/R.s
def p := R.ζ+R.d
def γ := 1-2*R.p
def k := √((1+R.s)/(1-R.s))
lemma small' : 0 < 1-R.s := by linarith [R.small]
lemma ds : 0 < R.d := div_pos (mul_pos (by linarith [R.noise]) R.hd) R.hs
lemma ks : R.k^2*(1-R.s) = 1+R.s := by
  unfold k
  rw [Real.sq_sqrt (div_nonneg (by linarith [R.hs]) R.small'.le),div_mul_cancel₀ _ R.small'.ne']
lemma kge : 1 ≤ R.k := by
  have h : 1 ≤ R.k^2 := by
    apply le_of_mul_le_mul_right _ R.small'
    linarith [R.ks,R.hs]
  nlinarith [show 0 ≤ R.k from Real.sqrt_nonneg _]

def params : Params where
  p := R.p
  k := R.k
  h := R.d*(1-R.s)/2
  hk := R.kge
  hh := div_pos (mul_pos R.ds R.small') (by norm_num)
  noise := by
    unfold p
    linarith [congrArg (· * R.d) R.ks, R.hz]
  active := by
    have g : R.s < 1-2*R.p := R.active
    apply lt_of_mul_lt_mul_right _ R.small'.le
    linarith [congrArg (· * R.p) R.ks]

lemma gain_value : value R.params = R.p - R.d/2 *
    (1-R.s*R.γ-√((1-R.s^2)*(1-R.γ^2))) := by
  let u := opt R.params
  have hu : 0 < u := best_pos _ _ _
  have eu : u^2*R.p = 1-R.p := (opt_spec R.params).2
  have ke := R.ks
  have hp : 0 < R.p := pp R.params
  have hs := R.small'
  have hk : 0 < R.k := by linarith [R.kge]
  have root : √((1-R.s^2)*(1-R.γ^2)) = 2*(1-R.s)*R.k*u*R.p := by
    have e₁ : (1-R.s)^2*R.k^2 = 1-R.s^2 := by linarith [congrArg (· * (1-R.s)) ke]
    have e₂ : 4*u^2*R.p^2 = 1-R.γ^2 := by unfold γ; linarith [congrArg (· * R.p) eu]
    rw [← e₁, ← e₂, show (1-R.s)^2*R.k^2*(4*u^2*R.p^2) =
      (2*(1-R.s)*R.k*u*R.p)^2 by ring,Real.sqrt_sq (by positivity)]
  rw [root]
  change R.p*(R.p+(1-R.p))-R.d*(1-R.s)/2*((1-R.k/u)*(1-R.p)-R.k*(u-R.k)*R.p) = _
  have e : R.k/u*(1-R.p) = R.k*u*R.p := by rw [← eu]; field_simp
  unfold γ
  linarith only [congrArg (· * (R.d*(1-R.s))) e,congrArg (· * (R.d*R.p)) ke]

/-- The two minimax quantifiers and formula (4), in units of the world distance s. -/
theorem two_query {E : Q → Experiment R.params} (F : Laws E) (h : Rich E) :
    sInf (guarantees F) = R.p - R.d/2 * (1-R.s*R.γ-√((1-R.s^2)*(1-R.γ^2))) :=
  (minimax F h).trans R.gain_value


/-- Weight on the constant pin in the mixture with the balanced question. -/
def weight (u : ℝ) := R.s*(u-R.k)/(R.k*(1-R.s)+(1+R.s)*u)
def X (t : ℝ) := R.s-(1+R.s)*t
def Y (t : ℝ) := R.s+(1-R.s)*t
def err (x : ℝ) := R.ζ+(1-2*R.ζ)*R.δ/x

lemma denom (hu : R.k ≤ u) : 0 < R.k*(1-R.s)+(1+R.s)*u := by
  have k₀ := kp R.params
  change 0 < R.k at k₀
  have up := k₀.trans_le hu
  have s := R.hs
  have a := R.small'
  positivity

lemma weight_strict (hu : R.k ≤ u) (hv : u < v) : R.weight u < R.weight v := by
  rw [weight,weight, div_lt_div_iff₀ (R.denom hu) (R.denom (hu.trans hv.le))]
  have hk : 0 < R.k := kp R.params
  linarith only [mul_pos (mul_pos R.hs hk) (sub_pos.mpr hv)]

lemma arc (hu : R.k ≤ u) :
    0 ≤ R.weight u ∧ 0 < R.X (R.weight u) ∧
    R.err (R.X (R.weight u)) = hi R.params u ∧ R.err (R.Y (R.weight u)) = lo R.params u := by
  have hk : 0 < R.k := kp R.params
  have up := hk.trans_le hu
  have sp := R.hs
  have t := R.denom hu
  have w : 0 ≤ R.weight u := div_nonneg (mul_nonneg sp.le (sub_nonneg.mpr hu)) t.le
  have x : R.X (R.weight u)*(R.k*(1-R.s)+(1+R.s)*u) = 2*R.s*R.k := by
    unfold X weight; field_simp; ring
  have y : R.Y (R.weight u)*(R.k*(1-R.s)+(1+R.s)*u) = 2*R.s*u := by
    unfold Y weight
    rw [add_mul, mul_assoc (1-R.s), div_mul_cancel₀ _ t.ne']
    ring
  have xp : 0 < R.X (R.weight u) := pos_of_mul_pos_left (x.symm ▸ (by positivity : 0 < 2*R.s*R.k)) t.le
  have yp : 0 < R.Y (R.weight u) := pos_of_mul_pos_left (y.symm ▸ (by positivity : 0 < 2*R.s*u)) t.le
  have de : (1-2*R.ζ)*R.δ = R.d*R.s := by unfold d; field_simp
  refine ⟨w,xp,?_,?_⟩
  · rw [err,de,hi]
    change R.ζ+R.d*R.s/R.X (R.weight u) = R.ζ+R.d + R.d*(1-R.s)/2*R.k*(u-R.k)
    rw [show R.X (R.weight u) = _ from (eq_div_iff t.ne').mpr x]
    field_simp
    linarith only [congrArg (· * (R.d*(u-R.k))) R.ks]
  · rw [err,de,lo]
    change R.ζ+R.d*R.s/R.Y (R.weight u) = R.ζ+R.d - R.d*(1-R.s)/2*(1-R.k/u)
    rw [show R.Y (R.weight u) = _ from (eq_div_iff t.ne').mpr y]
    field_simp
    ring

/-- The rational edges of (3) suffice; all other experiments are unrestricted
subject to `Experiment.covered`. -/
def RationalEdges (E : Q → Experiment R.params) : Prop :=
  ∀ t : ℚ, 0 ≤ (t : ℝ) → 0 < R.X t → R.err (R.X t) + R.err (R.Y t) < 1 →
    ∃ l r, ((E l).a = R.err (R.Y t) ∧ (E l).b = R.err (R.X t)) ∧
           ((E r).a = R.err (R.X t) ∧ (E r).b = R.err (R.Y t))

lemma rich {E : Q → Experiment R.params} (edges : R.RationalEdges E) : Rich E := by
  have realize (v : ℝ) (hv : R.k ≤ v) (h : hi R.params v + lo R.params v < 1)
      (t : ℚ) (ht : R.weight v = (t : ℝ)) :
      ∃ l r, ((E l).a = lo R.params v ∧ (E l).b = hi R.params v) ∧
        ((E r).a = hi R.params v ∧ (E r).b = lo R.params v) := by
    obtain ⟨w,x,a,b⟩ := R.arc hv
    rw [ht] at w x a b
    simpa only [a,b] using edges t w x (by rwa [a,b])
  constructor
  · obtain ⟨a,b⟩ := basic R.params
    obtain ⟨l,_,hl,_⟩ := realize R.k le_rfl (by
      change hi R.params R.params.k + lo R.params R.params.k < 1
      linarith [half R.params]) 0 (by simp [weight])
    exact ⟨l,hl.1.trans b,hl.2.trans a⟩
  intro u hu hs ε hε
  have hn := ((kp R.params).trans hu).ne'
  have cont : ContinuousAt (fun x => hi R.params x + lo R.params x) u := by
    unfold hi lo; fun_prop
  have ev := cont.eventually_lt (continuousAt_const (y := (1:ℝ))) hs
  obtain ⟨δ,hd,near⟩ := Metric.eventually_nhds_iff.mp ev
  let z := max R.k (u-min ε δ/2)
  have hz : z < u := max_lt hu (by linarith [lt_min hε hd])
  have hzk : R.k ≤ z := le_max_left _ _
  obtain ⟨t,l,r⟩ := exists_rat_btwn (R.weight_strict hzk hz)
  have cw : ContinuousOn R.weight (Set.Icc z u) := by
    unfold weight
    exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun v hv => (R.denom (hzk.trans hv.1)).ne')
  obtain ⟨v,⟨vz,vu⟩,vt⟩ := intermediate_value_Icc hz.le cw ⟨l.le,r.le⟩
  have c : |v-u| < min ε δ := by
    rw [abs_of_nonpos (sub_nonpos.mpr vu)]
    linarith [(le_max_right R.k (u-min ε δ/2)).trans vz,lt_min hε hd]
  have H := near (y := v) (by rw [Real.dist_eq]; exact (lt_min_iff.mp c).2)
  obtain ⟨i,j,h₁,h₂⟩ := realize v (hzk.trans vz) H t vt
  exact ⟨v,i,j,hzk.trans vz,H,h₁,h₂,(lt_min_iff.mp c).1⟩

theorem rational_two_query {E : Q → Experiment R.params} (F : Laws E) (edges : R.RationalEdges E) :
    sInf (guarantees F) = R.p - R.d/2 * (1-R.s*R.γ-√((1-R.s^2)*(1-R.γ^2))) :=
  R.two_query F (R.rich edges)

/-- Opposite signs in the intervention diamond, smaller absolute gap first. -/
structure Gaps where
  x : ℝ
  y : ℝ
  positive : 0 < x
  sorted : x ≤ y
  diamond : (1-R.s)*x + (1+R.s)*y ≤ 2*R.s
  informative : R.err x + R.err y < 1

lemma err_nonneg (hx : 0 < x) : 0 ≤ R.err x :=
  add_nonneg R.hz (div_nonneg (mul_nonneg (by linarith [R.noise]) R.hd.le) hx.le)

lemma err_anti (hx : 0 < x) (h : x ≤ y) : R.err y ≤ R.err x :=
  add_le_add le_rfl (div_le_div_of_nonneg_left (mul_nonneg (by linarith [R.noise]) R.hd.le) hx h)

/-- Radial projection. The original gaps and the projected pair have equal ratio;
the diamond inequality pays for both coordinates at once. -/
lemma coverage (g : R.Gaps) : ∃ u, R.params.k ≤ u ∧ hi R.params u ≤ R.err g.x ∧
    lo R.params u ≤ R.err g.y := by
  have hx := g.positive
  have hy := hx.trans_le g.sorted
  have hk : 0 < R.k := kp R.params
  let u := R.k*g.y/g.x
  have hu : R.k ≤ u := (le_div_iff₀ hx).mpr (mul_le_mul_of_nonneg_left g.sorted hk.le)
  obtain ⟨_,_,ea,eb⟩ := R.arc hu
  refine ⟨u,hu,?_,?_⟩
  · rw [← ea]
    apply R.err_anti hx
    unfold X weight
    have den := R.denom hu
    apply le_of_mul_le_mul_right _ den
    rw [sub_mul, mul_assoc (1+R.s),div_mul_cancel₀ _ den.ne']
    have e : u*g.x = R.k*g.y := div_mul_cancel₀ _ hx.ne'
    linarith only [congrArg (· * (1+R.s)) e, mul_le_mul_of_nonneg_left g.diamond hk.le]
  · rw [← eb]
    apply R.err_anti hy
    unfold Y weight
    have den := R.denom hu
    apply le_of_mul_le_mul_right _ den
    rw [add_mul R.s, mul_assoc (1-R.s),div_mul_cancel₀ _ den.ne']
    have e : u*g.x = R.k*g.y := div_mul_cancel₀ _ hx.ne'
    linarith only [congrArg (· * (1-R.s)) e, mul_le_mul_of_nonneg_left g.diamond (hk.trans_le hu).le]

/-- One common-law experiment or any informative gap pair, in either orientation.
Queries retain their own identities even when the associated laws coincide. -/
inductive Question where
  | common (a : ℝ) (ha : 0 ≤ a) (ha' : a ≤ 1)
  | tilted (g : R.Gaps) (reflected : Bool)

def experiment : R.Question → Experiment R.params
  | .common a ha ha' => ⟨a,1-a,ha,sub_nonneg.mpr ha',by linarith,Or.inl (by ring)⟩
  | .tilted g false => ⟨R.err g.x,R.err g.y,R.err_nonneg g.positive,
      R.err_nonneg (g.positive.trans_le g.sorted),g.informative.le,Or.inr (by
        obtain ⟨u,hu,a,b⟩ := R.coverage g
        exact ⟨u,hu,Or.inl ⟨a,b⟩⟩)⟩
  | .tilted g true => ⟨R.err g.y,R.err g.x,R.err_nonneg (g.positive.trans_le g.sorted),
      R.err_nonneg g.positive,by linarith [g.informative],Or.inr (by
        obtain ⟨u,hu,a,b⟩ := R.coverage g
        exact ⟨u,hu,Or.inr ⟨b,a⟩⟩)⟩

/-- The entire gap diamond, or any subset containing both rational edges. -/
theorem diamond_two_query (q : Q → R.Question) (F : Laws (R.experiment ∘ q))
    (edges : R.RationalEdges (R.experiment ∘ q)) :
    sInf (guarantees F) = R.p - R.d/2 * (1-R.s*R.γ-√((1-R.s^2)*(1-R.γ^2))) :=
  R.rational_two_query F edges

/-- The hypothesis on rational questions is realizable for every regime. -/
lemma full_edges : R.RationalEdges R.experiment := by
  intro t ht hx h
  let g : R.Gaps := ⟨R.X t,R.Y t,hx,by unfold X Y; linarith,
    by unfold X Y; linarith,h⟩
  exact ⟨.tilted g true, .tilted g false,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

/-- Wrong-action probability w before independent bit corruption. -/
def feasible (x z : ℝ) := ∃ w : ℝ, 0 ≤ w ∧ w ≤ 1 ∧ w*x ≤ R.δ ∧ z = R.ζ+(1-2*R.ζ)*w

lemma endpoint (hx : 0 < x) (he : R.err x < 1-R.ζ) : R.feasible x (R.err x) := by
  have c : 0 < 1-2*R.ζ := by linarith [R.noise]
  have eq : R.err x = R.ζ+(1-2*R.ζ)*(R.δ/x) := by unfold err; rw [mul_div_assoc]
  refine ⟨R.δ/x, (div_pos R.hd hx).le, ?_, (div_mul_cancel₀ _ hx.ne').le, eq⟩
  apply le_of_mul_le_mul_left _ c
  linarith

lemma feasible_bound (hx : 0 < x) (h : R.feasible x a) : 0 ≤ a ∧ a ≤ R.err x := by
  obtain ⟨w,hw,_,reg,rfl⟩ := h
  have c : 0 < 1-2*R.ζ := by linarith [R.noise]
  unfold err
  rw [mul_div_assoc]
  exact ⟨add_nonneg R.hz (mul_nonneg c.le hw),add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ((le_div_iff₀ hx).mpr reg) c.le)⟩

/-- On common questions nature can even send any probability in [0,1]. -/
def legal (world : Bool) : R.Question → ℝ → Prop
  | .common _ _ _, z => 0 ≤ z ∧ z ≤ 1
  | .tilted g flip, z => R.feasible (if world = flip then g.x else g.y) z

lemma legal_endpoint (q : R.Question) : R.legal false q (R.experiment q).a ∧
    R.legal true q (R.experiment q).b := by
  cases q with
  | common a ha ha' => simp only [legal,experiment]; exact ⟨⟨ha,ha'⟩,by constructor <;> linarith⟩
  | tilted g f =>
    have z {x : ℝ} (hx : 0 < x) : R.ζ ≤ R.err x := le_add_of_nonneg_right
      (div_nonneg (mul_nonneg (by linarith [R.noise]) R.hd.le) hx.le)
    have x := g.positive
    have y := x.trans_le g.sorted
    have l := R.endpoint x (by linarith [g.informative,z y])
    have r := R.endpoint y (by linarith [g.informative,z x])
    cases f <;> simp [legal,experiment,l,r]

lemma legal_bound (q : R.Question) (h : (R.experiment q).a + (R.experiment q).b < 1) :
    (R.legal false q a → 0 ≤ a ∧ a ≤ (R.experiment q).a) ∧
    (R.legal true q b → 0 ≤ b ∧ b ≤ (R.experiment q).b) := by
  cases q with
  | common a ha ha' => simp only [experiment] at h; linarith
  | tilted g f =>
    have x := g.positive
    have y := x.trans_le g.sorted
    cases f <;> simp only [legal,experiment,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    · exact ⟨R.feasible_bound x,R.feasible_bound y⟩
    · exact ⟨R.feasible_bound y,R.feasible_bound x⟩

def policies (q : Q → R.Question) : Laws (R.experiment ∘ q) where
  minusSet := {r | ∀ i, R.legal false (q i) (r i)}
  plusSet := {r | ∀ i, R.legal true (q i) (r i)}
  left i := (R.legal_endpoint (q i)).1
  right i := (R.legal_endpoint (q i)).2
  am r hr i h := (R.legal_bound (b := r i) (q i) h).1 (hr i)
  ap r hr i h := (R.legal_bound (a := r i) (q i) h).2 (hr i)

/-- Equation (4) for the entire ordered diamond with fixed per-question regret
policies, with no richness or endpoint assumptions left to discharge. -/
theorem full_diamond : sInf (guarantees (R.policies id)) =
    R.p - R.d/2 * (1-R.s*R.γ-√((1-R.s^2)*(1-R.γ^2))) :=
  R.diamond_two_query id (R.policies id) R.full_edges

/-- The four diamond vertices: the two constants, witness and its reflection.
Represent a rational mixture by their weights. -/
def RationalQuestion : R.Question → Prop
  | .common _ _ _ => True
  | .tilted g _ => ∃ a b c d : ℚ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d ∧ a+b+c+d = 1 ∧
      -g.x = (a:ℝ)-b-R.s*c+R.s*d ∧ g.y = (a:ℝ)-b+R.s*c-R.s*d

lemma pin_edges : R.RationalEdges (R.experiment ∘ (Subtype.val : {q // R.RationalQuestion q} → _)) := by
  intro t ht hx h
  let g : R.Gaps := ⟨R.X t,R.Y t,hx,by unfold X Y; linarith,
    by unfold X Y; linarith,h⟩
  have t₁ : (t:ℝ) ≤ 1 := by
    unfold X at hx
    linarith [R.small,mul_nonneg R.hs.le ht]
  have legalPin (f : Bool) : R.RationalQuestion (.tilted g f) := by
    refine ⟨t,0,1-t,0,by exact_mod_cast ht,le_rfl,sub_nonneg.mpr (by exact_mod_cast t₁),le_rfl,
      by ring,?_,?_⟩ <;> simp [g,X,Y] <;> ring
  exact ⟨⟨_,legalPin true⟩,⟨_,legalPin false⟩,⟨rfl,rfl⟩,⟨rfl,rfl⟩⟩

/-- The same infimum for rational vertex mixtures, including all interior points
of this rational menu. Reflection exchanges the two signs and world labels. -/
theorem rational_diamond :
    sInf (guarantees (R.policies (Subtype.val : {q // R.RationalQuestion q} → _))) =
    R.p - R.d/2 * (1-R.s*R.γ-√((1-R.s^2)*(1-R.γ^2))) :=
  R.diamond_two_query _ (R.policies _) R.pin_edges

end Regime
end Recovery
#print axioms Recovery.Regime.diamond_two_query
#print axioms Recovery.Regime.full_diamond
#print axioms Recovery.Regime.rational_diamond
