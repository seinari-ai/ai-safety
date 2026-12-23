import Unlearning.Dynamics

/-! Two trainable layers. Push the first layer updates to preactivations before
bounding them. The same rate applies to both layers. Intervals include all ReLU
pattern changes, with backpropagation slope zero at zero. -/
noncomputable section
namespace Unlearning.Recovery
open Finset

structure Box where
  lo : ℝ
  hi : ℝ

def Holds (a : Box) (x : ℝ) := a.lo ≤ x ∧ x ≤ a.hi

def point (x : ℝ) : Box := ⟨x,x⟩
theorem exactPt (x : ℝ) : Holds (point x) x := ⟨le_rfl, le_rfl⟩

def slope (x : ℝ) : ℝ := if 0 < x then 1 else 0

def mulB (a b : Box) : Box :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
    max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

variable {a b : Box} {x y : ℝ}

private theorem scale (h : Holds b y) (r : ℝ) :
    min (r*b.lo) (r*b.hi) ≤ r*y ∧ r*y ≤ max (r*b.lo) (r*b.hi) := by
  rcases le_total 0 r with hr|hr
  · exact ⟨min_le_of_left_le (mul_le_mul_of_nonneg_left h.1 hr),
      le_max_of_le_right (mul_le_mul_of_nonneg_left h.2 hr)⟩
  exact ⟨min_le_of_right_le (mul_le_mul_of_nonpos_left h.2 hr),
    le_max_of_le_left (mul_le_mul_of_nonpos_left h.1 hr)⟩

theorem Holds.mul (ha : Holds a x) (hb : Holds b y) : Holds (mulB a b) (x*y) := by
  have f := scale ha y
  rw [mul_comm y a.lo, mul_comm y a.hi, mul_comm y x] at f
  exact ⟨(min_le_min (scale hb a.lo).1 (scale hb a.hi).1).trans f.1,
    f.2.trans (max_le_max (scale hb a.lo).2 (scale hb a.hi).2)⟩

def subB (a b : Box) : Box := ⟨a.lo-b.hi,a.hi-b.lo⟩
theorem Holds.sub (ha : Holds a x) (hb : Holds b y) : Holds (subB a b) (x-y) :=
  ⟨sub_le_sub ha.1 hb.2, sub_le_sub ha.2 hb.1⟩

def actB (a : Box) : Box := ⟨max 0 a.lo, max 0 a.hi⟩
def gateB (a : Box) : Box := ⟨slope a.lo, slope a.hi⟩
theorem Holds.act (ha : Holds a x) : Holds (actB a) (max 0 x) :=
  ⟨max_le_max le_rfl ha.1, max_le_max le_rfl ha.2⟩

theorem Holds.gate (ha : Holds a x) : Holds (gateB a) (slope x) := by
  have mono : Monotone slope := by
    intro r s h
    unfold slope
    split_ifs <;> linarith
  exact ⟨mono ha.1, mono ha.2⟩

variable {I J C P B : Type} [Fintype J] [Fintype C] [Fintype P] [Fintype B]

def sumB (f : J → Box) : Box := ⟨∑ j, (f j).lo, ∑ j, (f j).hi⟩
theorem sum_ok {f : J → Box} {g : J → ℝ} (h : ∀ j, Holds (f j) (g j)) :
    Holds (sumB f) (∑ j, g j) :=
  ⟨sum_le_sum fun j _ => (h j).1, sum_le_sum fun j _ => (h j).2⟩

/-- Rows index the union of update and evaluation examples. -/
structure State (I J C A : Type) where
  z : I → J → A
  v : J → C → A

def Covers (a : State I J C Box) (x : State I J C ℝ) :=
  (∀ i j, Holds (a.z i j) (x.z i j)) ∧ (∀ j c, Holds (a.v j c) (x.v j c))

def logit (x : State I J C ℝ) (i : I) (c : C) := ∑ j, max 0 (x.z i j) * x.v j c
def logitsB (a : State I J C Box) (i : I) (c : C) :=
  sumB fun j => mulB (actB (a.z i j)) (a.v j c)

omit [Fintype C] in
theorem logit_ok {a : State I J C Box} {x : State I J C ℝ} (h : Covers a x) (i : I) (c : C) :
    Holds (logitsB a i c) (logit x i c) :=
  sum_ok fun j => (h.1 i j).act.mul (h.2 j c)

structure Batch (I B C : Type) where
  row : B → I
  label : B → C → ℝ

def err (d : Batch I B C) (x : State I J C ℝ) (b : B) (c : C) :=
  logit x (d.row b) c - d.label b c

def back (d : Batch I B C) (x : State I J C ℝ) (b : B) (j : J) :=
  (∑ c, err d x b c * x.v j c) * slope (x.z (d.row b) j)

def liftState (X : I → P → ℝ) (W : P → J → ℝ) (V : J → C → ℝ) : State I J C ℝ :=
  ⟨fun i j => ∑ p, X i p * W p j, V⟩

/-- Rate `r` here multiplies the sum loss. Use η / batch size for a mean. -/
def trainW (X : I → P → ℝ) (d : Batch I B C) (W : P → J → ℝ) (V : J → C → ℝ)
    (r : ℝ) (p : P) (j : J) :=
  W p j - r * ∑ b, X (d.row b) p * back d (liftState X W V) b j

def trainV (d : Batch I B C) (x : State I J C ℝ) (r : ℝ) (j : J) (c : C) :=
  x.v j c - r * ∑ b, max 0 (x.z (d.row b) j) * err d x b c

def gram (X : I → P → ℝ) (i k : I) := ∑ p, X i p * X k p

def step (K : I → I → ℝ) (d : Batch I B C) (x : State I J C ℝ) (r : ℝ) : State I J C ℝ :=
  ⟨fun i j => x.z i j - r * ∑ b, K i (d.row b) * back d x b j, trainV d x r⟩

theorem commute (X : I → P → ℝ) (d : Batch I B C) (W : P → J → ℝ) (V : J → C → ℝ) (r : ℝ) :
    liftState X (trainW X d W V r) (trainV d (liftState X W V) r) =
      step (gram X) d (liftState X W V) r := by
  unfold step liftState
  congr 1
  funext i j
  simp only [trainW, gram, mul_sub, sum_sub_distrib, mul_sum, sum_mul, liftState]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro p _
  ring

def bound (K : I → I → ℝ) (d : Batch I B C) (a : State I J C Box) (r : Box) : State I J C Box :=
  let D := fun b c => subB (logitsB a (d.row b) c) (point (d.label b c))
  let F := fun b j => mulB (sumB fun c => mulB (D b c) (a.v j c)) (gateB (a.z (d.row b) j))
  ⟨fun i j => subB (a.z i j) (mulB r (sumB fun b => mulB (point (K i (d.row b))) (F b j))),
   fun j c => subB (a.v j c) (mulB r (sumB fun b => mulB (actB (a.z (d.row b) j)) (D b c)))⟩

theorem sound (K : I → I → ℝ) (d : Batch I B C) {a : State I J C Box} {x : State I J C ℝ}
    (h : Covers a x) {r : Box} {t : ℝ} (hr : Holds r t) :
    Covers (bound K d a r) (step K d x t) := by
  have e := fun b c => (logit_ok h (d.row b) c).sub (exactPt (d.label b c))
  exact ⟨fun i j => (h.1 i j).sub (hr.mul (sum_ok fun b => (exactPt _).mul
    ((sum_ok fun c => (e b c).mul (h.2 j c)).mul (h.1 (d.row b) j).gate))),
    fun j c => (h.2 j c).sub (hr.mul (sum_ok fun b => (h.1 (d.row b) j).act.mul (e b c)))⟩

theorem trajectory (K : I → I → ℝ) (d : ℕ → Batch I B C) (a : ℕ → State I J C Box)
    (x : ℕ → State I J C ℝ) (r : ℕ → Box) (t : ℕ → ℝ) (h : Covers (a 0) (x 0))
    (ha : ∀ n, a (n+1) = bound K (d n) (a n) (r n))
    (hx : ∀ n, x (n+1) = step K (d n) (x n) (t n))
    (hr : ∀ n, Holds (r n) (t n)) (n : ℕ) : Covers (a n) (x n) := by
  induction n with
  | zero => exact h
  | succ n ih => rw [ha, hx]; exact sound K _ ih (hr n)

open scoped Classical in
theorem counts {a : State I J C Box} {x : State I J C ℝ} (h : Covers a x)
    (S : Finset I) (y pred : I → C) (top : ∀ i c, logit x i c ≤ logit x i (pred i)) :
    (S.filter fun i => ∀ c, c ≠ y i → (logitsB a i c).hi < (logitsB a i (y i)).lo).card ≤
      (S.filter fun i => pred i = y i).card ∧
    (S.filter fun i => pred i = y i).card ≤
      (S.filter fun i => ∀ c, (logitsB a i c).lo ≤ (logitsB a i (y i)).hi).card := by
  constructor <;> apply card_le_card <;> intro i hi <;>
    obtain ⟨mem, ok⟩ := mem_filter.mp hi <;> refine mem_filter.mpr ⟨mem, ?_⟩
  · by_contra ne
    exact (ok (pred i) ne).not_ge ((logit_ok h i _).1.trans ((top i _).trans (logit_ok h i _).2))
  · intro c
    rw [← ok]
    exact (logit_ok h i _).1.trans ((top i _).trans (logit_ok h i _).2)

open scoped Classical

/-- Finite hypothesis cell `S` after seeing released weights and training labels.
For each evaluation point maximize posterior count over feasible logits, before
summing. Each rate box may have a different maximizing class. -/
def posterior {Ω : Type} (S : Finset Ω) (label : Ω → I → C) (i : I) (c : C) :=
  (S.filter fun w => label w i = c).card

def candidates (a : State I J C Box) (i : I) : Finset C :=
  univ.filter fun c => ∀ b, (logitsB a i b).lo ≤ (logitsB a i c).hi

theorem joint {Ω : Type} (S : Finset Ω) (label : Ω → I → C) (test : Finset I)
    {a : State I J C Box} {x : State I J C ℝ} (h : Covers a x)
    (pred : I → C) (top : ∀ i c, logit x i c ≤ logit x i (pred i)) :
    ∑ w ∈ S, (test.filter fun i => label w i = pred i).card ≤
      ∑ i ∈ test, (candidates a i).sup (posterior S label i) := by
  have eq : ∀ w, (test.filter fun i => label w i = pred i).card =
      ∑ i ∈ test, if label w i = pred i then 1 else 0 := by intro w; simp
  simp_rw [eq]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  have mem : pred i ∈ candidates a i := mem_filter.mpr ⟨mem_univ _, fun c =>
    (logit_ok h i _).1.trans ((top i _).trans (logit_ok h i _).2)⟩
  simpa [posterior] using (le_sup (f := posterior S label i) mem)

end Unlearning.Recovery
