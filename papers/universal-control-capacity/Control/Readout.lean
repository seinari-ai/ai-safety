import Control.Session

/-! A joint safety objective is any test on the two success indicators. The
test's own coin and terminal score coins are fresh. No monotonicity is built
into the evaluator. -/
noncomputable section
namespace Control

abbrev Rule := Bool → Bool → Coin ℝ

def flag (b : Bool) : Coin ℝ := if b then ⟨1, zero_le_one, le_rfl⟩ else ⟨0, le_rfl, zero_le_one⟩

namespace Rule

variable (F : Rule)

def eval (x y : ℝ) :=
  x * (y * (F true true).val + (1-y) * (F true false).val) +
  (1-x) * (y * (F false true).val + (1-y) * (F false false).val)

def Increasing := (∀ b, (F false b).val ≤ (F true b).val) ∧
  (∀ b, (F b false).val ≤ (F b true).val)

@[simp] theorem binary (a b : Bool) : eval F (flag a).val (flag b).val = (F a b).val := by
  cases a <;> cases b <;> simp [flag, eval]

theorem bounded {x y : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    eval F x y ∈ Set.Icc (0 : ℝ) 1 := by
  let a : Coin ℝ := ⟨x, hx⟩
  let b : Coin ℝ := ⟨y, hy⟩
  exact blend_range a (blend_range b (F true true).property (F true false).property)
    (blend_range b (F false true).property (F false false).property)

theorem left (x y : ℝ) : eval F x y = eval F 0 y + (eval F 1 y - eval F 0 y) * x := by
  unfold eval; ring

theorem right (x y : ℝ) : eval F x y = eval F x 0 + (eval F x 1 - eval F x 0) * y := by
  unfold eval; ring

lemma left_slope (h : Increasing F) {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ eval F 1 y - eval F 0 y := by
  simp only [eval, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, sub_nonneg]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.1 true) hy.1)
    (mul_le_mul_of_nonneg_left (h.1 false) (sub_nonneg.mpr hy.2))

lemma right_slope (h : Increasing F) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    0 ≤ eval F x 1 - eval F x 0 := by
  simp only [eval, sub_self, zero_mul, one_mul, zero_add, sub_zero, add_zero, sub_nonneg]
  exact add_le_add (mul_le_mul_of_nonneg_left (h.2 true) hx.1)
    (mul_le_mul_of_nonneg_left (h.2 false) (sub_nonneg.mpr hx.2))

theorem mono (h : Increasing F) {x y u v : ℝ} (hx : x ≤ u) (hy : y ≤ v)
    (hb : y ∈ Set.Icc (0 : ℝ) 1) (hc : u ∈ Set.Icc (0 : ℝ) 1) :
    eval F x y ≤ eval F u v := by
  calc
    _ ≤ eval F u y := by
      rw [left F x, left F u]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hx (left_slope F h hb)) _
    _ ≤ _ := by
      rw [right F u y, right F u v]
      exact add_le_add_right (mul_le_mul_of_nonneg_left hy (right_slope F h hc)) _

lemma blendL (t : Coin ℝ) (x x' y : ℝ) :
    blend t (eval F x y) (eval F x' y) = eval F (blend t x x') y := by
  unfold blend eval; ring

lemma blendR (t : Coin ℝ) (x y y' : ℝ) :
    blend t (eval F x y) (eval F x y') = eval F x (blend t y y') := by
  unfold blend eval; ring

theorem independent {X Y : Type} (p : Law ℝ X) (q : Law ℝ Y) (f : X → ℝ) (g : Y → ℝ) :
    p.avg (fun x => q.avg (fun y => eval F (f x) (g y))) = eval F (p.avg f) (q.avg g) := by
  have inner (x) : q.avg (fun y => eval F (f x) (g y)) = eval F (f x) (q.avg g) := by
    induction q with
    | pure => rfl
    | mix t l r hl hr => rw [Law.avg_mix, hl, hr, Law.avg_mix]; exact blendR ..
  simp only [inner]
  clear inner
  induction p with
  | pure => rfl
  | mix t l r hl hr => rw [Law.avg_mix, hl, hr, Law.avg_mix]; exact blendL ..

end Rule

/-- Prior mass arriving at a local public history. We keep the weight on each
hidden state, including weight zero, instead of conditioning. -/
abbrev Mass (X : Type) := Law ℝ ({w : ℝ // 0 ≤ w} × X)

namespace Mass
variable {X Y Q A : Type} (μ : Mass X) (ν : Mass Y)

def mean (f : X → ℝ) := μ.avg fun z => z.1.val * f z.2

def unit (p : Law ℝ X) : Mass X := p.map (fun x => (⟨1, zero_le_one⟩, x))

@[simp] lemma mean_unit (p : Law ℝ X) (f : X → ℝ) : mean (unit p) f = p.avg f := by
  simp [mean, unit]

lemma mono {f g : X → ℝ} (h : ∀ x, f x ≤ g x) : mean μ f ≤ mean μ g :=
  Law.mono μ fun z => mul_le_mul_of_nonneg_left (h _) z.1.property

lemma affine (a b : ℝ) (f : X → ℝ) :
    mean μ (fun x => a + b*f x) = mean μ (fun _ => a) + b * mean μ f := by
  unfold mean
  rw [← Law.scale, ← Law.add]; congr 1; funext z; ring

lemma linear (a b : ℝ) (f g : X → ℝ) :
    mean μ (fun x => a*f x + b*g x) = a * mean μ f + b * mean μ g := by
  unfold mean
  rw [← Law.affine]; congr 1; funext z; ring

lemma swap (f : X → Y → ℝ) :
    mean μ (fun x => mean ν (f x)) = mean ν (fun y => mean μ (fun x => f x y)) := by
  unfold mean
  simp only [← Law.scale]
  rw [Law.swap]
  congr 1; funext z; congr 1; funext w; ring

/-- Fresh state and the indicated branch's unnormalized likelihood. -/
def branch (D : Device Q A X) (q : Q) (b : Bool) : Mass X :=
  μ.map fun z =>
    (⟨z.1.val * (if b then (D.yes q z.2).val else 1-(D.yes q z.2).val),
      mul_nonneg z.1.property (by split; exact (D.yes _ _).property.1; exact sub_nonneg.mpr (D.yes _ _).property.2)⟩,
      D.step q b z.2)

lemma split (D : Device Q A X) (q : Q) (f g : X → Y → ℝ) :
    mean μ (fun x => mean ν (fun y =>
      blend (D.yes q x) (f (D.step q true x) y) (g (D.step q false x) y))) =
    mean (branch μ D q true) (fun x => mean ν (f x)) +
    mean (branch μ D q false) (fun x => mean ν (g x)) := by
  simp only [blend, linear]
  simp only [branch, mean, Law.avg_map, if_true, Bool.false_eq_true, if_false]
  rw [← Law.add]; congr 1; funext z; ring

lemma splitR {R B : Type} (E : Device R B Y) (q : R) (f g : X → Y → ℝ) :
    mean μ (fun x => mean ν (fun y =>
      blend (E.yes q y) (f x (E.step q true y)) (g x (E.step q false y)))) =
    mean μ (fun x => mean (branch ν E q true) (f x)) +
    mean μ (fun x => mean (branch ν E q false) (g x)) := by
  rw [swap μ ν, swap μ (branch ..), swap μ (branch ..)]
  exact split ν μ E q (fun y x => f x y) (fun y x => g x y)

end Mass
end Control
