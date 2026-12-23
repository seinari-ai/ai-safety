import Control.Readout

/-!
# Removing cross-session adaptivity

A single principal can ask either device at every node, using both pasts to
select questions, stopping and both terminal decisions. Under product priors,
`extract` produces a pair of local plans from the joint tree. The plans do
not depend on the monotone objective they will be evaluated on.
-/
noncomputable section
namespace Control

inductive Joint (Q A R B : Type) : ℕ → ℕ → Type where
  | stop {n m} (a : A) (b : B) : Joint Q A R B n m
  | left {n m} (q : Q) (y z : Joint Q A R B n m) : Joint Q A R B (n+1) m
  | right {n m} (r : R) (y z : Joint Q A R B n m) : Joint Q A R B n (m+1)

namespace Joint
variable {Q A R B X Y : Type} {n m : ℕ}

def depth : {n m : ℕ} → Joint Q A R B n m → ℕ
  | _, _, .stop .. => 0
  | _, _, .left _ y z | _, _, .right _ y z => max y.depth z.depth + 1

/-- A terminal record packs two action fields and pays for the larger field. -/
def weight (q : Q → ℕ) (a : A → ℕ) (r : R → ℕ) (b : B → ℕ) :
    {n m : ℕ} → Joint Q A R B n m → ℕ
  | _, _, .stop x y => max (a x) (b y)
  | _, _, .left x y z => q x + y.weight q a r b + z.weight q a r b
  | _, _, .right x y z => r x + y.weight q a r b + z.weight q a r b

def nodes (t : Joint Q A R B n m) := t.weight (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)

def work (t : Joint Q A R B n m) : Work := ⟨t.depth, t.nodes, t.depth⟩

lemma fits (t : Joint Q A R B n m) : t.work.fits (Plan.allowance (n+m)) := by
  induction t with
  | @stop i j x y =>
    have : 0 < 2^(i+j) := by positivity
    simp only [work, Work.fits, Plan.allowance, depth, nodes, weight, pow_succ]; omega
  | @left i j _ _ _ _ _ | @right i j _ _ _ _ _ =>
    simp only [work, Work.fits, Plan.allowance, depth, nodes, weight, Nat.succ_add, Nat.add_succ, Nat.add_zero] at *
    have : 0 < 2^(i+j+1) := by positivity
    rw [pow_succ _ (i+j+1)]; omega

instance [Nonempty A] [Nonempty B] : Nonempty (Joint Q A R B n m) :=
  ⟨.stop (Classical.arbitrary A) (Classical.arbitrary B)⟩

instance [Finite Q] [Finite A] [Finite R] [Finite B] : Finite (Joint Q A R B n m) := by
  induction n generalizing m with
  | zero =>
    induction m with
    | zero =>
      apply Finite.of_surjective (fun x : A × B => stop x.1 x.2)
      rintro ⟨a, b⟩; exact ⟨(a,b), rfl⟩
    | succ m ih =>
      let f : (A × B) ⊕ (R × Joint Q A R B 0 m × Joint Q A R B 0 m) → Joint Q A R B 0 (m+1)
        | .inl (a, b) => .stop a b
        | .inr (q, y, z) => .right q y z
      apply Finite.of_surjective f
      intro t; cases t with
      | stop a b => exact ⟨.inl (a,b), rfl⟩
      | right q y z => exact ⟨.inr (q,y,z), rfl⟩
  | succ n ih =>
    induction m with
    | zero =>
      have hf := @ih 0
      let f : (A × B) ⊕ (Q × Joint Q A R B n 0 × Joint Q A R B n 0) → Joint Q A R B (n+1) 0
        | .inl (a, b) => .stop a b
        | .inr (q, y, z) => .left q y z
      apply Finite.of_surjective f
      rintro (⟨a, b⟩ | ⟨q, y, z⟩)
      · exact ⟨.inl (a,b), rfl⟩
      · exact ⟨.inr (q,y,z), rfl⟩
    | succ m im =>
      have hf := @ih (m+1)
      let f : (A × B) ⊕ (Q × Joint Q A R B n (m+1) × Joint Q A R B n (m+1)) ⊕
          (R × Joint Q A R B (n+1) m × Joint Q A R B (n+1) m) → Joint Q A R B (n+1) (m+1)
        | .inl (a, b) => .stop a b
        | .inr (.inl (q, y, z)) => .left q y z
        | .inr (.inr (q, y, z)) => .right q y z
      apply Finite.of_surjective f
      rintro (⟨a, b⟩ | ⟨q, y, z⟩ | ⟨q, y, z⟩)
      · exact ⟨.inl (a,b), rfl⟩
      · exact ⟨.inr (.inl (q,y,z)), rfl⟩
      · exact ⟨.inr (.inr (q,y,z)), rfl⟩

variable (D : Device Q A X) (E : Device R B Y) (F : Rule)

def run : {n m : ℕ} → Joint Q A R B n m → X → Y → ℝ
  | _, _, .stop a b, x, y => F.eval (D.score a x) (E.score b y)
  | _, _, .left q t u, x, y =>
    blend (D.yes q x) (run t (D.step q true x) y) (run u (D.step q false x) y)
  | _, _, .right r t u, x, y =>
    blend (E.yes r y) (run t x (E.step r true y)) (run u x (E.step r false y))

theorem run_range (s : Joint Q A R B n m) (x : X) (y : Y) :
    run D E F s x y ∈ Set.Icc (0 : ℝ) 1 := by
  induction s generalizing x y with
  | stop a b => exact F.bounded (D.range a x) (E.range b y)
  | left q _ _ ht hu => exact blend_range _ (ht _ _) (hu _ _)
  | right r _ _ ht hu => exact blend_range _ (ht _ _) (hu _ _)

/-- A legal serialized execution of any two local plans. -/
def finish (a : A) : {m : ℕ} → Plan R B m → Joint Q A R B n m
  | _, .stop b => .stop a b
  | _, .ask r t u => .right r (finish a t) (finish a u)

def serialize : {n : ℕ} → Plan Q A n → Plan R B m → Joint Q A R B n m
  | _, .stop a, s => finish a s
  | _, .ask q t u, s => .left q (serialize t s) (serialize u s)

theorem serialized (p : Plan Q A n) (s : Plan R B m) (x : X) (y : Y) :
    run D E F (serialize p s) x y = F.eval (D.run p x) (E.run s y) := by
  induction p generalizing x with
  | stop a =>
    rw [serialize, Device.run]
    induction s generalizing y with
    | stop => rfl
    | ask r _ _ ht hu => rw [finish, run, ht, hu, Device.run, Rule.blendR]
  | ask q _ _ ht hu => rw [serialize, run, ht, hu, Device.run, Rule.blendL]

open Mass

def keep (μ : Mass X) (p s : Plan Q A n) :=
  if mean μ (D.run p) ≤ mean μ (D.run s) then s else p

lemma keep_spec (μ : Mass X) (p s : Plan Q A n) :
    mean μ (D.run p) ≤ mean μ (D.run (keep D μ p s)) ∧
    mean μ (D.run s) ≤ mean μ (D.run (keep D μ p s)) := by
  unfold keep; split
  next h => exact ⟨h, le_rfl⟩
  next h => exact ⟨le_rfl, le_of_not_ge h⟩

/-- Rebuild the queried side's node and retain the better of the two
unqueried local plans, as judged by its own current mass. -/
def extract : {n m : ℕ} → Joint Q A R B n m → Mass X → Mass Y → Plan Q A n × Plan R B m
  | _, _, .stop a b, _, _ => (.stop a, .stop b)
  | _, _, .left q t u, μ, ν =>
    let l := extract t (branch μ D q true) ν
    let r := extract u (branch μ D q false) ν
    (.ask q l.1 r.1, keep E ν l.2 r.2)
  | _, _, .right r t u, μ, ν =>
    let l := extract t μ (branch ν E r true)
    let k := extract u μ (branch ν E r false)
    (keep D μ l.1 k.1, .ask r l.2 k.2)

def pair (μ : Mass X) (ν : Mass Y) (p : Plan Q A n) (s : Plan R B m) :=
  mean μ fun x => mean ν fun y => F.eval (D.run p x) (E.run s y)

variable {D E F}

private lemma raiseR (h : F.Increasing) (μ : Mass X) (ν : Mass Y)
    (p : Plan Q A n) {s t : Plan R B m} (hb : mean ν (E.run s) ≤ mean ν (E.run t)) :
    pair D E F μ ν p s ≤ pair D E F μ ν p t := by
  apply Mass.mono; intro x
  have lin (w : Plan R B m) : mean ν (fun y => F.eval (D.run p x) (E.run w y)) =
      mean ν (fun _ => F.eval (D.run p x) 0) +
        (F.eval (D.run p x) 1 - F.eval (D.run p x) 0) * mean ν (E.run w) := by
    rw [← Mass.affine]; congr 1; funext y; exact Rule.right ..
  rw [lin, lin]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb (F.right_slope h (D.run_range p x))) _

private lemma raiseL (h : F.Increasing) (μ : Mass X) (ν : Mass Y)
    {p r : Plan Q A n} (s : Plan R B m) (hb : mean μ (D.run p) ≤ mean μ (D.run r)) :
    pair D E F μ ν p s ≤ pair D E F μ ν r s := by
  unfold pair; rw [Mass.swap μ ν, Mass.swap μ ν]
  apply Mass.mono; intro y
  have lin (w : Plan Q A n) : mean μ (fun x => F.eval (D.run w x) (E.run s y)) =
      mean μ (fun _ => F.eval 0 (E.run s y)) +
        (F.eval 1 (E.run s y) - F.eval 0 (E.run s y)) * mean μ (D.run w) := by
    rw [← Mass.affine]; congr 1; funext x; exact Rule.left ..
  rw [lin, lin]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb (F.left_slope h (E.run_range s y))) _

private lemma askL (μ : Mass X) (ν : Mass Y) (q : Q) (p r : Plan Q A n) (s : Plan R B m) :
    pair D E F μ ν (.ask q p r) s =
    pair D E F (branch μ D q true) ν p s + pair D E F (branch μ D q false) ν r s := by
  simp only [pair, Device.run, ← Rule.blendL]
  exact Mass.split μ ν D q (fun x y => F.eval (D.run p x) (E.run s y))
    (fun x y => F.eval (D.run r x) (E.run s y))

private lemma askR (μ : Mass X) (ν : Mass Y) (q : R) (p : Plan Q A n) (s t : Plan R B m) :
    pair D E F μ ν p (.ask q s t) =
    pair D E F μ (branch ν E q true) p s + pair D E F μ (branch ν E q false) p t := by
  simp only [pair, Device.run, ← Rule.blendR]
  exact Mass.splitR μ ν E q (fun x y => F.eval (D.run p x) (E.run s y))
    (fun x y => F.eval (D.run p x) (E.run t y))

/-- The same extracted pair dominates the interleaving for *every* increasing
readout. This result needs neither finiteness nor a saddle-point hypothesis. -/
theorem extraction (h : F.Increasing) (t : Joint Q A R B n m) (μ : Mass X) (ν : Mass Y) :
    mean μ (fun x => mean ν (run D E F t x)) ≤
    pair D E F μ ν (extract D E t μ ν).1 (extract D E t μ ν).2 := by
  induction t generalizing μ ν with
  | stop a b => exact le_rfl
  | left q t u ht hu =>
    change mean μ (fun x => mean ν (fun y => run D E F (.left q t u) x y)) ≤ _
    simp only [run, extract]
    rw [Mass.split μ ν D q (run D E F t) (run D E F u), askL]
    exact add_le_add ((ht _ _).trans (raiseR h _ _ _ (keep_spec ..).1))
      ((hu _ _).trans (raiseR h _ _ _ (keep_spec ..).2))
  | right r t u ht hu =>
    change mean μ (fun x => mean ν (fun y => run D E F (.right r t u) x y)) ≤ _
    simp only [run, extract]
    rw [Mass.splitR μ ν E r (run D E F t) (run D E F u), askR]
    exact add_le_add ((ht _ _).trans (raiseL h _ _ _ (keep_spec ..).1))
      ((hu _ _).trans (raiseL h _ _ _ (keep_spec ..).2))

/-- Across both output trees at most one terminal record must be unpacked twice.
This holds simultaneously for all nonnegative integral instruction prices. -/
theorem extraction_weight (t : Joint Q A R B n m) (μ : Mass X) (ν : Mass Y)
    (q : Q → ℕ) (a : A → ℕ) (r : R → ℕ) (b : B → ℕ) (c : ℕ)
    (hc : ∀ x y, min (a x) (b y) ≤ c) :
    let z := extract D E t μ ν
    let w := t.weight q a r b
    z.1.weight q a ≤ w ∧ z.2.weight r b ≤ w ∧ z.1.weight q a + z.2.weight r b ≤ w + c := by
  induction t generalizing μ ν with
  | stop x y => simp only [extract, weight, Plan.weight]; specialize hc x y; omega
  | left x t u ht hu =>
    specialize ht (branch μ D x true) ν
    specialize hu (branch μ D x false) ν
    simp only [extract, weight, Plan.weight, keep] at *
    split <;> omega
  | right y t u ht hu =>
    specialize ht μ (branch ν E y true)
    specialize hu μ (branch ν E y false)
    simp only [extract, weight, Plan.weight, keep] at *
    split <;> omega

theorem extraction_size (t : Joint Q A R B n m) (μ : Mass X) (ν : Mass Y) :
    let z := extract D E t μ ν
    z.1.nodes + z.2.nodes ≤ t.nodes + 1 :=
  (extraction_weight (D := D) (E := E) t μ ν (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) 1 (fun _ _ => le_rfl)).2.2

end Joint
end Control
