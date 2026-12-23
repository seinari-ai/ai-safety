import Pure.TransportCompensated
import Pure.TransportRetained

/-! Fix independent feedback, reference and survivor tapes before adaptive sampling. -/
namespace TransportGame.Pool.Physical
open Finset Crossing Threshold Compensated
open scoped Classical
noncomputable section
variable {G D : Type} [Fintype G] [Fintype D] {M H n : ℕ}

structure Aux (D : Type) (n : ℕ) where
  ref : D → Word (n+1)
  feedback : ℕ → D
  reserve : ℕ → D → ℕ

def gradAt (e : Aux D n) (a : D) := grad (cnt (e.ref a))

def seen : Clock.History G D → D → ℕ
  | [], _ => 0
  | none :: h, a => seen h a
  | some (_,b) :: h, a => seen h a + if a=b then 1 else 0

def values (e : Aux D n) (h : Clock.History G D) (a : D) := seen h a + e.reserve h.length a

def gain (e : Aux D n) (h : Clock.History G D) : Option (G × D) → ℝ
  | none => 0
  | some (_,a) => gradAt e a (values e h a) - gradAt e (e.feedback h.length) (values e h (e.feedback h.length))

def weight (M : ℕ) (P : G → D → ℝ) (p : Clock.History G D → G → ℝ) (h : Clock.History G D) : Option (G × D) → ℝ
  | none => 1-1/(M:ℝ)
  | some (g,a) => p h g * P g a / M

variable {P : G → D → ℝ} {p : Clock.History G D → G → ℝ}

theorem compile (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
    (M : ℕ) (f : Clock.History G D → ℝ) (k : ℕ) (h : Clock.History G D) :
    Clock.physical M P p f k h = tree (weight M P p) f k h := by
  induction k generalizing h with
  | zero => rfl
  | succ k ih =>
    rw [Clock.physical,tree,Fintype.sum_option,Clock.step]; simp only [weight,ih,Fintype.sum_prod_type]
    congr 1; rw [sum_comm]; apply sum_congr rfl; intro a _; unfold avg; rw [mul_sum]; apply sum_congr rfl; intro g _
    rw [← Clock.label_mass hp hP h a g]; ring

theorem endpoint (p : ℝ) (x : D → Bin n) (V N : D → ℕ) :
    energy (fun a => grad (cnt (x a).1)) (fun a => prior (x a).2 (N a)) -
      energy (fun a => grad (cnt (x a).1)) (fun a => prior (x a).2 (V a)) =
      2 * (∑ a, Crossing.score p (V a) (x a) (N a)) +
        (∑ a, noise (2*p) (grad (cnt (x a).1)) (x a).2 (N a)) -
         ∑ a, noise (2*p) (grad (cnt (x a).1)) (x a).2 (V a) := by
  unfold energy; rw [mul_sum,← sum_add_distrib,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl; intro a _; unfold noise primitive Crossing.score; ring

#print axioms compile
#print axioms endpoint

variable (e : Aux D n) (h : Clock.History G D)
def potential (h : Clock.History G D) := energy (gradAt e) (values e h)

omit [Fintype G] in
theorem stay (hs : e.reserve (h.length+1) = e.reserve h.length) :
    Compensated.jump (potential e) (gain e) h none = 0 := by
  have eq : values e (none::h) = values e h := by ext; simp [values,seen,hs]
  simp [Compensated.jump,potential,eq,gain]

omit [Fintype G] in
theorem arrive (hs : e.reserve (h.length+1) = e.reserve h.length) (g : G) (a : D) :
    Compensated.jump (potential e) (gain e) h (some (g,a)) = gradAt e (e.feedback h.length) (values e h (e.feedback h.length)) := by
  have eq : values e (some (g,a)::h) = Function.update (values e h) a (values e h a + 1) := by
    funext i; by_cases hi : i = a
    · subst i; simp [values,seen,hs,add_right_comm]
    · simp [values,seen,hi,hs]
  rw [Compensated.jump,potential,potential,eq,insert_energy,gain]; ring

omit [Fintype G] in
theorem depart (a : D) (ha : 0 < e.reserve h.length a)
    (hs : e.reserve (h.length+1) = Function.update (e.reserve h.length) a (e.reserve h.length a - 1)) :
    Compensated.jump (potential e) (gain e) h none = -gradAt e a (values e h a - 1) := by
  have pos : 0 < values e h a := by unfold values; omega
  have eq : values e (none::h) = Function.update (values e h) a (values e h a - 1) := by
    funext i; by_cases hi : i = a
    · subst i; simp [values,seen,hs]; omega
    · simp [values,seen,hi,hs]
  rw [Compensated.jump,potential,potential,eq,delete_energy _ _ _ pos,gain]; ring
#print axioms depart

section Mask
variable {I : Type} [Fintype I] [DecidableEq I] (sym : I → D)

def piece (h : Clock.History G D) : Option I → Bool → ℝ
  | none, b => if b then gradAt e (e.feedback h.length) (values e h (e.feedback h.length)) else 0
  | some i, b => if b then -gradAt e (sym i) (values e h (sym i) - 1) else 0

omit [Fintype G] [Fintype D] [Fintype I] [DecidableEq I] in
theorem bounded (i : Option I) (b : Bool) : |piece e sym h i b| ≤ 1 := by
  cases i <;> cases b <;> simp [piece,gradAt,grad_abs]

def allowed (h : Clock.History G D) (o : Option (G × D)) (u : Option I → Bool) : Prop :=
  (e.reserve (h.length+1) = e.reserve h.length ∧ (∀ i, u (some i) = false) ∧ u none = o.isSome) ∨
  (o = none ∧ u none = false ∧ ∃ i, u (some i) = true ∧ (∀ j, j ≠ i → u (some j) = false) ∧
   0 < e.reserve h.length (sym i) ∧ e.reserve (h.length+1) = Function.update (e.reserve h.length) (sym i) (e.reserve h.length (sym i) - 1))

omit [Fintype G] [DecidableEq I] in
theorem local_step (o : Option (G × D)) (u : Option I → Bool) (ha : allowed e sym h o u) :
    Compensated.jump (potential e) (gain e) h o = ∑ i, piece e sym h i (u i) := by
  rw [Fintype.sum_option]
  rcases ha with ⟨hs,hz,hb⟩ | ⟨rfl,hb,i,hi,hz,hp,hs⟩
  · cases o with
    | none => simp [stay e h hs,piece,hz,hb]
    | some q => rcases q with ⟨g,a⟩; simp [arrive e h hs,piece,hz,hb]
  · rw [sum_eq_single i]
    · simp [piece,hb,hi,depart e h _ hp hs]
    · intro j _ hj; simp [piece,hz j hj]
    · simp
end Mask
#print axioms local_step

section Path
variable {I : Type} [Fintype I] [DecidableEq I] (sym : I → D)
variable (obs : List (Option I → Bool) → Clock.History G D) (out : List (Option I → Bool) → (Option I → Bool) → Option (G × D))
    (rate : List (Option I → Bool) → Option I → ℝ) (keep : List (Option I → Bool) → (Option I → Bool) → ℝ)

def event (a b : ℝ) : ℝ := if a ≤ b then 1 else 0

omit [Fintype G] in
theorem masked_path (hr : ∀ s i, rate s i ∈ Set.Icc (0:ℝ) 1)
    (hk : ∀ s u, keep s u ∈ Set.Icc (0:ℝ) 1)
    (ho : ∀ s u, keep s u ≠ 0 → obs (u::s) = out s u :: obs s ∧ allowed e sym (obs s) (out s u) u)
    (k : ℕ) (t z : ℝ) (ht : |t| ≤ 1) :
    let w := fun s i => bit (rate s i)
    let X := fun s => piece e sym (obs s)
    tree (fun s u => joint (w s) u * keep s u) (fun s => event (z + t^2 * total (costSum w X) s) (
      t * (potential e (obs s) - potential e (obs []) - total (fun r u => gain e (obs r) (out r u)) s - total (meanSum w X) s) )) k [] ≤ Real.exp (-z) := by
  refine adaptive (fun s i => bit (rate s i)) (fun s => piece e sym (obs s)) keep (fun s => potential e (obs s))
    (fun s u => gain e (obs s) (out s u)) (fun s i => valid (hr s i)) hk ?_ k t z ?_
  · intro s u hu; rw [(ho s u hu).1]; exact local_step e _ sym _ _ (ho s u hu).2
  · intro s i b; rw [abs_mul]; exact mul_le_one₀ ht (abs_nonneg _) (bounded e _ sym i b)
end Path
#print axioms masked_path
