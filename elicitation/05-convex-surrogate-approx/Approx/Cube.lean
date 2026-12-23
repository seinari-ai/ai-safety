import ConvexReports.Walsh

/-!
# The eighth moment on the binary cube

An elementary instance of Bonami's inequality. Split off one variable, then
bound the three mixed even moments by finite Cauchy–Schwarz. We keep the
precise coefficient 7 but require neither probability spaces nor real powers.
-/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Cube
open Walsh

variable {Y X : Type*}

theorem cross (s : Finset Y) (a b : Y → ℝ) {u v N : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : 0 ≤ N)
    (ha : ∑ y ∈ s, (a y)^2 ≤ N * u^2) (hb : ∑ y ∈ s, (b y)^2 ≤ N * v^2) :
    ∑ y ∈ s, a y*b y ≤ N * (u*v) := by
  apply le_of_sq_le_sq _ (by positivity)
  exact (sum_mul_sq_le_sq_mul_sq s a b).trans ((mul_le_mul ha hb (by positivity)
    (by positivity)).trans_eq (by ring))

theorem split8 (s : Finset Y) (a b : Y → ℝ) {u v N : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hn : 0 ≤ N)
    (ha : ∑ y ∈ s, (a y)^8 ≤ N * u^4) (hb : ∑ y ∈ s, (b y)^8 ≤ N * v^4) :
    (∑ y ∈ s, (a y + b y)^8) + (∑ y ∈ s, (a y - b y)^8) ≤ 2*N * (u+7*v)^4 := by
  let A (y : Y) := (a y)^4
  let B (y : Y) := (b y)^4
  let C (y : Y) := (a y)^2 * (b y)^2
  have hA : ∑ y ∈ s, (A y)^2 ≤ N * (u^2)^2 := by simpa [A,← pow_mul] using ha
  have hB : ∑ y ∈ s, (B y)^2 ≤ N * (v^2)^2 := by simpa [B,← pow_mul] using hb
  have hC : ∑ y ∈ s, (C y)^2 ≤ N * (u*v)^2 := by
    simpa [A,B,C,mul_pow,← pow_mul] using cross s A B (sq_nonneg _) (sq_nonneg _) hn hA hB
  have h1 := cross s A C (sq_nonneg _) (mul_nonneg hu hv) hn hA hC
  have h2 := cross s C B (mul_nonneg hu hv) (sq_nonneg _) hn hC hB
  have iden (y : Y) : (a y + b y)^8 + (a y - b y)^8 =
      2*(a y)^8 + 56*(A y*C y) + 140*(C y)^2 + 56*(C y*B y) + 2*(b y)^8 := by
    dsimp [A,B,C]; ring
  rw [← sum_add_distrib]
  simp only [iden,sum_add_distrib,← mul_sum]
  linarith only [ha,hb,hC,h1,h2,show 0 ≤ N*u^2*v^2 by positivity,
    show 0 ≤ N*u*v^3 by positivity,show 0 ≤ N*v^4 by positivity]

variable [DecidableEq X]

def eval (s : Finset X) (c : Vector (Finset X)) (y : Finset X) : ℝ :=
  ∑ t ∈ s.powerset, c t * sign y t

def energy (s : Finset X) (c : Vector (Finset X)) : ℝ :=
  ∑ t ∈ s.powerset, 7^#t * (c t)^2

omit [DecidableEq X] in
theorem energy_nonneg (s : Finset X) (c : Vector (Finset X)) : 0 ≤ energy s c :=
  sum_nonneg fun _ _ => by positivity

theorem energy_insert {i : X} {s : Finset X} (hi : i ∉ s) (c : Vector (Finset X)) :
    energy (insert i s) c = energy s c + 7 * energy s (fun t => c (insert i t)) := by
  unfold energy
  rw [sum_powerset_insert hi,mul_sum]
  refine congrArg (_ + ·) (sum_congr rfl fun t ht => ?_)
  rw [card_insert_of_notMem (fun h => hi (mem_powerset.mp ht h)),pow_succ]
  ring

theorem split_eval {i : X} {s y : Finset X} (hi : i ∉ s) (hy : y ∈ s.powerset)
    (c : Vector (Finset X)) :
    eval (insert i s) c y = eval s c y + eval s (fun t => c (insert i t)) y ∧
    eval (insert i s) c (insert i y) = eval s c y - eval s (fun t => c (insert i t)) y := by
  have hg (t : Finset X) (ht : t ∈ s.powerset) : sign (insert i y) t = sign y t := by
    refine prod_congr rfl fun j hj => ?_
    have hn : j ≠ i := fun e => hi (e ▸ mem_powerset.mp ht hj)
    simp [bit,hn]
  have h₁ (t : Finset X) (ht : t ∈ s.powerset) : sign y (insert i t) = sign y t := by
    rw [sign,prod_insert (fun h => hi (mem_powerset.mp ht h))]
    simp [bit,show i ∉ y from fun h => hi (mem_powerset.mp hy h),sign]
  have h₂ (t : Finset X) (ht : t ∈ s.powerset) : sign (insert i y) (insert i t) = -sign y t := by
    unfold sign at hg ⊢
    rw [prod_insert (fun h => hi (mem_powerset.mp ht h)),hg t ht]
    simp [bit]
  unfold eval
  rw [sum_powerset_insert hi,sum_powerset_insert hi,sub_eq_add_neg,← sum_neg_distrib]
  exact ⟨congrArg (_ + ·) (sum_congr rfl fun t ht => by rw [h₁ t ht]),
    congrArg₂ (· + ·) (sum_congr rfl fun t ht => by rw [hg t ht])
      (sum_congr rfl fun t ht => by rw [h₂ t ht,mul_neg])⟩

theorem bonami (s : Finset X) (c : Vector (Finset X)) :
    ∑ y ∈ s.powerset, (eval s c y)^8 ≤ 2^#s * (energy s c)^4 := by
  induction s using Finset.induction_on generalizing c with
  | empty => simp [eval,energy,sign,← pow_mul]
  | @insert i s hi ih =>
    let b (t : Finset X) := c (insert i t)
    rw [sum_powerset_insert hi,card_insert_of_notMem hi,energy_insert hi,pow_succ']
    have he := split8 s.powerset (eval s c) (eval s b) (energy_nonneg s c) (energy_nonneg s b)
      (by positivity) (ih c) (ih b)
    refine le_trans (le_of_eq (congrArg₂ (· + ·) ?_ ?_)) he
    · exact sum_congr rfl fun y hy => congrArg (· ^ 8) (split_eval hi hy c).1
    · exact sum_congr rfl fun y hy => congrArg (· ^ 8) (split_eval hi hy c).2

variable [Fintype X]

abbrev Layer (X : Type*) (k : ℕ) := {s : Finset X // #s = k}

def chars {k : ℕ} (i : Layer X k) (y : Finset X) := sign y i.val

theorem moment {k : ℕ} (v : Vector (Layer X k)) :
    (∑ y, (∑ i, v i * chars i y)^8) ≤
      (Fintype.card (Finset X) : ℝ) * (7^k * ∑ i, (v i)^2)^4 := by
  let c (s : Finset X) := if h : #s = k then v ⟨s,h⟩ else 0
  have h {f : Finset X → ℝ} (hf : ∀ s : Finset X, #s ≠ k → f s = 0) :
      ∑ s ∈ (univ : Finset X).powerset, f s = ∑ i : Layer X k, f i.val := by
    rw [powerset_univ,← sum_subtype (univ.filter (fun s : Finset X => #s = k)) (by simp) f]
    exact (sum_subset (filter_subset _ _) fun t _ ht => hf t (by simpa using ht)).symm
  have eh (y : Finset X) : eval univ c y = ∑ i, v i * chars i y := by
    unfold eval
    rw [h (fun s hs => by simp [c,hs])]
    exact sum_congr rfl fun i _ => by simp [c,i.property,chars]
  have eg : energy univ c = 7^k * ∑ i, (v i)^2 := by
    unfold energy
    rw [h (fun s hs => by simp [c,hs]),mul_sum]
    exact sum_congr rfl fun i _ => by simp [c,i.property]
  simpa only [powerset_univ,eh,eg,card_univ,Fintype.card_finset,Nat.cast_pow,Nat.cast_ofNat]
    using bonami univ c

end ConvexReports.Approx.Cube
