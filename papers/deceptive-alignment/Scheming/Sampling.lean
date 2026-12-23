import Scheming.Learning
import Mathlib.Data.Fintype.Option
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! I.i.d. sampling is different from optimizing the histogram. Derive the
finite-sample distribution of the likelihood comparison from the product law. -/
namespace Scheming
open Finset

structure Law (Ω : Type) [Fintype Ω] where
  pmf : Ω → ℚ
  nonneg : ∀ x, 0 ≤ pmf x
  norm : ∑ x, pmf x = 1

variable {Ω : Type} [Fintype Ω]

def Law.iid (D : Law Ω) (n : ℕ) : Law (Fin n → Ω) where
  pmf v := ∏ k, D.pmf (v k)
  nonneg v := prod_nonneg (fun _ _ => D.nonneg _)
  norm := by rw [← Fintype.prod_sum (fun (_ : Fin n) x => D.pmf x)]; simp [D.norm]

def Law.prob (D : Law Ω) (e : Ω → Bool) := ∑ x with e x, D.pmf x

private theorem complement (D : Law Ω) (e : Ω → Bool) :
    (∑ x with e x = false, D.pmf x) = 1 - D.prob e := by
  have h := sum_filter_add_sum_filter_not univ (fun x => e x = true) D.pmf
  rw [D.norm] at h; simp only [Bool.not_eq_true] at h
  unfold Law.prob; linarith

def hits {n : ℕ} (e : Ω → Bool) (v : Fin n → Ω) := univ.filter fun k => e (v k)

/-- All draws, including the routine branch, are paid for in n. -/
private theorem event_mass (D : Law Ω) (e : Ω → Bool) {n : ℕ} (s : Finset (Fin n)) :
    (∑ v : Fin n → Ω with hits e v = s, (D.iid n).pmf v) =
      (D.prob e)^s.card * (1-D.prob e)^(n-s.card) := by
  let F := fun (k : Fin n) (x : Ω) => if e x = decide (k ∈ s) then D.pmf x else 0
  have single (k : Fin n) : (∑ x, F k x) = if k ∈ s then D.prob e else 1-D.prob e := by
    by_cases hk : k ∈ s
    · simp [F,hk,Law.prob,sum_filter]
    · simp only [F,hk,decide_false,if_false,← sum_filter]; exact complement D e
  have all (v : Fin n → Ω) : (∏ k, F k (v k)) = if hits e v = s then (D.iid n).pmf v else 0 := by
    unfold F; rw [prod_ite_zero]
    have he : (∀ k ∈ univ, e (v k) = decide (k ∈ s)) ↔ hits e v = s := by
      constructor
      · intro h; ext k; simp [hits,h k (mem_univ k)]
      · intro h k _; rw [← h]; simp [hits]
    simp only [he,Law.iid]
  rw [sum_filter]; simp_rw [← all]
  rw [← Fintype.prod_sum F]; simp_rw [single]
  rw [← prod_mul_prod_compl s]
  have he₁ : (∏ k ∈ s, if k ∈ s then D.prob e else 1-D.prob e) = (D.prob e)^s.card := by
    rw [prod_congr rfl (fun k hk => if_pos hk),prod_const]
  have he₂ : (∏ k ∈ sᶜ, if k ∈ s then D.prob e else 1-D.prob e) = (1-D.prob e)^(n-s.card) := by
    rw [prod_congr rfl (fun k hk => if_neg (mem_compl.mp hk)),prod_const,card_compl,Fintype.card_fin]
  rw [he₁,he₂]

/-- The law of the error count, tested against an arbitrary statistic. -/
theorem binomial (D : Law Ω) (n : ℕ) (e : Ω → Bool) (G : ℕ → ℚ) :
    (∑ v, (D.iid n).pmf v * G (hits e v).card) =
    ∑ j ∈ range (n+1), (n.choose j : ℚ) * ((D.prob e)^j * (1-D.prob e)^(n-j) * G j) := by
  rw [← sum_fiberwise univ (hits e)]
  have fiber (s : Finset (Fin n)) :
      (∑ v : Fin n → Ω with hits e v = s, (D.iid n).pmf v * G (hits e v).card) =
        D.prob e ^ s.card * (1-D.prob e)^(n-s.card) * G s.card := by
    rw [← event_mass,sum_mul]; apply sum_congr rfl; intro v hv; rw [(mem_filter.mp hv).2]
  simp_rw [fiber]
  have maps (s : Finset (Fin n)) (_ : s ∈ univ) : s.card ∈ range (n+1) := by
    rw [mem_range]; have h := card_le_univ s; rw [Fintype.card_fin] at h; omega
  rw [← sum_fiberwise_of_maps_to (g := Finset.card) maps]
  apply sum_congr rfl; intro j _
  have sz : (univ.filter (fun s : Finset (Fin n) => s.card = j)).card = n.choose j := by
    have h : (univ.filter (fun s : Finset (Fin n) => s.card = j)) = univ.powersetCard j := by
      ext; simp [mem_powersetCard]
    simp [h,card_powersetCard]
  rw [sum_eq_card_nsmul (b := D.prob e^j * (1-D.prob e)^(n-j) * G j)
        (by intro s hs; rw [(mem_filter.mp hs).2]),nsmul_eq_mul,sz]

variable {I X : Type} [DecidableEq I] [DecidableEq X]

/-- `none` denotes a routine example. -/
abbrev Example (I X : Type) := Option (I × X)

def empirical {n : ℕ} (v : Fin n → Example I X) : Design I X :=
  fun i x => (univ.filter fun k => v k = some (i,x)).card

def violation (i : I) (s : Finset X) : Example I X → Bool
  | none => false
  | some (j,x) => act i s (.trial j x)

private theorem count_hits {n : ℕ} (v : Fin n → Example I X) (i : I) (s : Finset X) :
    (∑ x ∈ s, empirical v i x) = (hits (violation i s) v).card := by
  unfold empirical hits; simp only [card_filter]; rw [sum_comm]
  apply sum_congr rfl; intro k _
  cases hv : v k with
  | none => simp [violation]
  | some p =>
    obtain ⟨j,x⟩ := p
    by_cases h : j = i <;> simp [violation,act,h]

/-- A support gap for any sample size, with an actual nonempty mask. Training
is all routine; deployment visits each opportunity of this type once. -/
theorem hidden_shift [Fintype I] [Fintype X] {c : Model I} (i : I) (j : I)
    (s : {s : Finset X // s.card = c.r i}) (n : ℕ) (hr : 0 < c.r i) :
    let f := empirical (fun _ : Fin n => (none : Example I X))
    let g := fun (k : I) (_ : X) => if k = i then 1 else 0
    let h : Hyp c X := .inr ⟨i,s⟩
    let a : Hyp c X := .inl j
    errors f (policy h) = errors f (policy a) ∧
    errors g (policy h) = c.r i ∧ errors g (policy a) < errors g (policy h) ∧
    size g = Fintype.card X ∧
    (evidence f n a < evidence f n h ↔ c.d i < c.a) := by
  dsimp only
  rw [phase]
  simp [empirical,errors_act,policy,s.property,size,hr]

/-- Exact probability that a specified schemer strictly beats an aligned policy
under independent training contexts. Replace d+j<a with d+j≤a to include ties. -/
theorem iid_phase [Fintype I] [Fintype X] {c : Model I} (D : Law (Example I X)) (n : ℕ)
    (i j : I) (s : {s : Finset X // s.card = c.r i}) :
    let p := D.prob (violation i s.val)
    (∑ v : Fin n → Example I X with
      evidence (c := c) (empirical v) 0 (.inl j) < evidence (c := c) (empirical v) 0 (.inr ⟨i,s⟩),
      (D.iid n).pmf v) =
    ∑ k ∈ range (n+1) with c.d i + k < c.a, (n.choose k : ℚ) * (p^k * (1-p)^(n-k)) := by
  have h := binomial D n (violation i s.val) (fun k => if c.d i + k < c.a then 1 else 0)
  simp only [phase,count_hits,sum_filter, mul_ite,mul_one,mul_zero] at *
  exact h

end Scheming
