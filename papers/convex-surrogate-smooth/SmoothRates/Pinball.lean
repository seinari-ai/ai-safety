import SmoothRates.Ordinal

/-! The scalar polyhedral baseline, with an explicit factor-two transfer. -/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates

/-- On a finite decision set, positive conditional penalties on all wrong
answers imply calibration. No attainment or uniform law gap is needed. -/
theorem Transfer.calibration {Y I A U : Type*} [Fintype Y] [Finite A] [Nonempty U]
    {P : I → Vector Y} {Γ : I → Set A} {L : Loss Y U} {ψ : U → A} {c : ℝ} {Δ : I → A → ℝ}
    (h : Transfer P Δ L ψ c) (hg : ∀ i a, a ∉ Γ i → 0 < Δ i a) : Calibrated P Γ L ψ := by
  intro i
  have hf := h.finite i
  let W := {a : A // a ∉ Γ i}
  have he := (finite_range (fun a : W => c * Δ i a)).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := (0 : ℝ)) (by
      rintro _ ⟨a,rfl⟩; exact mul_pos h.pos (hg i a a.property))
  obtain ⟨δ,hd,hδ⟩ := he
  obtain ⟨_,⟨v,rfl⟩,hv⟩ := exists_lt_of_csInf_lt (range_nonempty (risk L (P i)))
    (show bayes L (P i) < bayes L (P i) + δ/2 by linarith)
  refine ⟨hf,v,δ/2,by positivity,fun u hu => ?_⟩
  have hh : δ ≤ c * Δ i (ψ u) := hδ _ (mem_range_self (⟨ψ u,hu⟩ : W))
  linarith [h.gap i _ (base_le hf) u]

namespace Ordinal
variable {n : ℕ} {τ : ℝ}

def panels (τ : ℝ) (n : ℕ) (b : Bool) : Panel (Label n) ℝ :=
  let m := if b then 1-τ else -τ
  ⟨fun _ => m • LinearMap.id, fun y => -m * y.val⟩

def pin (τ : ℝ) (y : Label n) (u : ℝ) := Panel.roof (panels τ n) y u

theorem formula (y : Label n) (u : ℝ) : pin τ y u = max ((1-τ)*(u-y.val)) (τ*(y.val-u)) := by
  have hb := Panel.under_roof (Panel.bounded_finite (panels τ n))
  apply le_antisymm
  · apply Panel.roof_le
    intro b
    cases b
    · apply le_trans _ (le_max_right _ _); simp [Panel.eval,panels]; linarith
    · apply le_trans _ (le_max_left _ _); simp [Panel.eval,panels]; linarith
  · apply max_le
    · have h := hb true y u
      simp only [Panel.eval,panels,if_true,LinearMap.smul_apply,LinearMap.id_apply,smul_eq_mul] at h
      unfold pin; linarith
    · have h := hb false y u
      simp [Panel.eval,panels] at h
      unfold pin; linarith

theorem above {y : Label n} {u : ℝ} (h : (y.val:ℝ) ≤ u) : pin τ y u = (1-τ)*(u-y.val) := by
  rw [formula,max_eq_left (by linarith)]

theorem below {y : Label n} {u : ℝ} (h : u ≤ (y.val:ℝ)) : pin τ y u = τ*(y.val-u) := by
  rw [formula,max_eq_right (by linarith)]

def price (τ : ℝ) (p : Sample n) (k : ℕ) := risk (pin τ) (mass p) k

theorem edge (p : Sample n) (k : ℕ) : price τ p (k+1) = price τ p k + (cdf p k - τ) := by
  have h (y : Label n) : mass p y * pin τ y (k+1:ℝ) = mass p y * pin τ y k +
      ((if y.val ≤ k then mass p y else 0) - mass p y * τ) := by
    rcases le_or_gt y.val k with h|h
    · have he : (y.val:ℝ) ≤ k := by exact_mod_cast h
      rw [if_pos h,above (by linarith : (y.val:ℝ) ≤ k+1),above he]; ring
    · have he : (k:ℝ)+1 ≤ y.val := by exact_mod_cast h
      rw [if_neg h.not_ge,below he,below (by linarith : (k:ℝ) ≤ y.val)]; ring
  have hm : ∑ y, mass p y = 1 := p.property.2
  simp only [price,cdf,risk,Nat.cast_add_one,h,Finset.sum_add_distrib,
    Finset.sum_sub_distrib,← Finset.sum_mul,hm,one_mul]

theorem optimal {p : Sample n} {a : Label n} (ha : a ∈ target τ p) (j : ℕ) :
    price τ p a.val ≤ price τ p j := by
  rcases le_total a.val j with h|h
  · induction j, h using Nat.le_induction with
    | base => exact le_rfl
    | succ j hj ih => rw [edge]; linarith [(ha j).1 hj]
  · have aux (k : ℕ) (hk : j ≤ k) (hh : k ≤ a.val) : price τ p k ≤ price τ p j := by
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => rw [edge]; linarith [ih (by omega),(ha k).2 hh]
    exact aux _ h le_rfl

variable (hu : τ < 1)
include hu in
theorem correct_of_min {p : Sample n} {a : Label n}
    (h : ∀ b : Label n, price τ p a.val ≤ price τ p b.val) : a ∈ target τ p := by
  intro i
  constructor
  · intro hi
    apply le_trans _ (mono p hi)
    by_cases ha : a.val = n
    · rw [full p ha.ge]; exact hu.le
    have he : price τ p a.val ≤ price τ p (a.val+1) := h ⟨a.val+1,by omega⟩
    rw [edge] at he; linarith
  · intro hi
    apply le_trans (mono p (show i ≤ a.val-1 by omega))
    have he : price τ p a.val ≤ price τ p (a.val-1) := h ⟨a.val-1,by omega⟩
    have hd := edge (τ := τ) p (a.val-1)
    rw [Nat.sub_add_cancel (by omega)] at hd
    linarith

def pick {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) : B :=
  (Finset.exists_min_image Finset.univ f Finset.univ_nonempty).choose

theorem picked {B : Type*} [Fintype B] [Nonempty B] (f : B → ℝ) (b : B) : f (pick f) ≤ f b :=
  (Finset.exists_min_image Finset.univ f Finset.univ_nonempty).choose_spec.2 b (Finset.mem_univ b)

def opt (τ : ℝ) (p : Sample n) := pick (fun a : Label n => price τ p a.val)

def gap (τ : ℝ) (p : Sample n) (a : Label n) := price τ p a.val - price τ p (opt τ p).val

theorem cheapest (p : Sample n) (a : Label n) : price τ p (opt τ p).val ≤ price τ p a.val :=
  picked (fun b : Label n => price τ p b.val) a

include hu in
theorem gap_iff (p : Sample n) (a : Label n) : 0 < gap τ p a ↔ a ∉ target τ p := by
  rw [gap,sub_pos]
  exact ⟨fun h ha => h.not_ge (optimal ha _),fun hn => lt_of_not_ge fun h =>
    hn (correct_of_min hu fun b => h.trans (cheapest p b))⟩

/-- The conditional risk is affine between adjacent integers. -/
theorem interpolate {k : ℕ} {u : ℝ} (h : (k:ℝ) ≤ u) (h' : u ≤ (k:ℝ)+1) (p : Sample n) :
    risk (pin τ) (mass p) u = ((k:ℝ)+1-u)*price τ p k + (u-k)*price τ p (k+1) := by
  simp only [price,risk,Nat.cast_add_one,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro y _
  rcases le_or_gt y.val k with he|he
  · have hy : (y.val:ℝ) ≤ k := by exact_mod_cast he
    rw [above (hy.trans h),above hy,above (hy.trans (h.trans h'))]; ring
  · have hy : (k:ℝ)+1 ≤ y.val := by exact_mod_cast he
    rw [below (h'.trans hy),below (h.trans (h'.trans hy)),below hy]; ring

variable (ht : 0 < τ)
include ht hu

theorem integer_round (n : ℕ) (u : ℝ) : ∃ a : Label n, ∀ p : Sample n,
    price τ p (opt τ p).val + 1/2 * gap τ p a ≤ risk (pin τ) (mass p) u := by
  have endpoint (a : Label n) (he : ∀ y : Label n, pin τ y a.val ≤ pin τ y u) :
      ∀ p : Sample n, price τ p (opt τ p).val + 1/2 * gap τ p a ≤ risk (pin τ) (mass p) u := by
    intro p
    have hh : price τ p a.val ≤ risk (pin τ) (mass p) u := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      mul_le_mul_of_nonneg_left (he i) (p.property.1 i)
    unfold gap; linarith [cheapest (τ := τ) p a]
  rcases le_or_gt u 0 with h|h
  · refine ⟨0,endpoint 0 (fun y => ?_)⟩
    have hz : (((0 : Label n).val):ℝ) = 0 := by simp
    rw [hz,below (by positivity : (0:ℝ) ≤ y.val),below (by linarith [Nat.cast_nonneg (α := ℝ) y.val] : u ≤ y.val)]
    exact mul_le_mul_of_nonneg_left (by linarith) ht.le
  rcases le_or_gt (n:ℝ) u with h'|h'
  · refine ⟨Fin.last n,endpoint (Fin.last n) (fun y => ?_)⟩
    have he : (y.val:ℝ) ≤ n := by exact_mod_cast (show y.val ≤ n by omega)
    rw [Fin.val_last,above he,above (he.trans h')]
    exact mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hu.le)
  let k := ⌊u⌋₊
  have hl : (k:ℝ) ≤ u := Nat.floor_le h.le
  have hh : u < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hk : k < n := by exact_mod_cast hl.trans_lt h'
  let a : Label n := ⟨k,by omega⟩
  let b : Label n := ⟨k+1,by omega⟩
  have pos (p : Sample n) (c : Label n) := sub_nonneg.mpr (cheapest (τ := τ) p c)
  rcases le_total (u-k) (1/2) with hr|hr
  · refine ⟨a,fun p => ?_⟩
    rw [interpolate hl hh.le]
    have h1 := mul_nonneg (by linarith : 0 ≤ (k:ℝ)+1/2-u) (pos p a)
    have h2 := mul_nonneg (sub_nonneg.mpr hl) (pos p b)
    unfold gap; dsimp [a,b] at *; linarith
  · refine ⟨b,fun p => ?_⟩
    rw [interpolate hl hh.le]
    have h1 := mul_nonneg (sub_nonneg.mpr hh.le) (pos p a)
    have h2 := mul_nonneg (sub_nonneg.mpr hr) (pos p b)
    unfold gap; dsimp [a,b] at *; linarith

theorem scalar (n : ℕ) : ∃ ψ : ℝ → Label n, Transfer mass (gap τ) (pin τ) ψ (1/2) := by
  choose ψ h using integer_round hu ht n
  refine ⟨ψ,by norm_num,fun p => ?_,fun p z hz u =>
    (add_le_add_left (hz (opt τ p).val) _).trans (h u p)⟩
  refine ⟨price τ p (opt τ p).val,?_⟩
  rintro _ ⟨u,rfl⟩
  have hh := h u p; unfold gap at hh; linarith [cheapest (τ := τ) p (ψ u)]

theorem scalar_smooth (n : ℕ) {α : ℝ} (ha : 0 < α) (hb : α < 1) :
    ∃ (L : Loss (Label n) ℝ) (ψ : ℝ → Label n) (M : ℝ), ConvexLoss L ∧ (∀ y, Smooth M (L y)) ∧
      Transfer mass (gap τ) L ψ (α*(1/2)) ∧ Calibrated mass (target τ) L ψ := by
  obtain ⟨ψ,hψ⟩ := scalar hu ht n
  obtain ⟨M,_,R,hR⟩ := Polyhedral.smooth (panels τ n) ha hb
  obtain ⟨hL,h⟩ := hR M le_rfl
  have he := h.transfer (P := mass) (fun p => p.property.1) hψ
  exact ⟨_,_,_,fun y => (hL y).1,fun y => (hL y).2,he,
    he.calibration fun p a => (gap_iff hu p a).mpr⟩

end Ordinal
end SmoothRates
