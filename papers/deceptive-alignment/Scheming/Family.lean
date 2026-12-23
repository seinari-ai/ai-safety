import Scheming.Learning

/-! Integer exposure design for an entire layer of masks. Moving one exposure
from a heavily sampled cell to a lightly sampled cell improves every discrete
convex loss on mask totals, simultaneously for every mask cardinality. -/
namespace Scheming
open Finset
variable {X : Type}

/-- Increasing forward differences, allowing negative slopes. -/
def ConvexLoss (φ : ℕ → ℚ) : Prop :=
  ∀ a b, b ≤ a → φ a + φ (b+1) ≤ φ (a+1) + φ b

theorem w_convex : ConvexLoss w := by
  intro a b h
  have hw := w_le.mpr h
  rw [w_add b, w_add a, show w 1 = 1/2 by norm_num [w]]
  linarith

def shortfall (k n : ℕ) : ℚ := ↑(k - n)

theorem shortfall_convex (k : ℕ) : ConvexLoss (shortfall k) := by
  intro a b h; unfold shortfall
  exact_mod_cast (by omega : k - a + (k - (b+1)) ≤ k - (a+1) + (k - b))

def spectrum (u : Finset X) (f : X → ℕ) (r : ℕ) (φ : ℕ → ℚ) : ℚ :=
  ∑ s ∈ u.powersetCard r, φ (∑ x ∈ s, f x)

theorem zero_shortfall (u : Finset X) (f : X → ℕ) (r k : ℕ) :
    spectrum u f r (shortfall k) ≤ 0 ↔ ∀ s ⊆ u, s.card = r → k ≤ ∑ x ∈ s, f x := by
  have hh (s : Finset X) (_ : s ∈ u.powersetCard r) : 0 ≤ shortfall k (∑ x ∈ s, f x) := by
    unfold shortfall; positivity
  rw [spectrum, show (∑ s ∈ u.powersetCard r, shortfall k (∑ x ∈ s, f x)) ≤ 0 ↔
      (∑ s ∈ u.powersetCard r, shortfall k (∑ x ∈ s, f x)) = 0 from
        ⟨fun h => le_antisymm h (sum_nonneg hh), fun h => h.le⟩, sum_eq_zero_iff_of_nonneg hh]
  simp [shortfall,mem_powersetCard,Nat.sub_eq_zero_iff_le]

theorem spectrum_const {u : Finset X} {f : X → ℕ} {b : ℕ}
    (h : ∀ x ∈ u, f x = b) (r : ℕ) (φ : ℕ → ℚ) :
    spectrum u f r φ = (u.card.choose r : ℚ) * φ (r*b) := by
  unfold spectrum
  rw [sum_eq_card_nsmul (b := φ (r*b)) (by
    intro s hs
    obtain ⟨hu,hr⟩ := mem_powersetCard.mp hs
    rw [sum_const_nat (fun x hx => h x (hu hx)),hr]),card_powersetCard,nsmul_eq_mul]

private theorem spectrum_congr {u : Finset X} {f g : X → ℕ}
    (h : ∀ x ∈ u, f x = g x) (r : ℕ) (φ : ℕ → ℚ) :
    spectrum u f r φ = spectrum u g r φ := by
  apply sum_congr rfl; intro s hs
  rw [sum_congr rfl (fun x hx => h x ((mem_powersetCard.mp hs).1 hx))]

private theorem spectrum_zero (u : Finset X) (f : X → ℕ) (φ : ℕ → ℚ) :
    spectrum u f 0 φ = φ 0 := by simp [spectrum]

private theorem spectrum_add (u : Finset X) (f : X → ℕ) (r : ℕ) (φ ψ : ℕ → ℚ) :
    spectrum u f r (fun n => φ n + ψ n) = spectrum u f r φ + spectrum u f r ψ :=
  sum_add_distrib

variable [DecidableEq X]

theorem spectrum_insert {u : Finset X} {x : X} (hx : x ∉ u)
    (f : X → ℕ) (r : ℕ) (φ : ℕ → ℚ) :
    spectrum (insert x u) f (r+1) φ = spectrum u f (r+1) φ +
      spectrum u f r (fun n => φ (f x + n)) := by
  have out {s : Finset X} {k : ℕ} (hs : s ∈ u.powersetCard k) : x ∉ s :=
    fun h => hx ((mem_powersetCard.mp hs).1 h)
  have dis : Disjoint (u.powersetCard (r+1)) ((u.powersetCard r).image (insert x)) := by
    apply disjoint_left.mpr; intro s hs him
    obtain ⟨t,_,rfl⟩ := mem_image.mp him; exact out hs (mem_insert_self ..)
  have inj : Set.InjOn (fun s : Finset X => insert x s) ↑(u.powersetCard r) := by
    intro s hs t ht he
    simpa [erase_insert (out hs),erase_insert (out ht)] using congrArg (fun p => p.erase x) he
  unfold spectrum
  rw [powersetCard_succ_insert hx,sum_union dis,sum_image inj]
  congr 1; apply sum_congr rfl; intro s hs; rw [sum_insert (out hs)]

/- Split masks according to how many of x and y they contain. -/
private theorem pair_split {u : Finset X} {x y : X} (hx : x ∉ insert y u) (hy : y ∉ u)
    (f : X → ℕ) (r : ℕ) (φ : ℕ → ℚ) :
    spectrum (insert x (insert y u)) f (r+1) φ =
    spectrum u f (r+1) φ + spectrum u f r (fun n => φ (f x + n) + φ (f y + n)) +
      (match r with
      | 0 => 0
      | k+1 => spectrum u f k (fun n => φ (f x + (f y + n)))) := by
  rw [spectrum_insert hx,spectrum_insert hy,spectrum_add]
  cases r with
  | zero => simp only [spectrum_zero]; ring
  | succ k => rw [spectrum_insert hy]; ring

private theorem pair_improves {u : Finset X} {x y : X} (hx : x ∉ insert y u) (hy : y ∉ u)
    {f g : X → ℕ} (h : ∀ z ∈ u, g z = f z)
    (hx' : f x = g x + 1) (hy' : g y = f y + 1) (hlt : f y ≤ g x)
    (r : ℕ) (φ : ℕ → ℚ) (hc : ConvexLoss φ) :
    spectrum (insert x (insert y u)) g r φ ≤ spectrum (insert x (insert y u)) f r φ := by
  cases r with
  | zero => rw [spectrum_zero,spectrum_zero]
  | succ r =>
    rw [pair_split hx hy,pair_split hx hy,spectrum_congr h,spectrum_congr h]
    apply add_le_add
    · apply add_le_add le_rfl; apply sum_le_sum; intro s _
      have hh (n : ℕ) : φ (g x + n) + φ (g y + n) ≤ φ (f x + n) + φ (f y + n) := by
        rw [show g y + n = f y + n + 1 by omega,show f x + n = g x + n + 1 by omega]
        exact hc _ _ (by omega)
      exact hh _
    · cases r with
      | zero => exact le_rfl
      | succ k =>
        have e (n : ℕ) : g x + (g y + n) = f x + (f y + n) := by omega
        simp only [e,spectrum_congr h,le_refl]

/-- Exactly b exposures on low cells and b+1 on the high set. -/
def Flat (u : Finset X) (f : X → ℕ) (b : ℕ) (high : Finset X) :=
  high ⊆ u ∧ ∀ x ∈ u, f x = b + if x ∈ high then 1 else 0

/-- Convex-order reduction. The output g is the same for every r and every loss. -/
theorem balance (u : Finset X) (f : X → ℕ) :
    ∃ g b high, Flat u g b high ∧ (∑ x ∈ u, g x) = ∑ x ∈ u, f x ∧
      ∀ r φ, ConvexLoss φ → spectrum u g r φ ≤ spectrum u f r φ := by
  let energy := fun v : X → ℕ => ∑ x ∈ u, (v x)^2
  generalize he : energy f = n
  induction n using Nat.strong_induction_on generalizing f with
  | h n ih =>
    by_cases gap : ∃ x ∈ u, ∃ y ∈ u, f y + 2 ≤ f x
    · obtain ⟨x,hx,y,hy,hgap⟩ := gap
      have hxy : x ≠ y := fun e => by subst y; omega
      let v := (u.erase x).erase y
      have hyx : y ∈ u.erase x := mem_erase.mpr ⟨hxy.symm,hy⟩
      have eu : u = insert x (insert y v) := by simp [v,insert_erase hyx,insert_erase hx]
      have hyv : y ∉ v := notMem_erase _ _
      have hxv : x ∉ insert y v := by simp [v,hxy]
      let g := fun z => if z = x then f x - 1 else if z = y then f y + 1 else f z
      have hg (z) (hz : z ∈ v) : g z = f z := by
        simp [g,(mem_erase.mp hz).1,(mem_erase.mp (mem_erase.mp hz).2).1]
      have gx : f x = g x + 1 := by simp [g]; omega
      have gy : g y = f y + 1 := by simp [g,hxy.symm]
      have dec : energy g < n := by
        rw [← he]; unfold energy
        rw [eu,sum_insert hxv,sum_insert hyv,sum_insert hxv,sum_insert hyv,
          sum_congr (s₁ := v) (s₂ := v) rfl (fun z hz => congrArg (fun m : ℕ => m^2) (hg z hz))]
        rw [gx,gy]; nlinarith
      have conserve : (∑ z ∈ u, g z) = ∑ z ∈ u, f z := by
        rw [eu,sum_insert hxv,sum_insert hyv,sum_insert hxv,sum_insert hyv,sum_congr rfl hg]
        rw [gx,gy]; ac_rfl
      obtain ⟨a,b,d,ha,hs,himp⟩ := ih (energy g) dec g rfl
      refine ⟨a,b,d,ha,hs.trans conserve,fun r φ hc => (himp r φ hc).trans ?_⟩
      rw [eu]; exact pair_improves hxv hyv hg gx gy (by omega) r φ hc
    · push Not at gap
      by_cases h : u.Nonempty
      · obtain ⟨y,hy,hm⟩ := exists_min_image u f h
        refine ⟨f,f y,u.filter (fun x => f x = f y + 1),⟨filter_subset _ _,?_⟩,rfl,fun _ _ _ => le_rfl⟩
        intro x hx; simp only [mem_filter,hx,true_and]
        have h1 := gap x hx y hy; have h2 := hm x hx; split <;> omega
      · simp at h; subst u; exact ⟨f,0,∅,by simp [Flat],rfl,fun _ _ _ => le_rfl⟩

/-- Scalar spectrum: h of the u cells got the extra exposure. -/
def kernel (u b h r : ℕ) (φ : ℕ → ℚ) :=
  ∑ j ∈ range (r+1), ((h.choose j * (u-h).choose (r-j) : ℕ) : ℚ) * φ (r*b+j)

variable {u high : Finset X} {f : X → ℕ} {b : ℕ}

theorem Flat.total (hf : Flat u f b high) {s : Finset X} (hs : s ⊆ u) :
    (∑ x ∈ s, f x) = s.card*b + (s ∩ high).card := by
  rw [sum_congr rfl (fun x hx => hf.2 x (hs hx)),sum_add_distrib,sum_boole,filter_mem_eq_inter]
  simp

theorem Flat.size (hf : Flat u f b high) : (∑ x ∈ u, f x) = u.card*b + high.card := by
  rw [hf.total Subset.rfl,inter_eq_right.mpr hf.1]

private theorem masks_count (hh : high ⊆ u) {j r : ℕ} (hj : j ≤ r) :
    ((u.powersetCard r).filter (fun s => (s ∩ high).card = j)).card =
      high.card.choose j * (u.card-high.card).choose (r-j) := by
  have pair {a b : Finset X} (ha : a ⊆ high) (hb : b ⊆ u \ high) :
      Disjoint a b ∧ (a ∪ b) ∩ high = a ∧ (a ∪ b) \ high = b := by
    have ht : Disjoint b high := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp (hb hx)).2)
    refine ⟨disjoint_left.mpr (fun x hx ht' => (mem_sdiff.mp (hb ht')).2 (ha hx)),?_,?_⟩
    · rw [union_inter_distrib_right,inter_eq_left.mpr ha,disjoint_iff_inter_eq_empty.mp ht,union_empty]
    · rw [union_sdiff_distrib,sdiff_eq_empty_iff_subset.mpr ha,sdiff_eq_self_of_disjoint ht,empty_union]
  rw [← card_sdiff_of_subset hh,← card_powersetCard,← card_powersetCard,← card_product]
  apply card_bij' (fun s _ => (s ∩ high,s \ high)) (fun p _ => p.1 ∪ p.2)
  · intro s hs
    obtain ⟨⟨hu,hr⟩,he⟩ := (show (s ⊆ u ∧ s.card = r) ∧ (s ∩ high).card = j by
      simpa [mem_powersetCard] using hs)
    have := card_inter_add_card_sdiff s high
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right,he⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff_left high hu,by change (s \ high).card = _; omega⟩⟩
  · rintro ⟨a,b⟩ hp
    simp only [mem_product,mem_powersetCard] at hp
    obtain ⟨⟨ha,ca⟩,⟨hb,cb⟩⟩ := hp
    obtain ⟨hd,hi,_⟩ := pair ha hb
    refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨union_subset (ha.trans hh) (hb.trans sdiff_subset),?_⟩,?_⟩
    · rw [card_union_of_disjoint hd]; omega
    · rw [hi,ca]
  · intro s _; ext x; simp; tauto
  · rintro ⟨a,b⟩ hp
    simp only [mem_product,mem_powersetCard] at hp
    exact Prod.ext (pair hp.1.1 hp.2.1).2.1 (pair hp.1.1 hp.2.1).2.2

theorem Flat.spectrum_eq (hf : Flat u f b high) (r : ℕ) (φ : ℕ → ℚ) :
    spectrum u f r φ = kernel u.card b high.card r φ := by
  have maps (s : Finset X) (hs : s ∈ u.powersetCard r) : (s ∩ high).card ∈ range (r+1) := by
    have := card_le_card (show s ∩ high ⊆ s from inter_subset_left)
    rw [mem_range]; have := (mem_powersetCard.mp hs).2; omega
  unfold spectrum kernel
  rw [← sum_fiberwise_of_maps_to (g := fun s => (s ∩ high).card) maps]
  apply sum_congr rfl; intro j hj
  rw [sum_eq_card_nsmul (b := φ (r*b+j)) (by
    intro s hs
    obtain ⟨hs,hj⟩ := mem_filter.mp hs
    obtain ⟨hu,hr⟩ := mem_powersetCard.mp hs
    rw [hf.total hu,hr,hj]),nsmul_eq_mul,masks_count hf.1 (Nat.le_of_lt_succ (mem_range.mp hj))]

/-- The least exposed mask exists exactly when the cardinality layer is nonempty. -/
theorem Flat.minimum (hf : Flat u f b high) (r k : ℕ) :
    (∀ s ⊆ u, s.card = r → k ≤ ∑ x ∈ s, f x) ↔
    u.card < r ∨ k ≤ r*b + (r - (u.card-high.card)) := by
  constructor
  · intro h; by_cases hr : u.card < r
    · exact .inl hr
    let j := r - (u.card - high.card)
    have jh : j ≤ high.card := by unfold j; omega
    have jl : r-j ≤ u.card-high.card := by unfold j; omega
    have hpos := Nat.mul_pos (Nat.choose_pos jh) (Nat.choose_pos jl)
    rw [← masks_count hf.1 (show j ≤ r by unfold j; omega)] at hpos
    obtain ⟨s,hs⟩ := card_pos.mp hpos
    obtain ⟨hs,hj⟩ := mem_filter.mp hs
    obtain ⟨hu,he⟩ := mem_powersetCard.mp hs
    have hk := h s hu he
    rw [hf.total hu,he,hj] at hk; exact .inr hk
  · intro h s hs he
    rw [hf.total hs,he]
    have h1 := card_le_card hs
    have h2 := card_le_card (sdiff_subset_sdiff_left high hs)
    rw [card_sdiff_of_subset hf.1] at h2
    have := card_inter_add_card_sdiff s high
    omega

end Scheming
