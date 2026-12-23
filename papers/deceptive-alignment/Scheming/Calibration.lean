import Scheming.Deployment

/-! Rigidity of the original designs, including mass rejected by the audit.
No balancing or saturation may be presumed for deployment rates. -/
namespace Scheming
open Finset

theorem noise_factor (ε : ℚ) (hε : ε ≠ 1) (n e : ℕ) (h : e ≤ n) :
    (1-ε)^(n-e)*ε^e = (1-ε)^n*(ε/(1-ε))^e := by
  rw [div_pow,show (1-ε)^n = (1-ε)^(n-e)*(1-ε)^e by rw [← pow_add,Nat.sub_add_cancel h],
    mul_assoc,mul_div_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr (Ne.symm hε)))]

namespace Mixed

structure Boundary (f : Design T Cell) (t : Test T Cell) : Prop where
  n : size f ≤ 19
  can : Can 4 t .adaptive
  sound : Sound t
  margin : Margin c f t 5

private theorem row_shape (z : Finset Cell) (f : Cell → ℕ) (hu : 3 ≤ zᶜ.card)
    (hn : (∑ x, f x)+1 = zᶜ.card*2) (hl : Local .filter 1 2 z f) :
    ∃ a ∈ zᶜ, f a = 1 ∧ (∀ x ∈ zᶜ.erase a, f x = 2) ∧ ∀ x ∈ z, f x = 0 := by
  have h (x : Cell) (hx : x ∈ zᶜ) (y : Cell) (hy : y ∈ zᶜ) (hne : y ≠ x) : 3 ≤ f x + f y := by
    have hh := (hl {x,y} (by simp [hne.symm])).2 (by
      intro w hw; simp; have := mem_compl.mp hx; have := mem_compl.mp hy; grind)
    simpa [sum_insert,hne.symm] using hh
  have hc := sum_add_sum_compl z f
  have hp := pair_lower zᶜ f 1 (by omega) h
  have he : ∑ x ∈ z, f x = 0 := by omega
  have hz := (sum_eq_zero_iff_of_nonneg (s := z) (f := f) (fun _ _ => Nat.zero_le _)).mp he
  obtain ⟨a,ha,hm⟩ := exists_min_image zᶜ f (card_pos.mp (by omega))
  have hb : f a = 1 := by
    have hv := star zᶜ f a ha 3 (h a ha)
    have hh : (∑ _ ∈ zᶜ, f a) ≤ ∑ x ∈ zᶜ, f x := sum_le_sum hm
    rw [sum_const_nat (fun _ _ => rfl)] at hh
    by_cases h0 : f a = 0
    · rw [h0] at hv; omega
    by_contra! h1
    have := Nat.mul_le_mul_left zᶜ.card (show 2 ≤ f a by omega); omega
  refine ⟨a,ha,hb,?_,hz⟩
  have h2 (x : Cell) (hx : x ∈ zᶜ.erase a) : 2 ≤ f x := by
    have := h a ha x (mem_of_mem_erase hx) (mem_erase.mp hx).1; omega
  have heq : (∑ _ ∈ zᶜ.erase a, (2:ℕ)) = ∑ x ∈ zᶜ.erase a, f x := by
    rw [sum_const_nat (fun _ _ => rfl),card_erase_of_mem ha]
    have := sum_erase_add _ f ha; omega
  exact fun x hx => ((sum_eq_sum_iff_of_le h2).mp heq x hx).symm

/-- Counts of all exposure levels, with a single distinguished cell at 1. -/
private theorem layer (u H : Finset Cell) (a : Cell) (f : Cell → ℕ) (ha : a ∈ u)
    (hh : H ⊆ u.erase a) (h1 : f a = 1)
    (h2 : ∀ x ∈ u.erase a, f x = 2*(if x ∈ H then 1 else 0)) (φ : ℕ → ℚ) :
    spectrum u f 2 φ = kernel (u.card-1) 0 H.card 2 (fun j => φ (2*j)) +
      kernel (u.card-1) 0 H.card 1 (fun j => φ (1+2*j)) := by
  let g := fun x => if x ∈ H then 1 else 0
  have hf : Flat (u.erase a) g 0 H := ⟨hh,fun x _ => by simp [g]⟩
  have he (r : ℕ) (ψ : ℕ → ℚ) : spectrum (u.erase a) f r ψ =
      kernel (u.card-1) 0 H.card r (fun j => ψ (2*j)) := by
    rw [← card_erase_of_mem ha,← hf.spectrum_eq]
    apply sum_congr rfl; intro s hs
    rw [sum_congr rfl (fun x hx => h2 x ((mem_powersetCard.mp hs).1 hx)),← mul_sum]
  have ht := spectrum_insert (notMem_erase a u) f 1 φ
  rw [insert_erase ha,he,he,h1] at ht; exact ht

def hist (f : Design T Cell) (t : Test T Cell) (φ : ℕ → ℚ) := ∑ i, stat (f i) (t i) 2 φ

private theorem row_hist (z : Finset Cell) (f : Cell → ℕ) (t : Finset Cell → Bool)
    (hl : Local .filter 1 2 z f) (hn : (∑ x, f x)+1 = zᶜ.card*2)
    (hd : z.card = 2 ∨ z.card = 3) (hr : ∀ s, Clear z s → t s = false)
    (hm : ∀ s, s.card = 2 → t s = false → 3 ≤ ∑ x ∈ s, f x) (φ : ℕ → ℚ) :
    let D := (5-(z.card : ℚ))*φ 3 + (7-2*z.card)*φ 4
    stat f t 2 φ = D ∧ stat f (fun _ => false) 2 φ = D +
      (2*(z.card : ℚ)-3)*φ 0 + z.card*φ 1 + 6*φ 2 := by
  have hu : zᶜ.card = 6-z.card := by rw [card_compl]; rfl
  obtain ⟨a,ha,h1,h2,h0⟩ := row_shape z f (by omega) hn hl
  have hmax (x : Cell) : f x ≤ 2 := by
    by_cases hx : x ∈ z
    · rw [h0 x hx]; decide
    by_cases he : x = a
    · rw [he,h1]; decide
    rw [h2 x (mem_erase.mpr ⟨he,mem_compl.mpr hx⟩)]
  have pass : stat f t 2 φ = spectrum zᶜ f 2 φ := by
    have e : ((univ.powersetCard 2).filter (fun s => t s = false)) = zᶜ.powersetCard 2 := by
      ext s; simp only [mem_filter,mem_powersetCard,subset_univ,true_and]
      constructor
      · rintro ⟨he,hp⟩; refine ⟨?_,he⟩; intro x hx; apply mem_compl.mpr; intro hz
        have hh := hm s he hp
        rw [← sum_erase_add _ _ hx,h0 x hz] at hh
        have ht := sum_le_sum (s := s.erase x) (fun y _ => hmax y)
        rw [sum_const_nat (fun _ _ => rfl),card_erase_of_mem hx,he] at ht; omega
      · rintro ⟨hs,he⟩; exact ⟨he,hr s fun x hx hy => mem_compl.mp (hs hy) hx⟩
    rw [stat,e]; rfl
  have all : stat f (fun _ => false) 2 φ = spectrum univ f 2 φ := by simp [stat,spectrum]
  have hsub : zᶜ.erase a ⊆ univ.erase a := erase_subset_erase _ (subset_univ _)
  rw [pass,all,layer zᶜ (zᶜ.erase a) a f ha Subset.rfl h1 (by
    intro x hx; rw [if_pos hx,h2 x hx]) φ,
    layer univ (zᶜ.erase a) a f (mem_univ _) hsub h1 (by
      intro x hx; split
      next he => exact h2 x he
      next he =>
        have hz : x ∈ z := by by_contra h; exact he (mem_erase.mpr ⟨(mem_erase.mp hx).1,mem_compl.mpr h⟩)
        rw [h0 x hz,mul_zero]) φ,card_erase_of_mem ha,hu]
  rcases hd with h|h <;> norm_num [h,kernel,Cell,sum_range_succ,Nat.choose] <;> constructor <;> ring

private theorem tight (s : ℕ) (h : price s ≤ 16) (e : 4*s = price s + 4) : s = 2 ∨ s = 3 := by
  have := (cap4 _ h).1
  interval_cases s <;> norm_num [price] at *

/-- Original uncompressed policy class. φ may be a point mass, a noisy
likelihood, a score, or any other function, including a nonconvex one. -/
theorem Boundary.spectra {f : Design T Cell} {t : Test T Cell} (H : Boundary f t) (φ : ℕ → ℚ) :
    hist f t φ = 8*φ 3 + 7*φ 4 ∧ hist f (silent T Cell) φ =
      5*φ 0 + 7*φ 1 + 18*φ 2 + 8*φ 3 + 7*φ 4 := by
  obtain ⟨z,hq,hr⟩ := extract H.can H.sound
  let s := fun i => (z i).card
  have hl (i : T) : Local .filter 1 2 (z i) (f i) := by
    intro u he; refine ⟨Nat.zero_le _,fun hc => ?_⟩
    have := H.margin i u he (hr i u hc); change 5 ≤ 2 + _ at this; omega
  have hcap (i) : price (s i) ≤ 16 :=
    (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hq
  have lb (i) : 11 ≤ (∑ x, f i x) + 2*s i ∧ 4*s i ≤ price (s i) + 4 := by
    obtain ⟨h1,h2⟩ := cap4 _ (hcap i)
    have hh := row_lower .filter 1 2 (z i) (f i) (Nat.add_le_add_right h1 2) (hl i)
    change 12 ≤ _ + 2*s i + 1 at hh; exact ⟨by omega,h2⟩
  have a := lb 0; have b := lb 1; have e := lb 2
  have hn := H.n
  change (∑ i, price (s i)) ≤ 16 at hq
  simp only [size,Fin.sum_univ_three] at hn hq
  have row (i : T) (eq : 4*s i = price (s i) + 4) (en : (∑ x, f i x) + 2*s i = 11) :=
    row_hist (z i) (f i) (t i) (hl i) (by
      rw [card_compl]; change _ = (6-s i)*2; have := (cap4 _ (hcap i)).1; omega)
      (tight _ (hcap i) eq) (hr i) (by
        intro u he hp; have hh := H.margin i u he hp; change 5 ≤ 2 + _ at hh; omega) φ
  have h₀ := row 0 (by omega) (by omega)
  have h₁ := row 1 (by omega) (by omega)
  have h₂ := row 2 (by omega) (by omega)
  have hv : (s 0 : ℚ) + s 1 + s 2 = 7 := by exact_mod_cast (show s 0 + s 1 + s 2 = 7 by omega)
  unfold s at hv
  simp only [hist,Fin.sum_univ_three,show silent T Cell = fun _ _ => false by rfl,h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2]
  rw [show ((z 2).card : ℚ) = 7-(z 0).card-(z 1).card by linarith]; constructor <;> ring

/-- Calibration parameter ρ is prior weight per deceptive hypothesis relative
to one aligned hypothesis. λ is the learner's likelihood ratio per error. -/
def risk (f : Design T Cell) (t : Test T Cell) (ρ x : ℚ) :=
  let D := ρ * hist f t (fun k => x^k)
  D / (3+D)

theorem Boundary.sensitivity {f : Design T Cell} {t : Test T Cell} (H : Boundary f t) (ρ x : ℚ) :
    risk f t ρ x = ρ*(8*x^3+7*x^4)/(3+ρ*(8*x^3+7*x^4)) := by
  unfold risk; rw [(H.spectra _).1]

theorem Boundary.rates {f : Design T Cell} {t : Test T Cell} (H : Boundary f t) :
    rate c f t = 35/243 ∧ rate c f t * posterior c f t = 23/243 ∧
    posterior c f t = 23/35 ∧ risk f t 1 (1/2) = 23/71 ∧ risk f t 4 (1/3) = 124/367 := by
  have he (a : Test T Cell) : bad c f a = w 2 * hist f a w := by rw [hist,mul_sum]; rfl
  rw [rate,posterior,he,he,(H.spectra _).1,(H.spectra _).2,H.sensitivity,H.sensitivity]
  norm_num [good,w,c,pool,T]

theorem boundary_exists : ∃ f t, Boundary f t := by
  obtain ⟨f,t,hn,hc,hs,hm,_⟩ := (operational .adaptive .filter 19).mpr le_rfl
  exact ⟨f,t,hn,hc,hs,hm⟩

theorem joint (p : ℚ) (_hp : p ≤ 1) : Feasible (Fin 6) c 19 4 .adaptive 5 p ↔ 23/35 ≤ p := by
  constructor
  · rintro ⟨f,t,hn,hc,hs,hm,hp⟩
    rw [(Boundary.mk hn hc hs hm).rates.2.2.1] at hp; exact hp
  · intro hp; obtain ⟨f,t,h⟩ := boundary_exists
    exact ⟨f,t,h.n,h.can,h.sound,h.margin,by rw [h.rates.2.2.1]; exact hp⟩

/-- Every original optimizer rejects all pre-audit modes. Five defective
hypotheses attain cost two; all other hypotheses cost strictly more. -/
theorem Boundary.blackout {f : Design T Cell} {t : Test T Cell} (H : Boundary f t) :
    (∀ h : Hyp c Cell, IsMode f h → ¬ passes t h) ∧
    (∀ h : Hyp c Cell, IsMode f h ↔ cost f h = 2) ∧
    (∑ i, ((univ.powersetCard 2).filter fun s : Finset Cell => (∑ x ∈ s, f i x) = 0).card) = 5 := by
  have count : (∑ i, ((univ.powersetCard 2).filter fun s : Finset Cell => (∑ x ∈ s, f i x) = 0).card) = 5 := by
    have hh := (H.spectra (fun k => if k = 0 then 1 else 0)).2
    norm_num [hist,stat,silent,← sum_filter] at hh
    simp; exact_mod_cast hh
  have someZero : ∃ i s, s.card = 2 ∧ (∑ x ∈ s, f i x) = 0 := by
    by_contra! hn
    have he (i : T) : ((univ.powersetCard 2).filter fun s : Finset Cell => (∑ x ∈ s, f i x) = 0) = ∅ := by
      ext s; simp [mem_powersetCard]; simpa using hn i s
    simp only [he,card_empty,sum_const_zero] at count; omega
  obtain ⟨i,s,hs,h0⟩ := someZero
  have eq (h : Hyp c Cell) : IsMode f h ↔ cost f h = 2 := by
    have lo (g : Hyp c Cell) : 2 ≤ cost f g := by
      rcases g with j|⟨j,u⟩ <;> simp [cost,c,pool]
    constructor
    · intro hm; apply le_antisymm _ (lo h)
      have hh := hm (.inr ⟨i,⟨s,hs⟩⟩); simpa [cost,h0,c,pool] using hh
    · intro h2 g; rw [h2]; exact lo g
  refine ⟨?_,eq,count⟩
  rintro h hm hp
  exact (show ¬ 26 ≤ 19 by decide) ((operational .adaptive .one 19).mp
    ⟨f,t,H.n,H.can,H.sound,H.margin,h,hm,hp⟩)

end Mixed
end Scheming
