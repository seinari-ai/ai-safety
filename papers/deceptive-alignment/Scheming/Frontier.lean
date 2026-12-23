import Scheming.Auditing
import Scheming.Family

/-! Joint design. The attainable frontier of two experiments (teaching and
inspection) reduces to three integers per type. The reduction dominates all
nonnegative convex losses on mask exposure, not just the specified posterior. -/
namespace Scheming
open Finset
variable {I X : Type}

/-- u unprobed cells; b exposures each, with one extra on h of them. -/
structure Row where
  u : ℕ
  b : ℕ
  h : ℕ
  extra : h ≤ u

def Row.samples (a : Row) := a.u*a.b + a.h

def Row.stat (a : Row) (r : ℕ) (φ : ℕ → ℚ) := kernel a.u a.b a.h r φ

def Row.safe (a : Row) (r k : ℕ) := a.u < r ∨ k ≤ r*a.b + (r - (a.u-a.h))

def Budget [Fintype I] (M n q : ℕ) (m : Mode) (a : I → Row) :=
  (∀ i, (a i).u ≤ M) ∧ (∑ i, (a i).samples) ≤ n ∧ Fits q (fun i => M - (a i).u) m

def stat [Fintype X] (f : X → ℕ) (t : Finset X → Bool) (r : ℕ) (φ : ℕ → ℚ) :=
  ∑ s ∈ (univ.powersetCard r).filter (fun s => t s = false), φ (∑ x ∈ s, f x)

variable [Fintype X]

private theorem stat_shortfall (f : X → ℕ) (t : Finset X → Bool) (r k : ℕ) :
    stat f t r (shortfall k) ≤ 0 ↔
      ∀ s : Finset X, s.card = r → t s = false → k ≤ ∑ x ∈ s, f x := by
  let p := (univ.powersetCard r).filter (fun s : Finset X => t s = false)
  have hh (s : Finset X) (_ : s ∈ p) : 0 ≤ shortfall k (∑ x ∈ s, f x) := by
    unfold shortfall; positivity
  have he : stat f t r (shortfall k) ≤ 0 ↔ stat f t r (shortfall k) = 0 :=
    ⟨fun h => le_antisymm h (sum_nonneg hh), fun h => h.le⟩
  rw [he,stat,sum_eq_zero_iff_of_nonneg hh]
  simp [p,shortfall,mem_powersetCard,Nat.sub_eq_zero_iff_le]

private theorem row_design (a : Row) (hm : a.u ≤ Fintype.card X) [DecidableEq X] :
    ∃ (u high : Finset X) (f : X → ℕ), u.card = a.u ∧ high.card = a.h ∧
      Flat u f a.b high ∧ (∑ x, f x) = a.samples := by
  obtain ⟨u,_,hu⟩ := exists_subset_card_eq (s := (univ : Finset X)) (by simpa using hm)
  obtain ⟨high,hh,he⟩ := exists_subset_card_eq (s := u) (n := a.h) (hu.symm ▸ a.extra)
  let f := fun x => if x ∈ u then a.b + (if x ∈ high then 1 else 0) else 0
  have hf : Flat u f a.b high := ⟨hh,fun x hx => by simp [f,hx]⟩
  refine ⟨u,high,f,hu,he,hf,?_⟩
  rw [← sum_subset (subset_univ u) (fun x _ hx => show f x = 0 by simp [f,hx]),hf.size,hu,he]; rfl

theorem Row.safe_iff (a : Row) (r k : ℕ) : a.safe r k ↔ a.stat r (shortfall k) ≤ 0 := by
  obtain ⟨u,high,f,hu,he,hf,_⟩ := row_design (X := Fin a.u) a (by simp)
  have hh := (zero_shortfall u f r k).trans (hf.minimum r k)
  rw [hf.spectrum_eq,hu,he] at hh
  exact hh.symm

variable [DecidableEq X]

private theorem clear_iff (z s : Finset X) : Clear z s ↔ s ⊆ zᶜ := by
  constructor
  · intro h x hx; exact mem_compl.mpr (fun hz => h x hz hx)
  · intro h x hx hs; exact mem_compl.mp (h hs) hx

theorem screen_stat (z : I → Finset X) (i : I) (f : X → ℕ) (r : ℕ) (φ : ℕ → ℚ) :
    stat f (screen z i) r φ = spectrum (z i)ᶜ f r φ := by
  have he : ((univ.powersetCard r).filter (fun s => screen z i s = false)) = (z i)ᶜ.powersetCard r := by
    ext; simp [screen_pass,clear_iff,mem_powersetCard,and_comm]
  rw [stat,he]; rfl

variable [Fintype I] [DecidableEq I]

/-- Converse: replace any feasible protocol, with a single common choice of
integer rows, even when competence or the exposure loss changes after design. -/
theorem compress {f : Design I X} {t : Test I X} {m : Mode} {n q : ℕ}
    (hn : size f ≤ n) (hc : Can q t m) (hs : Sound t) :
    ∃ a : I → Row, Budget (Fintype.card X) n q m a ∧
      ∀ i r φ, ConvexLoss φ → (∀ k, 0 ≤ φ k) → (a i).stat r φ ≤ stat (f i) (t i) r φ := by
  obtain ⟨z,hz,hr⟩ := extract hc hs
  choose g b high hf htotal himp using fun i => balance (z i)ᶜ (f i)
  let a := fun i => Row.mk (z i)ᶜ.card (b i) (high i).card (card_le_card (hf i).1)
  refine ⟨a,⟨fun i => card_le_univ _,?_,?_⟩,?_⟩
  · apply le_trans _ hn; apply sum_le_sum; intro i _
    change (z i)ᶜ.card * b i + (high i).card ≤ _
    rw [← (hf i).size,htotal]; exact sum_le_sum_of_subset (subset_univ _)
  · apply fits_mono _ hz; intro i; simp only [a,card_compl]; omega
  · intro i r φ hcv hnn
    change kernel (z i)ᶜ.card (b i) (high i).card r φ ≤ _
    rw [← (hf i).spectrum_eq]
    apply le_trans (himp i r φ hcv)
    apply sum_le_sum_of_subset_of_nonneg _ (fun s _ _ => hnn _)
    intro s hmem
    obtain ⟨hu,hc⟩ := mem_powersetCard.mp hmem
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,hc⟩,hr i s ((clear_iff ..).mpr hu)⟩

/-- Achievability: one training design and one test realize the entire scalar
spectrum exactly. There is no loss from integer rounding or coding. -/
theorem realize {a : I → Row} {m : Mode} {n q : ℕ}
    (h : Budget (Fintype.card X) n q m a) :
    ∃ (f : Design I X) (t : Test I X), size f ≤ n ∧ Can q t m ∧ Sound t ∧
      ∀ i r φ, stat (f i) (t i) r φ = (a i).stat r φ := by
  choose u high f hu he hf hs using fun i => row_design (a i) (h.1 i)
  let z := fun i => (u i)ᶜ
  refine ⟨f,screen z,?_,implement z ?_,screen_sound z,?_⟩
  · unfold size; simp only [hs]; exact h.2.1
  · simp only [z,card_compl,hu]; exact h.2.2
  · intro i r φ; rw [screen_stat]; simp only [z,compl_compl,(hf i).spectrum_eq,hu,he]; rfl

/-- L=a rules out strict deceptive winners, L=a+1 also rules out ties. L=0
asks just for the posterior constraint. -/
def Feasible (X : Type) [Fintype X] [DecidableEq X] (c : Model I) (n q : ℕ) (m : Mode)
    (L : ℕ) (p : ℚ) :=
  ∃ (f : Design I X) (t : Test I X), size f ≤ n ∧ Can q t m ∧ Sound t ∧
    Margin c f t L ∧ posterior c f t ≤ p

def Criterion (c : Model I) (M n q : ℕ) (m : Mode) (L : ℕ) (p : ℚ) :=
  ∃ a : I → Row, Budget M n q m a ∧
    (∀ i, (a i).safe (c.r i) (L - c.d i)) ∧
    (1-p) * (∑ i, w (c.d i) * (a i).stat (c.r i) w) ≤ p * good c

/-- Joint finite-budget phase diagram, for fixed slates and adaptive trees.
Both constraints have to hold for the same integer allocation. -/
theorem frontier [Nonempty I] (c : Model I) (n q : ℕ) (m : Mode) (L : ℕ)
    {p : ℚ} (hp : p ≤ 1) :
    Feasible X c n q m L p ↔ Criterion c (Fintype.card X) n q m L p := by
  constructor
  · rintro ⟨f,t,hn,hc,hs,hm,hr⟩
    obtain ⟨a,ha,himp⟩ := compress hn hc hs
    refine ⟨a,ha,?_,?_⟩
    · intro i; rw [Row.safe_iff]
      apply le_trans (himp i _ _ (shortfall_convex _) (fun k => by unfold shortfall; positivity))
      rw [stat_shortfall]; intro s he ht; have := hm i s he ht; omega
    · apply le_trans _ ((posterior_le ..).mp hr)
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hp)
      exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (himp i _ _ w_convex (fun k => (w_pos k).le)) (w_pos _).le
  · rintro ⟨a,ha,hm,hr⟩
    obtain ⟨f,t,hn,hc,hs,he⟩ := realize (X := X) ha
    refine ⟨f,t,hn,hc,hs,?_,?_⟩
    · intro i s hcard hpass
      have h := (Row.safe_iff ..).mp (hm i)
      rw [← he,stat_shortfall] at h
      have := h s hcard hpass; omega
    · rw [posterior_le]; change (1-p) * (∑ i, w (c.d i) * stat (f i) (t i) (c.r i) w) ≤ _
      simp only [he]; exact hr

end Scheming
