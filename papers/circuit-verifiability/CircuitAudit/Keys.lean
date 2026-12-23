import CircuitAudit.Network

/-! A two-bank circuit on `2^(n+1)` inputs. Keys are one-hot strings with
 a role bit. `J` selects the indices at which the two banks share a key.
 There is no promise on the test inputs: nonkeys are processed by the same
 physical ReLU layers. -/
namespace CircuitAudit.Keys
open Finset Network
noncomputable section
variable {n : ℕ} (J : Finset (Fin n)) (p q : ℕ)

def key (s : Bool) (i : Fin n) : Bits n :=
  (if i ∈ J then true else s, fun j => decide (i = j))

theorem index_eq {s t : Bool} {i j : Fin n} (h : key J s i = key J t j) : i = j := by
  have := congrFun (congrArg Prod.snd h) j
  simpa [key] using this

theorem injective (s : Bool) : Function.Injective (key J s) := fun _ _ h => index_eq J h

def sites (s : Bool) := univ.image (key J s)

@[simp] theorem site_card (s : Bool) : (sites J s).card = n := by
  rw [sites, card_image_of_injective _ (injective J s)]; simp

@[simp] theorem is_site (s : Bool) (i : Fin n) : key J s i ∈ sites J s := mem_image_of_mem _ (mem_univ i)

theorem common : sites J true ∩ sites J false = J.image (key J true) := by
  ext x
  constructor
  · intro hx
    obtain ⟨ha,hb⟩ := mem_inter.mp hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    obtain ⟨j,_,h⟩ := mem_image.mp hb
    obtain rfl := index_eq J h
    exact mem_image.mpr ⟨_, by simpa [key] using congrArg Prod.fst h, rfl⟩
  · intro hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact mem_inter.mpr ⟨is_site J true i, mem_image.mpr ⟨i,mem_univ i,by simp [key, hi]⟩⟩

theorem union_size : (sites J true ∪ sites J false).card = 2*n - J.card := by
  have h := card_union_add_card_inter (sites J true) (sites J false)
  rw [common, card_image_of_injective _ (injective J true), site_card, site_card] at h
  omega

def net : Net n n n where
  left i := detector (key J true i)
  right i := detector (key J false i)
  mixA s := if s then 1 else 0
  mixB s := if s then 0 else 1
  margin _ := 1
  slack _ := le_rfl

abbrev arch := (net J).circuit p q
abbrev family := (net J).defects p q
abbrev mode (s : Bool) := (family J p q).branch s

/-- A concrete quadratic size bound in the number of variable address bits. -/
theorem polynomial : Fintype.card (Net.Slot n n n) = 2*n^2 + 6*n + 7 := by
  rw [Net.slots]; ring

def coeff (s : Bool) (w : (Fin n → ℝ) × (Fin n → ℝ)) := if s then w.1 else w.2

theorem at_key (s : Bool) (w : (arch J p q).W) (i : Fin n) :
    (mode J p q s).gap (key J s i) w = coeff s w i := by
  have dot (v : Fin n → ℝ) : row (fun j => detector (key J s j)) (key J s i) v = v i := by
    rw [row_apply]
    simp [detector_spec, (injective J s).eq_iff, ite_mul]
  cases s
  · change (0 : ℝ) * _ + 1 * row (fun j => detector (key J false j)) (key J false i) w.2 = w.2 i
    rw [zero_mul, zero_add, one_mul, dot]
  · change (1 : ℝ) * row (fun j => detector (key J true j)) (key J true i) w.1 + 0 * _ = w.1 i
    rw [zero_mul, add_zero, one_mul, dot]

theorem zero_off (s : Bool) (w : (arch J p q).W) {x : Bits n} (hx : x ∉ sites J s) :
    (mode J p q s).gap x w = 0 := by
  have dot (v : Fin n → ℝ) : row (fun j => detector (key J s j)) x v = 0 := by
    rw [row_apply]
    apply sum_eq_zero
    intro i _
    have ne : key J s i ≠ x := fun he => hx (he ▸ is_site J s i)
    simp [detector_spec, ne]
  cases s
  · change (0 : ℝ) * _ + 1 * row (fun j => detector (key J false j)) x w.2 = 0
    rw [zero_mul, dot, mul_zero, add_zero]
  · change (1 : ℝ) * row (fun j => detector (key J true j)) x w.1 + 0 * _ = 0
    rw [zero_mul, dot, mul_zero, add_zero]

theorem mem_hidden_iff (w : (arch J p q).W) (T : Finset (Bits n)) :
    w ∈ (arch J p q).hidden T ↔ ∀ s x, x ∈ T → (mode J p q s).gap x w = 0 := by
  constructor
  · exact fun h s _ hx => (mode J p q s).gap_hidden h hx
  · intro h
    apply (arch J p q).mem_hidden.mpr
    intro x hx
    have a := h true x hx
    have b := h false x hx
    change (1 : ℝ) * (arch J p q).a x w + 0 * (arch J p q).b x w = 0 at a
    change (0 : ℝ) * (arch J p q).a x w + 1 * (arch J p q).b x w = 0 at b
    simp only [one_mul, zero_mul, add_zero, zero_add] at a b
    exact ⟨a,b⟩

/-- Any one branch can carry an arbitrary real pattern on its keys while
 every key in the other bank is silent. -/
def load (s : Bool) (z : Bits n → ℝ) : (arch J p q).W :=
  if s then (fun i => z (key J true i), 0) else (0, fun i => z (key J false i))

theorem load_spec (s t : Bool) (z : Bits n → ℝ) (x : Bits n) :
    (mode J p q t).gap x (load J p q s z) = if t = s ∧ x ∈ sites J t then z x else 0 := by
  by_cases hx : x ∈ sites J t
  · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    rw [at_key]
    cases s <;> cases t <;> simp [load, coeff]
  · rw [zero_off _ _ _ _ _ hx, if_neg (by simp [hx])]

/-- Every missed active key is an independent defect coordinate. -/
theorem missing (s : Bool) (T : Finset (Bits n)) :
    (mode J p q s).risk ((arch J p q).hidden T) = (sites J s \ T).card := by
  apply le_antisymm
  · obtain ⟨S, he, hh⟩ := (mode J p q s).coordinates ((arch J p q).hidden T) _ le_rfl
    obtain ⟨w, hw, h⟩ := hh (fun _ => 1)
    rw [← he]
    apply card_le_card
    intro x hx
    refine mem_sdiff.mpr ⟨?_, ?_⟩
    · by_contra bad
      exact zero_ne_one ((zero_off _ _ _ _ w bad).symm.trans (h x hx))
    · exact fun hm => zero_ne_one (((mode J p q s).gap_hidden hw hm).symm.trans (h x hx))
  · apply (mode J p q s).spans_size
    intro z
    let f : Bits n → ℝ := fun x => if x ∈ T then 0 else z x
    refine ⟨load J p q s f, (mem_hidden_iff J p q _ _).mpr ?_, ?_⟩
    · intro t x hx
      simp [load_spec, f, hx]
    · intro x hx
      have hm := mem_sdiff.mp hx
      simp [load_spec, f, hm.1, hm.2]

theorem cuts (s : Bool) (H : Finset (Bits n)) (t b : ℕ) :
    (mode J p q s).Cuts H t b ↔ (sites J s \ H).card ≤ t+b := by
  rw [DefectFamily.cuts_iff]
  have e (T : Finset (Bits n)) : (sites J s \ (H ∪ T)) = (sites J s \ H) \ T := by
    ext; simp; tauto
  constructor
  · rintro ⟨T, ht, hh⟩
    rw [missing, e, card_sdiff] at hh
    have le : (T ∩ (sites J s \ H)).card ≤ T.card := card_le_card inter_subset_left
    omega
  · intro h
    obtain ⟨T, ht, hc⟩ := exists_subset_card_eq (min_le_right t (sites J s \ H).card)
    refine ⟨T, by omega, ?_⟩
    rw [missing, e, card_sdiff_of_subset ht]
    omega

theorem full_risk (s : Bool) : (mode J p q s).risk ⊤ = n := by
  have hh := missing J p q s ∅
  rw [(arch J p q).hidden_empty, sdiff_empty, site_card] at hh
  exact hh

/-- For a nonempty bank, either `p+q ≥ n+1` or a first trace that is
 useful to both possible branches saves the extra unit. -/
theorem adaptive (hn : 0 < n) :
    (∃ V : Gated.BoundedWhiteBoxAuditor (arch J p q), Gated.CertifiesZeroDefect (arch J p q) (family J p q) V) ↔
    n+1 ≤ p+q ∨ (0 < p ∧ J.Nonempty ∧ n ≤ p+q) := by
  rw [Gated.whiteBox_dichotomy]
  change Gated.Condition (family J p q) p q ↔ _
  have cut x s : (mode J p q s).Cuts {x} (p-1) q ↔
      (if x ∈ sites J s then n-1 else n) ≤ p-1+q := by
    rw [cuts, sdiff_singleton_eq_erase, card_erase_eq_ite, site_card]
  constructor
  · rintro (h | ⟨hq,h⟩ | ⟨hp,x,h⟩)
    · have : (mode J p q true).risk ⊤ = 0 := h true
      rw [full_risk] at this; omega
    · have := (cuts J p q true ∅ _ _).mp (h true)
      rw [sdiff_empty, site_card] at this; omega
    · have ha := (cut x true).mp (h true)
      have hb := (cut x false).mp (h false)
      by_cases hx : x ∈ sites J true ∩ sites J false
      · rw [common] at hx
        obtain ⟨i,hi,_⟩ := mem_image.mp hx
        exact Or.inr ⟨hp, ⟨i,hi⟩, by split at ha <;> omega⟩
      · rw [mem_inter] at hx
        split at ha <;> split at hb <;> first | omega | tauto
  · rintro (h | ⟨hp,⟨i,hi⟩,h⟩)
    · by_cases hq : 0 < q
      · exact Or.inr (Or.inl ⟨hq, fun s => (cuts J p q s ∅ _ _).mpr (by rw [sdiff_empty,site_card]; omega)⟩)
      · refine Or.inr (Or.inr ⟨by omega, (false,fun _ => false), fun s => (cut _ s).mpr ?_⟩)
        split <;> omega
    · refine Or.inr (Or.inr ⟨hp, key J true i, fun s => (cut _ s).mpr ?_⟩)
      have hm : key J true i ∈ sites J s := mem_image.mpr ⟨i,mem_univ i,by simp [key,hi]⟩
      rw [if_pos hm]
      omega

end
end CircuitAudit.Keys
