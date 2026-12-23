import Unlearning.Identification
import Mathlib.FieldTheory.Finiteness
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A finite task drawn uniformly. An observer sees a public release, then an
arbitrary transcript from an alphabet `A`. In the converse we even allow the
transcript to depend on the whole state. Achievability uses the target and
public release alone. -/
noncomputable section
namespace Unlearning
open Finset Module LinearMap Function
open scoped Classical

variable {X Y Z A : Type*}

/-- All states indistinguishable at the public output on `x`. -/
def cell [Fintype X] (R : X → Z) (x : X) : Finset X :=
  univ.filter fun y => R y = R x

@[simp] theorem mem_cell [Fintype X] {R : X → Z} {x y : X} :
    y ∈ cell R x ↔ R y = R x := by simp [cell]

theorem cell_nonempty [Fintype X] (R : X → Z) (x : X) : (cell R x).Nonempty :=
  ⟨x, mem_cell.mpr rfl⟩

theorem cell_eq [Fintype X] {R : X → Z} {x y : X} (h : R x = R y) :
    cell R x = cell R y := by ext; simp [h]

/-- Number of still possible task values. -/
def width (H : X → Y) (s : Finset X) : ℕ := (s.image H).card

theorem width_card [Fintype Y] (H : X → Y) (s : Finset X) : width H s ≤ Fintype.card Y :=
  card_le_univ _

/-- Actual correct predictions, not the number of possible messages. -/
def wins (H : X → Y) (s : Finset X) (send : X → A) (read : A → Y) : ℕ :=
  (s.filter fun x => read (send x) = H x).card

/-- Pack the target labels into rows of `|A|` slots. The heaviest row captures
at least a `1 / rows` fraction of the states, with arbitrary multiplicities. -/
theorem pack [Fintype A] {s : Finset X} (hs : s.Nonempty) (H : X → Y)
    {rows : ℕ} (hr : 0 < rows) (h : width H s ≤ rows * Fintype.card A) :
    ∃ (send : Y → A) (read : A → Y), s.card ≤ wins H s (send ∘ H) read * rows := by
  let L := s.image H
  have hL := hs.image H
  let : Nonempty (↥L) := ⟨⟨hL.choose, hL.choose_spec⟩⟩
  let : NeZero rows := ⟨hr.ne'⟩
  have size : Fintype.card ↥L ≤ Fintype.card (Fin rows × A) := by
    simpa [Fintype.card_prod, L, width] using h
  obtain ⟨e⟩ := Embedding.nonempty_of_card_le size
  let code (y : Y) := e (if hy : y ∈ L then ⟨y, hy⟩ else Classical.choice inferInstance)
  let row (x : X) := (code (H x)).1
  obtain ⟨b, _, hb⟩ := univ.exists_max_image (fun k => (s.filter (fun x => row x = k)).card)
    Finset.univ_nonempty
  let send (y : Y) := (code y).2
  let read (a : A) : Y := (invFun e (b, a)).val
  refine ⟨send, read, ?_⟩
  have hle := card_le_mul_card_image_of_maps_to (s := s) (t := univ) (f := row)
    (fun x _ => mem_univ _) _ hb
  rw [card_univ, Fintype.card_fin] at hle
  refine hle.trans (Nat.mul_le_mul_right rows (card_le_card ?_))
  intro x hx
  obtain ⟨hxs, hxb⟩ := mem_filter.mp hx
  refine mem_filter.mpr ⟨hxs, ?_⟩
  have he : (b, (send ∘ H) x) = code (H x) := Prod.ext hxb.symm rfl
  have hxL : H x ∈ L := mem_image_of_mem H hxs
  unfold read
  rw [he]
  simp only [code, dif_pos hxL, leftInverse_invFun e.injective _]

/-- Zero error on a cell has a necessary and sufficient support condition. -/
theorem zero_error_iff [Fintype A] {s : Finset X} (hs : s.Nonempty) (H : X → Y) :
    (∃ (send : X → A) (read : A → Y), ∀ x ∈ s, read (send x) = H x) ↔
      width H s ≤ Fintype.card A := by
  constructor
  · rintro ⟨send, read, ok⟩
    have sub : s.image H ⊆ univ.image read := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨send x, mem_univ _, ok x hx⟩
    exact (card_le_card sub).trans (card_image_le.trans (le_of_eq card_univ))
  · intro h
    obtain ⟨send, read, w⟩ := pack (A := A) hs H (rows := 1) (by decide) (by simpa using h)
    rw [mul_one] at w
    exact ⟨send ∘ H, read, card_filter_eq_iff.mp (le_antisymm (card_filter_le _ _) w)⟩

/-- Glue local strategies into a single release-dependent rule. The rule gets
`R x`, never an oracle for the particular state naming its cell. -/
theorem public_choice [Fintype X] {B : Type*} [Nonempty B] (R : X → Z)
    (P : Finset X → B → Prop) (h : ∀ x, ∃ b, P (cell R x) b) :
    ∃ policy : Z → B, ∀ x, P (cell R x) (policy (R x)) := by
  have hex : ∀ z, ∃ b, ∀ x, R x = z → P (cell R x) b := by
    intro z
    by_cases hz : ∃ x, R x = z
    · obtain ⟨y, rfl⟩ := hz
      obtain ⟨b, hb⟩ := h y
      exact ⟨b, fun x hx => (cell_eq hx).symm ▸ hb⟩
    · exact ⟨Classical.choice inferInstance, fun x hx => (hz ⟨x, hx⟩).elim⟩
  choose f hf using hex
  exact ⟨f, fun x => hf (R x) x rfl⟩

section Linear
variable {K V : Type*} [Field K] [Fintype K] [AddCommGroup V] [Module K V]
  [Fintype V] [FiniteDimensional K V] [AddCommGroup Y] [Module K Y]
  [AddCommGroup Z] [Module K Z]

private theorem translate_card (S : Submodule K Y) [FiniteDimensional K S] (s : Finset Y)
    (a : Y) (h : ∀ y, y ∈ s ↔ y - a ∈ S) : s.card = Fintype.card K ^ finrank K S := by
  let f : ↥s → S := fun y => ⟨y.val - a, (h _).mp y.property⟩
  have hf : Bijective f := by
    constructor
    · exact fun _ _ he => Subtype.ext (sub_left_inj.mp (congrArg Subtype.val he))
    · intro z
      refine ⟨⟨z.val + a, (h _).mpr (by simp)⟩, Subtype.ext ?_⟩
      exact add_sub_cancel_right _ _
  have hh := Nat.card_congr (Equiv.ofBijective f hf)
  rw [Module.natCard_eq_pow_finrank (K := K) (V := ↥S), Nat.card_eq_fintype_card,
    Fintype.card_coe, Nat.card_eq_fintype_card] at hh
  exact hh

theorem cell_card (R : V →ₗ[K] Z) (x : V) :
    (cell R x).card = Fintype.card K ^ finrank K R.ker := by
  apply translate_card R.ker _ x
  intro y
  simp [map_sub, sub_eq_zero]

theorem width_linear (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (x : V) :
    width H (cell R x) = Fintype.card K ^ defect H R := by
  apply translate_card (R.ker.map H) _ (H x)
  intro y
  rw [mem_image, Submodule.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z - x, by simp [map_sub, mem_cell.mp hz], map_sub H z x⟩
  · rintro ⟨z, hz, he⟩
    exact ⟨z + x, by simp [show R z = 0 from hz], by rw [map_add, he, sub_add_cancel]⟩

theorem cell_balance (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (x : V) :
    (cell R x).card = (cell (R.prod H) x).card * Fintype.card K ^ defect H R := by
  rw [cell_card, cell_card, ker_prod, ← pow_add, add_comm, defect, rank_split]

/-- Count distinct transcripts, irrespective of how their symbols were chosen. -/
theorem support_converse (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (x : V) (t : ℕ)
    (send : V → A) (read : A → Y) (hw : width send (cell R x) ≤ Fintype.card K ^ t) :
    wins H (cell R x) send read * Fintype.card K ^ (defect H R - t) ≤ (cell R x).card := by
  by_cases ht : defect H R ≤ t
  · rw [Nat.sub_eq_zero_of_le ht, pow_zero, mul_one]
    exact card_filter_le _ _
  let S := (cell R x).filter fun z => read (send z) = H z
  have bound : S.card ≤ (cell (R.prod H) x).card * Fintype.card K ^ t := by
    refine le_trans ?_ (Nat.mul_le_mul_left _ hw)
    apply card_le_mul_card_image_of_maps_to (f := send)
      (fun _ h => mem_image_of_mem send (mem_filter.mp h).1)
    intro a _
    by_cases ha : (S.filter fun z => send z = a).Nonempty
    · obtain ⟨z, hz⟩ := ha
      obtain ⟨hzS, hza⟩ := mem_filter.mp hz
      obtain ⟨hzR, hzH⟩ := mem_filter.mp hzS
      rw [cell_card, ← cell_card (R.prod H) z]
      apply card_le_card
      intro y hy
      obtain ⟨hyS, hya⟩ := mem_filter.mp hy
      obtain ⟨hyR, hyH⟩ := mem_filter.mp hyS
      exact mem_cell.mpr (Prod.ext ((mem_cell.mp hyR).trans (mem_cell.mp hzR).symm)
        (hyH.symm.trans ((congrArg read (hya.trans hza.symm)).trans hzH)))
    · rw [Finset.not_nonempty_iff_eq_empty.mp ha, card_empty]
      exact Nat.zero_le _
  refine (Nat.mul_le_mul_right _ bound).trans_eq ?_
  rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (le_of_not_ge ht), ← cell_balance]

/-- Upper bound on successes. Even an arbitrary function of the hidden state in
place of an adaptive transcript cannot beat the count. -/
theorem wins_converse (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (x : V) (t : ℕ)
    (send : V → Fin t → K) (read : (Fin t → K) → Y) :
    wins H (cell R x) send read * Fintype.card K ^ (defect H R - t) ≤ (cell R x).card := by
  apply support_converse
  simpa [Fintype.card_fun] using width_card send (cell R x)

/-- Exact conditional Bayes recovery curve: `q^(-max(0,d-t))`. One public policy
attains equality in every cell. The equality is in integers, including at `t=0`. -/
theorem exact_curve (H : V →ₗ[K] Y) (R : V →ₗ[K] Z) (t : ℕ) :
    ∃ policy : Z → ((Y → Fin t → K) × ((Fin t → K) → Y)), ∀ x,
      wins H (cell R x) ((policy (R x)).1 ∘ H) (policy (R x)).2 *
        Fintype.card K ^ (defect H R - t) = (cell R x).card := by
  apply public_choice (B := (Y → Fin t → K) × ((Fin t → K) → Y)) R
    (fun s p => wins H s (p.1 ∘ H) p.2 *
    Fintype.card K ^ (defect H R - t) = s.card)
  intro x
  have hw : width H (cell R x) ≤ Fintype.card K ^ (defect H R - t) * Fintype.card (Fin t → K) := by
    rw [width_linear, Fintype.card_fun, Fintype.card_fin, ← pow_add]
    exact Nat.pow_le_pow_right Fintype.card_pos (by omega)
  obtain ⟨send, read, hl⟩ := pack (cell_nonempty R x) H (Nat.pow_pos Fintype.card_pos) hw
  exact ⟨(send, read), (wins_converse H R x t (send ∘ H) read).antisymm hl⟩

end Linear
end Unlearning
