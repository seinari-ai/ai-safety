import Approx.Small

/-! # One scalar distinguishes both obstructions to a Radon lower bound

On 2m+2 labels, disjoint laws that can both reject occupy complementary
faces of size m+1. A marked coordinate distinguishes these pairs. An
additional term on laws with a smaller maximum prevents agreement on a
label of zero mass. These two jobs can use the same scalar.
-/

noncomputable section
open Module Finset
open scoped Classical
namespace ConvexReports.Approx.Pin
open Targets Targets.Sphere

variable {X Y : Type*} [Fintype X] [Fintype Y] {e : X ↪ Y} {ε τ : ℝ} {m : ℕ}

theorem rejects {p : Law X} (h : none ∈ near (reject Y τ) ε (push e p).val) :
    ∀ i, p.val i ≤ τ+ε := by
  intro i
  have hh := h (some (e i))
  simp only [reject_value,Reject.score,push_val] at hh; linarith

theorem accepts {p : Law X} {i : Y} (h : some i ∈ near (reject Y τ) ε (push e p).val)
    (h₀ : (push e p).val i ≤ 0) : ∀ j, p.val j ≤ ε := by
  intro j
  have hh := h (some (e j))
  simp only [reject_value,Reject.score,push_val] at hh; linarith

variable [Nonempty X] {p q : Law X} {z : X}

def signal (z : X) (m : ℕ) (ε : ℝ) (p : Law X) :=
  max 0 (1 - (m+1:ℝ)*peak p) + (1 - (m+1:ℝ)*ε)/2 * p.val z

theorem continuous : Continuous (signal z m ε) :=
  (continuous_const.max (continuous_const.sub (continuous_const.mul peak_continuous))).add
    (continuous_const.mul ((continuous_apply z).comp continuous_subtype_val))

theorem flat (h : #(supp p) ≤ m+1) :
    signal z m ε p = (1 - (m+1:ℝ)*ε)/2 * p.val z := by
  have hh : 1 ≤ ((m+1:ℕ):ℝ)*peak p := by
    by_contra! hp
    have := large hp p (fun i => le_sup' _ (mem_univ i)); omega
  push_cast at hh
  rw [signal,max_eq_left (sub_nonpos.mpr hh),zero_add]

theorem forced (hn : Fintype.card X = 2*m+2) (he : (m+1:ℝ)*ε < 1)
    (hd : Disjoint (supp p) (supp q)) (hs : signal z m ε p = signal z m ε q) :
    ¬ ∀ i, p.val i ≤ ε := by
  intro hp
  have hb : m+1 < #(supp p) := large (by push_cast; exact he) p hp
  have hu := card_le_univ (supp p ∪ supp q)
  rw [card_union_of_disjoint hd] at hu
  rw [flat (by omega : #(supp q) ≤ m+1),signal] at hs
  have ht : peak p ≤ ε := sup'_le _ _ (fun i _ => hp i)
  have hc : 0 ≤ (1 - (m+1:ℝ)*ε)/2 := by linarith
  linarith only [he,hs,le_max_right (0:ℝ) (1 - (m+1:ℝ)*peak p),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ (m+1:ℝ) by positivity),
    mul_nonneg hc (p.property.1 z),mul_le_mul_of_nonneg_left (Gate.prob q z) hc]

theorem partition (hn : Fintype.card X = 2*m+2) (he : (m+1:ℝ)*ε < 1)
    (hd : Disjoint (supp p) (supp q)) (hs : signal z m ε p = signal z m ε q)
    (hp : m < #(supp p)) (hq : m < #(supp q)) : False := by
  have hu := card_le_univ (supp p ∪ supp q)
  rw [card_union_of_disjoint hd] at hu
  rw [flat (by omega : #(supp p) ≤ m+1),flat (by omega : #(supp q) ≤ m+1)] at hs
  have hx := mul_left_cancel₀ (show (1 - (m+1:ℝ)*ε)/2 ≠ 0 by linarith) hs
  have ht : supp p ∪ supp q = univ := eq_univ_of_card _ (by rw [card_union_of_disjoint hd]; omega)
  have hw : z ∈ supp p ∪ supp q := ht.symm ▸ mem_univ z
  have hc : z ∈ supp p ↔ z ∈ supp q := by simp [supp,hx]
  rcases mem_union.mp hw with h|h
  · exact disjoint_left.mp hd h (hc.mp h)
  exact disjoint_left.mp hd (hc.mpr h) h

omit [Nonempty X] in
theorem lower (Y : Type*) [Fintype Y] (hε : 0 ≤ ε) (hh : (m:ℝ)*(τ+ε) < 1)
    (he : (m+1:ℝ)*ε < 1) (hn : 2*m+2 ≤ Fintype.card Y) :
    2*m ≤ dim (reject Y τ) hε := by
  let Z := Fin (2*m+2)
  have hz : Fintype.card Z = 2*m+2 := Fintype.card_fin _
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card Z ≤ Fintype.card Y by omega)
  have hc := face (G := fun p => near (reject Y τ) ε p.val) e (via (spec _ hε))
  have h : Fintype.card Z - 1 ≤ dim (reject Y τ) hε + 1 := by
    rw [← dim_coord (dim (reject Y τ) hε)]
    apply constrained (signal (0 : Z) m ε) continuous _ hc
    intro p q hd hs
    refine Set.disjoint_left.mpr (fun a ha hb => ?_)
    cases a with
    | none => exact partition hz he hd hs (large hh p (rejects ha)) (large hh q (rejects hb))
    | some i =>
      exact supported_pair (e := e) (i := i) hd
        (lt_of_not_ge fun h => forced hz he hd hs (accepts ha h))
        (lt_of_not_ge fun h => forced hz he hd.symm hs.symm (accepts hb h))
  omega

end ConvexReports.Approx.Pin
