import Approx.Position
import Approx.Tilt

/-! # Fixing an item at a chosen discount

The optimum on this smaller action set needs n−2 contrasts. Swapping
one item into the chosen seat charges at most the discount displacement.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Approx.Position
open Chain Targets

variable {X : Type*} [DecidableEq X] [Fintype X] {d : ℕ → ℝ} {ε : ℝ} {j : ℕ}

def raw (X : Type*) [DecidableEq X] [Fintype X] (d : ℕ → ℝ) :=
  binary (X := X) {1} (fun _ => 1) (drop d)

/-- The total discount is independent of the list. -/
theorem total (d : ℕ → ℝ) (a : Order X) :
    ∑ i, d (seat a i) = ∑ j : Fin (Fintype.card X), d (j.val+1) := by
  let f (i : X) : Fin (Fintype.card X) := ⟨a.val.idxOf i,(limits a i).2⟩
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i,hi⟩ := filled a (j := j.val + 1) (by omega) j.isLt
    exact ⟨i,Fin.ext (Nat.succ.inj hi)⟩
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hs,by simp⟩)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

abbrev Fixed (z : X) (j : ℕ) := {a : Order X // seat a z = j}

theorem put (z : X) (hj : 1 ≤ j) (hn : j ≤ Fintype.card X) (a : Order X) :
    ∃ i, seat a i = j ∧ seat (renamed a (Equiv.swap z i)) z = j := by
  obtain ⟨i,hi⟩ := filled a hj hn
  exact ⟨i,hi,by rw [switched,Equiv.swap_apply_left,hi]⟩

theorem margin (p : Law (Finset X)) (i : X) :
    0 ≤ mean (fun _ => 1) p.val i ∧ mean (fun _ => 1) p.val i ≤ 1 := by
  let F := (LinearMap.proj {i}).comp (contain (X := X) (fun _ => 1))
  change 0 ≤ F p.val ∧ F p.val ≤ 1
  rw [← sum_basis _ F]
  simp only [F,LinearMap.comp_apply,LinearMap.proj_apply,contain_atom]
  refine ⟨sum_nonneg fun y _ => mul_nonneg (p.property.1 y) (by split <;> simp),?_⟩
  exact (sum_le_sum fun y _ => mul_le_of_le_one_right (p.property.1 y) (by split <;> simp)).trans_eq p.property.2

theorem penalty (z : X) (hj : 1 ≤ j) (hn : j ≤ Fintype.card X)
    (h : ∀ l, 1 ≤ l → l ≤ Fintype.card X → |d j - d l| ≤ ε)
    (p : Law (Finset X)) (a : Order X) :
    ∃ b : Fixed z j, raw X d a p.val - raw X d b.val p.val ≤ ε := by
  obtain ⟨i,hi,he⟩ := put z hj hn a
  refine ⟨⟨_,he⟩,?_⟩
  have hu := h _ (limits a z).1 (limits a z).2
  simp only [raw,gap]
  rw [← neg_sub,swap,hi]
  apply (neg_le_abs _).trans
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr (by
    obtain ⟨hz,hz'⟩ := margin p z
    obtain ⟨hv,hv'⟩ := margin p i
    constructor <;> linarith))).trans hu

def sensor (i : X) : Vector (Finset X) →ₗ[ℝ] ℝ := (LinearMap.proj {i}).comp (contain (fun _ => 1))

theorem sum_rest (z : X) (f : X → ℝ) :
    ∑ i, f i = f z + ∑ i : Tilt.Rest z, f i := by
  rw [← (Equiv.optionSubtypeNe z).sum_comp f,Fintype.sum_option]
  rfl

def partialScore (d : ℕ → ℝ) {z : X} (v : Vector (Tilt.Rest z)) (a : Fixed z j) :=
  ∑ i : Tilt.Rest z, d (seat a.val i) * v i

theorem rest_score (z : X) (w : Tilt.Rest z) (p : Vector (Finset X)) (a : Fixed z j) :
    partialScore d (fun i => sensor i.val p - sensor w.val p) a =
      score d (mean (fun _ => 1) p) a.val - d j * sensor z p -
      ((∑ r : Fin (Fintype.card X), d (r.val+1)) - d j) * sensor w.val p := by
  have he := total d a.val
  rw [sum_rest z,a.property] at he
  simp only [partialScore,mul_sub,sum_sub_distrib,← sum_mul,score]
  rw [sum_rest z,a.property,← he]
  change _ = d j * sensor z p + (∑ i : Tilt.Rest z, d (seat a.val i) * sensor i.val p) - _ - _
  ring

theorem smaller (z : X) (hn : 2 ≤ Fintype.card X) (hj : 1 ≤ j) (hj' : j ≤ Fintype.card X)
    (hε : 0 ≤ ε) (h : ∀ l, 1 ≤ l → l ≤ Fintype.card X → |d j - d l| ≤ ε) :
    dim (raw X d) hε ≤ Fintype.card X - 2 := by
  let _ : Nonempty (Tilt.Rest z) := Fintype.card_pos_iff.mp (by rw [Tilt.size]; omega)
  obtain ⟨i,_,he⟩ := put z hj hj' (ref X)
  let _ : Nonempty (Fixed z j) := ⟨_,he⟩
  let w := Classical.arbitrary (Tilt.Rest z)
  let K := {i : Tilt.Rest z // i ≠ w}
  let f (i : K) := sensor i.val.val - sensor w.val
  let read (u : Vector K) (i : Tilt.Rest z) := if hi : i ≠ w then u ⟨i,hi⟩ else 0
  let B (u : Vector K) (a : Fixed z j) := partialScore d (read u) a
  have hc (a : Fixed z j) : Continuous (fun u => B u a) := by
    refine continuous_finsetSum _ fun i _ => continuous_const.mul ?_
    by_cases hi : i ≠ w
    · simp only [read,dif_pos hi]; exact continuous_apply _
    simp only [read,dif_neg hi]; exact continuous_const
  have ok (p : Law (Finset X)) : winners (B (fun i => f i p.val)) ⊆
      {a | a.val ∈ near (raw X d) ε p.val} := by
    intro a ha b
    obtain ⟨c,hc'⟩ := penalty z hj hj' h p b
    have hh := ha c
    have hr : read (fun i => f i p.val) = fun i => sensor i.val p.val - sensor w.val p.val := by
      ext i; by_cases hi : i = w
      · simp [hi,read]
      simp [read,hi,f]
    simp only [B,hr,rest_score] at hh
    simp only [raw,gap] at hc' ⊢
    exact (sub_le_sub_left (by linarith [hh] : score d (mean (fun _ => 1) p.val) c.val ≤
      score d (mean (fun _ => 1) p.val) a.val) _).trans hc'
  obtain ⟨L,ψ,hL,hb,hc'⟩ := reward_upper one_pos (fun p : Law (Finset X) => p.property.2) f B hc ok
  have hf : finrank ℝ (Vector K) = Fintype.card X - 2 := by
    rw [finrank_pi,show Fintype.card K = Fintype.card (Tilt.Rest z)-1 from Tilt.size w,Tilt.size]; omega
  exact minimal hε (can_of_both ⟨L,fun u => (ψ u).val,hL,hb,hc'⟩ hf)

end ConvexReports.Approx.Position
