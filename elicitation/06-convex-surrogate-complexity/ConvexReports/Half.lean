import ConvexReports.Gap
import ConvexReports.Rewards

/-!
# The two-coordinate obstruction for half-cost rejection

On a three-label face move a quarter of a unit in both directions from the
uniform law in the sup norm. At least one endpoint has a strict majority
which the other endpoint excludes. There is no need to remove boundary ties
or require a particular decoder for them.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Probe

variable {Y : Type*} [Fintype Y]

theorem opposite {p q : Law Y} {i : Y} (hp : 1/2 < p.p i) (hq : q.p i < 1/2) :
    Disjoint (correct p) (correct q) := by
  apply Set.disjoint_left.mpr
  intro a ha hb
  have h := ha (some i)
  cases a with
  | none => simp only [target] at h; linarith
  | some j =>
    rcases eq_or_ne j i with rfl|hne
    · have h' := hb none
      simp only [target] at h'; linarith
    simp only [target] at h
    linarith [pair p hne]

namespace Triangle
abbrev Point := {q : Vector (Fin 3) // (∀ i, 0 < q i) ∧ ∑ i, q i = 1}
variable (e : Fin 3 ↪ Y)

def push (q : Point) : Law Y where
  p y := ∑ i, q.val i * (if y = e i then 1 else 0)
  pos y := sum_nonneg fun i _ => mul_nonneg (q.property.1 i).le (by split <;> norm_num)
  total := by rw [sum_comm]; simpa [← mul_sum] using q.property.2

theorem at_label (q : Point) (i : Fin 3) : (push e q).p (e i) = q.val i := by
  simp [push,e.injective.eq_iff]

theorem obstacle : Radial (fun q : Point => q.val) (fun q => correct (push e q))
    (fun _ => 1/3) (Bands.total (Fin 3)).ker.subtype := by
  refine ⟨fun _ => by norm_num,fun q => q.property.1,fun x hx => ?_⟩
  have hz : ∑ j, x.val j = 0 := (Bands.total_apply x.val).symm.trans x.property
  obtain ⟨i,_,him⟩ := univ.exists_max_image (fun j => |x.val j|) univ_nonempty
  have hm : 0 < |x.val i| := by
    by_contra! h
    apply hx; apply Subtype.ext; funext j
    exact abs_nonpos_iff.mp ((him j (mem_univ _)).trans h)
  let t := (1/4) / |x.val i|
  have ht : 0 < t := div_pos (by norm_num) hm
  have hi : |t * x.val i| = 1/4 := by
    rw [abs_mul,abs_of_pos ht]; exact div_mul_cancel₀ _ hm.ne'
  have h (j) : -(1/4) ≤ t * x.val j ∧ t * x.val j ≤ 1/4 := by
    apply abs_le.mp
    rw [← hi,abs_mul,abs_mul]; exact mul_le_mul_of_nonneg_left (him j (mem_univ _)) (abs_nonneg _)
  let p : Point := ⟨fun j => 1/3 + t * x.val j,fun j => by linarith [(h j).1],by
    simp [sum_add_distrib,← mul_sum,hz]⟩
  let q : Point := ⟨fun j => 1/3 - t * x.val j,fun j => by linarith [(h j).2],by
    simp [sum_sub_distrib,← mul_sum,hz]⟩
  refine ⟨p,q,t,t,ht,ht,rfl,rfl,?_⟩
  rcases eq_or_eq_neg_of_abs_eq hi with h'|h'
  · apply opposite (i := e i) <;> rw [at_label] <;> simp only [p,q] <;> linarith
  · apply Disjoint.symm; apply opposite (i := e i) <;> rw [at_label] <;> simp only [p,q] <;> linarith
end Triangle

/-- Any convex report domain, either prediction criterion, arbitrary links. -/
theorem lower {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (hY : 3 ≤ Fintype.card Y) (h : Via (Law.p (Y := Y)) correct E) :
    2 ≤ finrank ℝ E := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card (Fin 3) ≤ _ by simpa)
  have hc := (h.restrict (Triangle.push e)).channel (Q := fun q : Triangle.Point => q.val)
    (fun i y => if y = e i then 1 else 0) (fun _ _ => by split <;> norm_num) (fun _ _ => rfl)
  simpa [Bands.dim] using (Triangle.obstacle e).rank hc

end ConvexReports.Probe
