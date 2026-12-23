import CircuitAudit.Geometry

/-! Adaptive inspection. The complete transcript fiber at `w` is exactly
 `w + free w`. No regularity, precision or computability restriction is
 placed on the choice of the next query from earlier answers. -/
namespace CircuitAudit
open Finset Module
noncomputable section
variable {C : CircuitClass} {p q : ℕ}
namespace Plan

def seen {p q : ℕ} (V : Plan C p q) (w : C.W) : Finset C.X :=
  match V with
  | .stop _ => ∅
  | .read f k => (k (f w)).seen w
  | .inspect x k => insert x ((k (C.trace w x)).seen w)

def free {p q : ℕ} (V : Plan C p q) (w : C.W) : Submodule ℝ C.W :=
  match V with
  | .stop _ => ⊤
  | .read f k => (k (f w)).free w ⊓ f.ker
  | .inspect x k => ((k (C.trace w x)).free w ⊓ (C.a x).ker) ⊓ (C.b x).ker

def Same {p q : ℕ} (V : Plan C p q) (w u : C.W) : Prop :=
  match V with
  | .stop _ => True
  | .read f k => f u = f w ∧ (k (f w)).Same w u
  | .inspect x k => C.trace u x = C.trace w x ∧ (k (C.trace w x)).Same w u

theorem same_iff (V : Plan C p q) (w v : C.W) : V.Same w (w+v) ↔ v ∈ V.free w := by
  induction V with
  | stop => simp [Same, free]
  | read f k ih =>
    rw [Same, free, ih]
    simp [LinearMap.mem_ker, and_comm]
  | inspect x k ih =>
    rw [Same, free, ih]
    simp only [CircuitClass.trace, Prod.mk.injEq, map_add, add_eq_left,
      Submodule.mem_inf, LinearMap.mem_ker]
    tauto

theorem same_run {V : Plan C p q} {w u : C.W} (h : V.Same w u) : V.run u ↔ V.run w := by
  induction V with
  | stop => simp [run]
  | read f k ih => rw [Same] at h; rw [run, run, h.1]; exact ih _ h.2
  | inspect x k ih => rw [Same] at h; rw [run, run, h.1]; exact ih _ h.2

theorem same_seen {V : Plan C p q} {w u : C.W} (h : V.Same w u) : V.seen u = V.seen w := by
  induction V with
  | stop => simp [seen]
  | read f k ih => rw [Same] at h; rw [seen, seen, h.1]; exact ih _ h.2
  | inspect x k ih => rw [Same] at h; rw [seen, seen, h.1, ih _ h.2]

theorem budget (V : Plan C p q) (w : C.W) :
    (V.seen w).card ≤ p ∧ V.free w ≤ C.hidden (V.seen w) ∧
      loss (C.hidden (V.seen w)) (V.free w) ≤ q := by
  induction V with
  | stop => simp [seen, free, loss]
  | read f k ih =>
    obtain ⟨hc, hl, hb⟩ := ih (f w)
    rw [seen, free]
    refine ⟨hc, inf_le_left.trans hl, ?_⟩
    rw [loss_chain]
    exact Nat.add_le_add hb (row_cost _ _)
  | inspect x k ih =>
    obtain ⟨hc, hl, hb⟩ := ih (C.trace w x)
    rw [seen, free, C.hidden_insert]
    refine ⟨(card_insert_le _ _).trans (Nat.add_le_add_right hc 1),
      inf_le_inf (inf_le_inf hl le_rfl) le_rfl, ?_⟩
    let D := (C.a x).ker ⊓ (C.b x).ker
    let F := (k (C.trace w x)).free w
    let H := C.hidden ((k (C.trace w x)).seen w)
    rw [inf_assoc, inf_assoc]
    change loss (H ⊓ D) (F ⊓ D) ≤ _
    have he : (H ⊓ D) ⊓ (F ⊓ D) = (H ⊓ D) ⊓ F := by
      apply le_antisymm (inf_le_inf_left _ inf_le_left)
      exact le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right))
    have eq : loss (H ⊓ D) (F ⊓ D) = loss (H ⊓ D) F := by unfold loss; rw [he]
    rw [eq]
    exact (loss_mono inf_le_left F).trans hb

/-- Quantitative converse at *every* file, including every accepted file. -/
theorem lower (V : Plan C p q) (B : DefectFamily C) (w : C.W) :
    B.residual p - q ≤ B.risk (V.free w) := by
  obtain ⟨hc, hl, hb⟩ := V.budget w
  have h : B.residual p ≤ B.risk (C.hidden (V.seen w)) :=
    B.residual_le.mpr ((B.cut_iff _ _).mpr ⟨_, hc, le_rfl⟩)
  have hh := loss_chain (C.hidden (V.seen w)) (V.free w) B.K
  rw [inf_eq_right.mpr hl] at hh
  have a := loss_anti (C.hidden (V.seen w)) (show V.free w ⊓ B.K ≤ B.K from inf_le_right)
  unfold DefectFamily.risk at *
  omega

end Plan
end
end CircuitAudit
