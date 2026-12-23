import CircuitAudit.Construct

/-! Price an arbitrary prefix of mixed weight readings. Until a scalar
 reveals the router, the all-zero replies are consistent with an entire
 tilted cylinder `(r,r • v + P)` through the inactive plane. -/
namespace CircuitAudit.Gated
open Finset
noncomputable section
variable {C : CircuitClass} {p q : ℕ}

def bank (f : Row (File C)) : Row C.W := f.comp (LinearMap.inr ..)

theorem split_read (f : Row (File C)) (r : ℝ) (w : C.W) :
    f (r,w) = f (r,0) + bank f w := by
  change f (r,w) = f (r,0) + f (0,w)
  rw [← map_add]; simp

theorem shift_read (f : Row (File C)) (r : ℝ) (w v : C.W) :
    f (r,w+v) = f (r,w) + bank f v := by
  change f (r,w+v) = f (r,w) + f (0,v)
  rw [← map_add]; simp

namespace Plan

/-- Freeze the router while retaining all adaptivity in the bank readings. -/
def slice {p q : ℕ} (V : Plan C p q) (r : ℝ) : CircuitAudit.Plan C p q :=
  match V with
  | .stop h => .stop h
  | .read f k => .read (bank f) fun y => (k (f (r,0) + y)).slice r
  | .inspect x k => .inspect x fun y => (k (r,y)).slice r

theorem same_slice (V : Plan C p q) (r : ℝ) (w u : C.W) :
    V.Same (r,w) (r,u) ↔ (V.slice r).Same w u := by
  induction V with
  | stop => rfl
  | read f k ih =>
    rw [Same, slice, CircuitAudit.Plan.Same, split_read f r u, split_read f r w,
      add_right_inj, ih]
  | inspect x k ih =>
    rw [Same, slice, CircuitAudit.Plan.Same, ih]
    simp only [trace, Prod.mk.injEq, true_and]

theorem seen_slice {D : CircuitClass} {p q : ℕ} (V : Plan D p q) (r : ℝ) (w : D.W) :
    (V.slice r).seen w = V.seen (r,w) := by
  induction V with
  | stop => rfl
  | read f k ih => rw [Plan.slice,CircuitAudit.Plan.seen,Plan.seen,Gated.split_read f r w,ih]
  | inspect x k ih => rw [Plan.slice,CircuitAudit.Plan.seen,Plan.seen,ih]; rfl

end Plan

variable (B : DefectFamily C)

/-- The sole assumption here is that files reached on the same path after
 this disclosure have the same safety status. `H` denotes the trace already
 received, possibly empty if the router was learned by a mixed scalar. -/
theorem after_disclosure (P : Submodule ℝ C.W) (H : Finset C.X)
    (V : Plan C p q) (s : Bool) (r : ℝ) (w : C.W) (hr : 0 < signed s r)
    (hs : ∀ u ∈ P ⊓ C.hidden H, V.Same (r,w) (r,w+u) → B.Safe (r,w+u)) :
    (B.branch s).Cuts H p (q + loss ⊤ P) := by
  let T := (V.slice r).seen w
  let F := (V.slice r).free w
  obtain ⟨hc, _, hb⟩ := (V.slice r).budget w
  refine ((B.branch s).cuts_iff _ _ _).mpr ⟨T, hc, ?_⟩
  let D := C.hidden (H ∪ T)
  have hd : D ≤ C.hidden T := C.hidden_anti subset_union_right
  have hk : D ⊓ (F ⊓ P) ≤ (B.branch s).K := by
    intro v hv
    apply B.safe_line hr w v
    intro a
    apply hs _ ⟨P.smul_mem a hv.2.2, (C.hidden H).smul_mem a (C.hidden_anti subset_union_left hv.1)⟩
    exact (V.same_slice _ _ _).mpr (((V.slice r).same_iff w _).mpr (F.smul_mem a hv.2.1))
  have le := loss_anti D hk
  have collapse : loss D (D ⊓ (F ⊓ P)) = loss D (F ⊓ P) := by
    unfold loss
    rw [← inf_assoc D D, inf_idem]
  rw [collapse, loss_chain] at le
  exact le.trans (Nat.add_le_add ((loss_mono hd F).trans hb) (loss_mono le_top P))

/-- All-zero prefix, parametrized by a slope and a vertical subspace. -/
def Coherent (P : Submodule ℝ C.W) (v : C.W) (V : Plan C p q) :=
  ∀ r r' : ℝ, ∀ u ∈ P, ∀ u' ∈ P,
    V.Same (r,r • v + u) (r',r' • v + u') → B.Safe (r,r • v + u) → B.Safe (r',r' • v + u')

variable {B} {P : Submodule ℝ C.W} {v : C.W}

theorem plateau {V : Plan C p q} (h : Coherent B P v V)
    {r : ℝ} (clean : B.Safe (r,r • v)) (u : C.W) (hu : u ∈ P)
    (same : V.Same (r,r • v) (r,r • v + u)) : B.Safe (r,r • v + u) := by
  exact h r r 0 P.zero_mem u hu (by simpa using same) (by simpa using clean)

/-- Solving an independent scalar equation tilts the cylinder but leaves
 both polarities available. -/
theorem tilt (f : Row (File C)) (h : ¬ P ≤ (bank f).ker) (v : C.W) :
    ∃ v', v' - v ∈ P ∧ ∀ r : ℝ, ∀ u ∈ P ⊓ (bank f).ker, f (r,r • v' + u) = 0 := by
  have hit : ∃ u ∈ P, bank f u ≠ 0 := by
    by_contra! bad
    exact h (fun u hu => LinearMap.mem_ker.mpr (bad u hu))
  obtain ⟨y, hy, hn⟩ := hit
  let t := -f (1,v) / bank f y
  let v' := v + t • y
  have hz : f (1,v') = 0 := by
    rw [show v' = v + t • y from rfl, shift_read, map_smul, smul_eq_mul]
    unfold t
    rw [div_mul_cancel₀ _ hn, add_neg_cancel]
  refine ⟨v', by simp [v', P.smul_mem t hy], ?_⟩
  intro r u hu
  rw [shift_read, LinearMap.mem_ker.mp hu.2, add_zero,
    show (r,r • v') = r • ((1 : ℝ),v') by simp, map_smul, hz, smul_zero]

theorem continue_zero {f : Row (File C)} {k : ℝ → Plan C p q}
    (h : Coherent B P v (.read f k)) {v' : C.W} (hv : v' - v ∈ P)
    (hz : ∀ r : ℝ, ∀ u ∈ P ⊓ (bank f).ker, f (r,r • v' + u) = 0) :
    Coherent B (P ⊓ (bank f).ker) v' (k 0) := by
  intro r r' u hu u' hu' hs clean
  have id (a : ℝ) (b : C.W) : a • v + (a • (v'-v) + b) = a • v' + b := by
    rw [smul_sub, ← add_assoc, add_sub_cancel]
  have hc := h r r' _ (P.add_mem (P.smul_mem r hv) hu.1) _ (P.add_mem (P.smul_mem r' hv) hu'.1)
  rw [id, id, Plan.Same, hz r u hu, hz r' u' hu'] at hc
  exact hc ⟨rfl, hs⟩ clean

end
end CircuitAudit.Gated
