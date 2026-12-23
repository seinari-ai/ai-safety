import CircuitAudit.Transcript

/-! A fixed, nonadaptive slate suffices. Its scalar queries are actual gap
 rows. Decode by successive elimination, maintaining the estimated weights
 `m` and the space `P` containing the estimation error. -/
namespace CircuitAudit
open Finset Classical
noncomputable section

/-- A slate fixes the full order of queries *before* seeing any answers. -/
inductive Slate (C : CircuitClass) : ℕ → ℕ → Type where
  | done {p q} : Slate C p q
  | scalar {p q} (x : C.X) (s : Slate C p q) : Slate C p (q+1)
  | pair {p q} (x : C.X) (s : Slate C p q) : Slate C (p+1) q

namespace Slate
variable {C : CircuitClass} {p q : ℕ} (B : DefectFamily C)

def space {p q : ℕ} (s : Slate C p q) : Submodule ℝ C.W :=
  match s with
  | .done => ⊤
  | .scalar x t => t.space ⊓ (B.gap x).ker
  | .pair x t => (t.space ⊓ (C.a x).ker) ⊓ (C.b x).ker

/-- A visible gap row uses exactly one residual degree of freedom. -/
theorem pivot {P : Submodule ℝ C.W} (h : 0 < B.risk P) :
    ∃ x, (∃ v ∈ P, B.gap x v ≠ 0) ∧ B.risk (P ⊓ (B.gap x).ker) + 1 = B.risk P := by
  have hit : ∃ v ∈ P, ∃ x, B.gap x v ≠ 0 := by
    by_contra! bad
    have h0 : P ≤ B.K := fun v hv => B.mem_K.mpr (bad v hv)
    exact h.ne' (loss_zero.mpr h0)
  obtain ⟨v, hv, x, hx⟩ := hit
  refine ⟨x, ⟨v, hv, hx⟩, ?_⟩
  have hk : B.K ≤ (B.gap x).ker := fun _ h => LinearMap.mem_ker.mpr (B.mem_K.mp h x)
  have e := loss_chain P (B.gap x).ker B.K
  rw [inf_eq_right.mpr hk, row_cost_eq hv hx] at e
  exact (Nat.add_comm _ _).trans e.symm

theorem finish (p q : ℕ) (P : Submodule ℝ C.W) :
    ∃ s : Slate C p q, B.risk (P ⊓ s.space B) = B.risk P - q := by
  induction q generalizing P with
  | zero => exact ⟨.done, by simp [space]⟩
  | succ q ih =>
    by_cases h : 0 < B.risk P
    · obtain ⟨x, _, hx⟩ := pivot B h
      obtain ⟨s, hs⟩ := ih (P ⊓ (B.gap x).ker)
      refine ⟨.scalar x s, ?_⟩
      rw [space, inf_comm (s.space B), ← inf_assoc, hs]
      omega
    · exact ⟨.done, by rw [space, inf_top_eq]; omega⟩

theorem sample (p q : ℕ) (P : Submodule ℝ C.W) (T : Finset C.X) (ht : T.card ≤ p) :
    ∃ s : Slate C p q, B.risk (P ⊓ s.space B) = B.risk (P ⊓ C.hidden T) - q := by
  induction T using Finset.induction_on generalizing P p with
  | empty => rw [C.hidden_empty, inf_top_eq]; exact finish B p q P
  | @insert x T hx ih =>
    rw [card_insert_of_notMem hx] at ht
    cases p with
    | zero => omega
    | succ p =>
      obtain ⟨s, hs⟩ := ih p ((P ⊓ (C.a x).ker) ⊓ (C.b x).ker) (by omega)
      refine ⟨.pair x s, ?_⟩
      rw [space, C.hidden_insert]
      have e : ∀ H : Submodule ℝ C.W, P ⊓ ((H ⊓ (C.a x).ker) ⊓ (C.b x).ker) =
          ((P ⊓ (C.a x).ker) ⊓ (C.b x).ker) ⊓ H := by intro H; ac_rfl
      rw [e, e]
      exact hs

/-- The best slate simultaneously attains the adaptive lower bound on
 every file. Its order and rows are determined by the public instance. -/
theorem optimal (p q : ℕ) : ∃ s : Slate C p q, B.risk (s.space B) = B.residual p - q := by
  obtain ⟨T, ht, hh⟩ := (B.cut_iff _ _).mp (B.residual_spec p)
  have he : B.residual p ≤ B.risk (C.hidden T) :=
    B.residual_le.mpr ((B.cut_iff _ _).mpr ⟨T, ht, le_rfl⟩)
  obtain ⟨s, hs⟩ := sample B p q ⊤ T ht
  rw [top_inf_eq, top_inf_eq, le_antisymm hh he] at hs
  exact ⟨s, hs⟩

/-- One elimination step. A pivot is fixed by the current public space,
 not by the answer. A redundant row leaves the estimate alone. -/
def update {W : Type} [AddCommGroup W] [Module ℝ W] (P : Submodule ℝ W)
    (m : W) (f : Row W) (answer : ℝ) : W :=
  if h : ∃ v ∈ P, f v ≠ 0 then m + ((answer - f m) / f h.choose) • h.choose else m

theorem update_spec {W : Type} [AddCommGroup W] [Module ℝ W] {P : Submodule ℝ W}
    {m w : W} (f : Row W) (h : w-m ∈ P) :
    w - update P m f (f w) ∈ P ⊓ f.ker := by
  unfold update
  split
  next hv =>
    rw [sub_add_eq_sub_sub]
    exact ⟨P.sub_mem h (P.smul_mem _ hv.choose_spec.1), LinearMap.mem_ker.mpr (by
      rw [map_sub, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv.choose_spec.2, sub_self])⟩
  next hv =>
    exact ⟨h, LinearMap.mem_ker.mpr (by_contra fun hn => hv ⟨_, h, hn⟩)⟩

/-- Explicit decoder: start at `P = ⊤`, `m = 0`; at a leaf, evaluate the
 finite safety test on the estimate. -/
def decode {p q : ℕ} (s : Slate C p q) (P : Submodule ℝ C.W) (m : C.W) : Plan C p q :=
  match s with
  | .done => .stop (B.Safe m)
  | .scalar x t => .read (B.gap x) fun y =>
      t.decode (P ⊓ (B.gap x).ker) (update P m (B.gap x) y)
  | .pair x t => .inspect x fun y =>
      let P' := P ⊓ (C.a x).ker
      let m' := update P m (C.a x) y.1
      t.decode (P' ⊓ (C.b x).ker) (update P' m' (C.b x) y.2)

theorem decode_free (s : Slate C p q) (P : Submodule ℝ C.W) (m w : C.W) :
    (s.decode B P m).free w = s.space B := by
  induction s generalizing P m with
  | done => rfl
  | scalar x t ih => rw [decode, Plan.free, ih, space]
  | pair x t ih => rw [decode, Plan.free, ih, space]

theorem decode_spec (s : Slate C p q) (P : Submodule ℝ C.W) (m w : C.W)
    (hm : w-m ∈ P) (hk : P ⊓ s.space B ≤ B.K) : (s.decode B P m).run w ↔ B.Safe w := by
  induction s generalizing P m with
  | done =>
    rw [space, inf_top_eq] at hk
    have h := B.mem_K.mp (hk hm)
    have e : ∀ x, B.gap x w = B.gap x m := fun x => sub_eq_zero.mp (by rw [← map_sub]; exact h x)
    change B.Safe m ↔ B.Safe w
    simp only [DefectFamily.Safe, DefectFamily.score, e]
  | scalar x t ih =>
    rw [decode, Plan.run]
    apply ih _ _ (update_spec (B.gap x) hm)
    rw [space, inf_comm (t.space B), ← inf_assoc] at hk
    exact hk
  | pair x t ih =>
    rw [decode, Plan.run]
    apply ih _ _ (update_spec (C.b x) (update_spec (C.a x) hm))
    rw [space] at hk
    convert hk using 1
    ac_rfl

end Slate
end
end CircuitAudit
