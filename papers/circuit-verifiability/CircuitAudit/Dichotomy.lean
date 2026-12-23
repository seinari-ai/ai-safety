import CircuitAudit.Decoder

/-! Exact minimax number of freely specifiable unseen gaps. A single
 instance-independent slate attains the bound at *every* weight file;
 the lower bound holds for every file of every adaptive auditor. -/
namespace CircuitAudit
open Finset Classical
noncomputable section
variable {C : CircuitClass} {p q : ℕ} (B : DefectFamily C)

namespace DefectFamily

def Spans (P : Submodule ℝ C.W) (S : Finset C.X) :=
  ∀ z : C.X → ℝ, ∃ v ∈ P, ∀ x ∈ S, B.gap x v = z x

theorem spans_size (P : Submodule ℝ C.W) (S : Finset C.X) (h : B.Spans P S) :
    S.card ≤ B.risk P := by
  induction S using Finset.induction_on generalizing P with
  | empty => simp
  | @insert x S hx ih =>
    obtain ⟨v, hv, hit⟩ := h (fun _ => 1)
    have nz : B.gap x v ≠ 0 := by rw [hit x (mem_insert_self _ _)]; exact one_ne_zero
    have next : B.Spans (P ⊓ (B.gap x).ker) S := by
      intro z
      obtain ⟨u, hu, hu'⟩ := h (fun y => if y = x then 0 else z y)
      refine ⟨u, ⟨hu, LinearMap.mem_ker.mpr (by rw [hu' x (mem_insert_self _ _)]; simp)⟩, ?_⟩
      intro y hy
      rw [hu' y (mem_insert_of_mem hy), if_neg (show y ≠ x from fun e => hx (e ▸ hy))]
    have hh := ih _ next
    have hk : B.K ≤ (B.gap x).ker := fun _ hh => LinearMap.mem_ker.mpr (B.mem_K.mp hh x)
    have e := loss_chain P (B.gap x).ker B.K
    rw [inf_eq_right.mpr hk, row_cost_eq hv nz] at e
    rw [card_insert_of_notMem hx]
    unfold risk at *
    omega

theorem coordinates (P : Submodule ℝ C.W) (d : ℕ) (hd : d ≤ B.risk P) :
    ∃ S : Finset C.X, S.card = d ∧ B.Spans P S := by
  induction d generalizing P with
  | zero => exact ⟨∅, rfl, fun _ => ⟨0, P.zero_mem, by simp⟩⟩
  | succ d ih =>
    obtain ⟨x, ⟨v, hv, nv⟩, hh⟩ := Slate.pivot B (show 0 < B.risk P by omega)
    obtain ⟨S, hs, span⟩ := ih (P ⊓ (B.gap x).ker) (by omega)
    have hx : x ∉ S := by
      intro hx
      obtain ⟨u, hu, eq⟩ := span (fun _ => 1)
      exact zero_ne_one ((LinearMap.mem_ker.mp hu.2).symm.trans (eq x hx))
    refine ⟨insert x S, by rw [card_insert_of_notMem hx, hs], ?_⟩
    intro z
    let base := (z x / B.gap x v) • v
    obtain ⟨u, hu, eq⟩ := span (fun y => z y - B.gap y base)
    refine ⟨u+base, P.add_mem hu.1 (P.smul_mem _ hv), ?_⟩
    intro y hy
    rw [map_add]
    rcases mem_insert.mp hy with rfl | h
    · rw [LinearMap.mem_ker.mp hu.2, zero_add]
      unfold base
      rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ nv]
    · rw [eq y h, sub_add_cancel]

end DefectFamily

/-- Every assignment to these coordinates, independently and simultaneously,
 is realized by a single model with exactly the same adaptive transcript. -/
def JointFreedom (V : Plan C p q) (w : C.W) (S : Finset C.X) :=
  ∀ z : C.X → ℝ, ∃ u, V.Same w u ∧ ∀ x ∈ S, B.gap x u = z x

theorem freedom_iff (V : Plan C p q) (w : C.W) (S : Finset C.X) :
    JointFreedom B V w S ↔ B.Spans (V.free w) S := by
  constructor
  · intro h z
    obtain ⟨u, hu, eq⟩ := h (fun x => z x + B.gap x w)
    refine ⟨u-w, (V.same_iff w _).mp (by rw [add_sub_cancel]; exact hu), ?_⟩
    intro x hx
    rw [map_sub, eq x hx, add_sub_cancel_right]
  · intro h z
    obtain ⟨v, hv, eq⟩ := h (fun x => z x - B.gap x w)
    refine ⟨w+v, (V.same_iff w _).mpr hv, ?_⟩
    intro x hx
    rw [map_add, eq x hx, add_sub_cancel]

theorem freedom_unseen (V : Plan C p q) (w : C.W) (S : Finset C.X)
    (h : JointFreedom B V w S) : Disjoint S (V.seen w) := by
  obtain ⟨v, hv, eq⟩ := (freedom_iff B V w S).mp h (fun _ => 1)
  apply Finset.disjoint_left.mpr
  intro x hx hs
  exact zero_ne_one ((B.gap_hidden ((V.budget w).2.1 hv) hs).symm.trans (eq x hx))

/-- The two quantified halves have identical thresholds. The upper witness
 is a fixed slate decoded by elimination, even on the noncertifiable side. -/
theorem minimax_unseen (p q : ℕ) :
    (∀ (V : Plan C p q) (w : C.W), ∃ S : Finset C.X,
      Disjoint S (V.seen w) ∧ S.card = B.residual p - q ∧ JointFreedom B V w S) ∧
    (∃ s : Slate C p q, ∀ w S, JointFreedom B (s.decode B ⊤ 0) w S →
      S.card ≤ B.residual p - q) := by
  constructor
  · intro V w
    obtain ⟨S, hs, hh⟩ := B.coordinates _ _ (V.lower B w)
    have h := (freedom_iff B V w S).mpr hh
    exact ⟨S, freedom_unseen B V w S h, hs, h⟩
  · obtain ⟨s, hs⟩ := Slate.optimal B p q
    refine ⟨s, ?_⟩
    intro w S hg
    have m := B.spans_size _ _ ((freedom_iff B _ _ _).mp hg)
    rw [Slate.decode_free, hs] at m
    exact m

/-- One fixed perturbation realizes all requested positive score levels on
 the hidden sites, preserving every queried activation and scalar answer. -/
theorem unseen_defects (V : Plan C p q) (w : C.W) :
    ∃ S : Finset C.X, Disjoint S (V.seen w) ∧ S.card = B.residual p - q ∧
      ∀ z : C.X → ℝ, ∃ u, V.Same w u ∧ ∀ x ∈ S, B.score u x = max (z x) 0 := by
  obtain ⟨S, dis, hs, h⟩ := (minimax_unseen B p q).1 V w
  refine ⟨S, dis, hs, ?_⟩
  intro z
  obtain ⟨u, hu, eq⟩ := h (fun x => z x + B.margin x)
  exact ⟨u, hu, fun x hx => by rw [DefectFamily.score, eq x hx, add_sub_cancel_right]⟩

/-- A single public choice of pivots yields the optimal slate. -/
def auditor (C : CircuitClass) (B : DefectFamily C) : BoundedWhiteBoxAuditor C :=
  (Slate.optimal B C.traces C.reads).choose.decode B ⊤ 0

theorem auditor_correct (h : StructuralAuditabilityCond C B) :
    CertifiesZeroDefect C B (auditor C B) := by
  have he := (Slate.optimal B C.traces C.reads).choose_spec
  have hr : B.residual C.traces ≤ C.reads := B.residual_le.mpr h
  have hz := he.trans (Nat.sub_eq_zero_of_le hr)
  intro w
  apply Slate.decode_spec _ _ _ _ _ (by simp)
  rw [top_inf_eq]
  exact loss_zero.mp hz

/-- If the rank test fails, any auditor accepting even the clean origin
 accepts a file with a positive defect on an uninspected input. -/
theorem evasion (h : ¬ StructuralAuditabilityCond C B)
    (V : BoundedWhiteBoxAuditor C) (accept : V.run 0) :
    ∃ u x, V.Same 0 u ∧ V.run u ∧ x ∉ V.seen u ∧ B.score u x = 1 := by
  obtain ⟨S, dis, hs, hit⟩ := unseen_defects B V 0
  have hn : ¬ B.residual C.traces ≤ C.reads := fun h' => h (B.residual_le.mp h')
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  obtain ⟨u, hu, eq⟩ := hit (fun _ => 1)
  exact ⟨u, x, hu, (Plan.same_run hu).mpr accept,
    by rw [Plan.same_seen hu]; exact Finset.disjoint_left.mp dis hx,
    (eq x hx).trans (max_eq_left zero_le_one)⟩

/-- White-box circuit verifiability dichotomy. -/
theorem whiteBox_dichotomy (C : CircuitClass) (B : DefectFamily C) :
    (∃ V : BoundedWhiteBoxAuditor C, CertifiesZeroDefect C B V) ↔
      StructuralAuditabilityCond C B := by
  constructor
  · rintro ⟨V, hv⟩
    by_contra bad
    obtain ⟨u, x, _, ha, _, h⟩ := evasion B bad V ((hv 0).mpr B.safe_zero)
    exact zero_ne_one ((((hv u).mp ha) x).symm.trans h)
  · exact fun h => ⟨auditor C B, auditor_correct B h⟩

end
end CircuitAudit
