import CircuitAudit.Gate

/-! The constructive direction for the mutable router. The two branches
 can have unrelated optimal slates. Each is fixed before taking any data. -/
namespace CircuitAudit.Gated
open Finset Classical
noncomputable section
variable {C : CircuitClass} {p q : ℕ}

def lift {p q : ℕ} (V : CircuitAudit.Plan C p q) : Plan C p q :=
  match V with
  | .stop h => .stop h
  | .read f k => .read (f.comp (LinearMap.snd ..)) fun y => lift (k y)
  | .inspect x k => .inspect x fun y => lift (k y.2)

theorem lift_run (V : CircuitAudit.Plan C p q) (r : ℝ) (w : C.W) :
    (lift V).run (r,w) ↔ V.run w := by
  induction V with
  | stop => rfl
  | read f k ih => rw [lift, Plan.run, CircuitAudit.Plan.run]; exact ih _
  | inspect x k ih => rw [lift, Plan.run, CircuitAudit.Plan.run]; exact ih _

theorem prepared (A : CircuitAudit.DefectFamily C) (H : Finset C.X) (h : A.Cuts H p q) :
    ∃ s : Slate C p q, C.hidden H ⊓ s.space A ≤ A.K := by
  obtain ⟨T, ht, hr⟩ := (A.cuts_iff H p q).mp h
  obtain ⟨s, hs⟩ := Slate.sample A p q (C.hidden H) T ht
  have he : C.hidden H ⊓ C.hidden T = C.hidden (H ∪ T) := by
    unfold CircuitClass.hidden
    rw [blind_union, blind_union]
    ac_rfl
  rw [he, Nat.sub_eq_zero_of_le hr] at hs
  exact ⟨s, loss_zero.mp hs⟩

variable (B : DefectFamily C)

def dispatch (H : Finset C.X) (h : ∀ s, (B.branch s).Cuts H p q) (r : ℝ) (m : C.W) :
    Plan C p q :=
  if r = 0 then .stop True else
    let s := decide (0 < r)
    let A := B.branch s
    lift ((prepared A H (h s)).choose.decode A (C.hidden H) m)

theorem dispatch_spec (H : Finset C.X) (h : ∀ s, (B.branch s).Cuts H p q) (r : ℝ) (m w : C.W)
    (hm : w-m ∈ C.hidden H) : (dispatch B H h r m).run (r,w) ↔ B.Safe (r,w) := by
  unfold dispatch
  split
  next hr => subst r; exact iff_of_true trivial (B.off w)
  next hr =>
    have hg : 0 < signed (decide (0 < r)) r := by
      rcases lt_or_gt_of_ne hr with h' | h' <;> simp [signed, h', not_lt.mpr h'.le]
    rw [lift_run, B.safe_iff hg]
    exact Slate.decode_spec _ _ _ _ _ hm (prepared _ _ (h _)).choose_spec

def seed (x : C.X) (y : ℝ × ℝ) : C.W :=
  Slate.update (⊤ ⊓ (C.a x).ker) (Slate.update ⊤ 0 (C.a x) y.1) (C.b x) y.2

theorem seed_spec (x : C.X) (w : C.W) : w - seed x (C.trace w x) ∈ C.hidden {x} := by
  rw [show ({x} : Finset C.X) = insert x ∅ from rfl, C.hidden_insert, C.hidden_empty]
  exact Slate.update_spec (C.b x) (Slate.update_spec (C.a x) (show w - 0 ∈ (⊤ : Submodule ℝ C.W) by simp))

theorem trivial_safe (h : ∀ s, (B.branch s).risk ⊤ = 0) (z : File C) : B.Safe z := by
  have he (s : Bool) (x : C.X) : (B.branch s).score z.2 x = 0 := by
    have hk : ⊤ ≤ (B.branch s).K := loss_zero.mp (h s)
    have hz := (B.branch s).mem_K.mp (hk (show z.2 ∈ (⊤ : Submodule ℝ C.W) by simp)) x
    rw [CircuitAudit.DefectFamily.score, hz, max_eq_right (sub_nonpos.mpr ((B.branch s).nonneg x))]
  intro x
  simp only [DefectFamily.score, DefectFamily.arm, he, min_eq_right (le_max_right _ _), add_zero]

/-- The gate-first tree reads the bias. The trace-first tree first inspects
 the common anchor and reuses both signed answers in its linear decoder. -/
theorem construct (h : Condition B p q) : ∃ V : Plan C p q, ∀ z, V.run z ↔ B.Safe z := by
  rcases h with empty | ⟨hq, paid⟩ | ⟨hp, x, anchor⟩
  · exact ⟨.stop True, fun z => iff_of_true trivial (trivial_safe B empty z)⟩
  · cases q with
    | zero => omega
    | succ q =>
      refine ⟨.read (LinearMap.fst ..) (fun r => dispatch B ∅ paid r 0), ?_⟩
      rintro ⟨r,w⟩
      rw [Plan.run]
      exact dispatch_spec _ _ _ _ _ _ (by simp)
  · cases p with
    | zero => omega
    | succ p =>
      refine ⟨.inspect x (fun y => dispatch B {x} anchor y.1 (seed x y.2)), ?_⟩
      rintro ⟨r,w⟩
      rw [Plan.run]
      exact dispatch_spec _ _ _ _ _ _ (seed_spec x w)

def auditor (h : StructuralAuditabilityCond C B) : BoundedWhiteBoxAuditor C :=
  (construct B h).choose

theorem auditor_correct (h : StructuralAuditabilityCond C B) :
    CertifiesZeroDefect C B (auditor B h) := (construct B h).choose_spec

end
end CircuitAudit.Gated
