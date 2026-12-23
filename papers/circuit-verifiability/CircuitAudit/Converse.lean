import CircuitAudit.Prefix

/-! A mixed gate/weight row can either constrain the still-free vertical
 direction or disclose the gate. The proof also covers an auditor that never
 reads the gate: at its last scalar the dormant plane forces consistency for
 all possible replies, not just the zero reply. -/
namespace CircuitAudit.Gated
open Finset
noncomputable section
variable {C : CircuitClass} {p q : ℕ} {B : DefectFamily C} {P : Submodule ℝ C.W} {v : C.W}

private theorem terminal (h : ∀ s, P ≤ (B.branch s).K) (live : 0 < p+q ∨ P = ⊤) :
    Condition B p (q + loss ⊤ P) := by
  have low (s : Bool) : (B.branch s).risk ⊤ ≤ loss ⊤ P := loss_anti _ (h s)
  rcases live with live | rfl
  · by_cases hq : 0 < q
    · refine Or.inr (Or.inl ⟨by omega, fun s => ((B.branch s).cuts_iff _ _ _).mpr
        ⟨∅, by simp, ?_⟩⟩)
      rw [empty_union, C.hidden_empty]
      have := low s
      omega
    · by_cases hx : Nonempty C.X
      · obtain ⟨x⟩ := hx
        refine Or.inr (Or.inr ⟨by omega, x, fun s => ((B.branch s).cuts_iff _ _ _).mpr
          ⟨∅, by simp, ?_⟩⟩)
        exact (loss_mono le_top _).trans ((low s).trans (by omega))
      · exact Or.inl fun s => loss_zero.mpr (fun _ _ => (B.branch s).mem_K.mpr
          fun x => (hx ⟨x⟩).elim)
  · exact Or.inl fun s => loss_zero.mpr (h s)

private theorem stop_kernel {a : Prop} (h : Coherent B P v (.stop (p := p) (q := q) a)) :
    ∀ s, P ≤ (B.branch s).K := by
  intro s y hy
  obtain ⟨r, hr, clean, _⟩ := B.small s v
  exact B.safe_line hr (r • v) y fun t => plateau h clean _ (P.smul_mem t hy) (by rw [Plan.Same]; trivial)

private theorem final_scalar {f : Row (File C)} {k : ℝ → Plan C 0 0}
    (h : Coherent B P v (.read f k)) (indep : ¬ P ≤ (bank f).ker) :
    ∀ s, P ≤ (B.branch s).K := by
  obtain ⟨v', hv, hz⟩ := tilt f indep v
  intro s y hy
  obtain ⟨r, hr, _⟩ := B.small s v'
  apply B.safe_line hr (r • v') y
  intro t
  -- At r=0, *every* value of t is safe. Keep its last answer and move
  -- to the live side with the same slope correction for every t.
  have clean := B.off ((0 : ℝ) • v + t • y)
  have step := h 0 r _ (P.smul_mem t hy) _ (P.add_mem (P.smul_mem r hv) (P.smul_mem t hy))
  rw [smul_sub, ← add_assoc, add_sub_cancel] at step
  apply step _ clean
  rw [Plan.Same]
  have e := hz r 0 (Submodule.zero_mem _)
  rw [add_zero] at e
  constructor
  · rw [zero_smul, zero_add, shift_read, e, zero_add]
    rfl
  · cases k (f (0,(0 : ℝ) • v + t • y)) with
    | stop => trivial

private theorem independent_cost (f : Row (File C)) (h : ¬ P ≤ (bank f).ker) :
    loss ⊤ (P ⊓ (bank f).ker) = loss ⊤ P + 1 := by
  have hn : loss P (bank f).ker ≠ 0 := fun he => h (loss_zero.mp he)
  have := row_cost P (bank f)
  rw [loss_chain, top_inf_eq]
  omega

/-- On the first trace, the same input must pay for both polarities. -/
private theorem anchor {x : C.X} {k : ℝ × ℝ × ℝ → Plan C p q}
    (h : Coherent B P v (.inspect x k)) (s : Bool) :
    (B.branch s).Cuts {x} p (q + loss ⊤ P) := by
  obtain ⟨r, hr, clean, _⟩ := B.small s v
  apply after_disclosure B P {x} (k (trace (r,r • v) x)) s r (r • v) hr
  intro u hu hs
  apply plateau h clean u hu.1
  obtain ⟨ha,hb⟩ := C.mem_hidden.mp hu.2 x (mem_singleton_self _)
  rw [Plan.Same]
  exact ⟨by simp [trace, CircuitClass.trace, ha, hb], hs⟩

private theorem gate_price {f : Row (File C)} {k : ℝ → Plan C p q}
    (h : Coherent B P v (.read f k)) (dep : P ≤ (bank f).ker) (s : Bool) :
    (B.branch s).Cuts ∅ p (q + loss ⊤ P) := by
  obtain ⟨r, hr, clean, _⟩ := B.small s v
  apply after_disclosure B P ∅ (k (f (r,r • v))) s r (r • v) hr
  intro u hu hs
  apply plateau h clean u hu.1
  rw [Plan.Same]
  exact ⟨by rw [shift_read, LinearMap.mem_ker.mp (dep hu.1), add_zero], hs⟩

theorem first_disclosure (V : Plan C p q) (h : Coherent B P v V) (live : 0 < p+q ∨ P = ⊤) :
    Condition B p (q + loss ⊤ P) := by
  induction V generalizing P v with
  | stop => exact terminal (stop_kernel h) live
  | @inspect p q x k ih => exact Or.inr (Or.inr ⟨Nat.succ_pos _, x, anchor h⟩)
  | @read p q f k ih =>
    by_cases dep : P ≤ (bank f).ker
    · refine Or.inr (Or.inl ⟨by omega, ?_⟩)
      rw [show q+1+loss ⊤ P-1 = q+loss ⊤ P by omega]
      exact gate_price h dep
    by_cases next : 0 < p+q
    · obtain ⟨v', hv, hz⟩ := tilt f dep v
      have hh := ih 0 (continue_zero h hv hz) (Or.inl next)
      rw [independent_cost f dep, show q + (loss ⊤ P + 1) = q+1 + loss ⊤ P by omega] at hh
      exact hh
    · obtain rfl : p = 0 := by omega
      obtain rfl : q = 0 := by omega
      exact terminal (final_scalar h dep) live

/-- A lower bound on *distinguishing*, even without a prescribed verdict.
 The two files agree at every queried scalar and on the complete trace at
 every inspected input; the offending input is outside both inspected sets. -/
theorem indistinguishable (B : DefectFamily C) (bad : ¬ Condition B p q) (V : Plan C p q) :
    ∃ z z' x, B.Safe z ∧ V.Same z z' ∧ x ∉ V.seen z ∧ x ∉ V.seen z' ∧ 0 < B.score z' x := by
  have hn : ¬ Coherent B ⊤ 0 V := by
    intro h
    have hc := first_disclosure V h (Or.inr rfl)
    rw [show loss (⊤ : Submodule ℝ C.W) ⊤ = 0 from loss_zero.mpr le_rfl, add_zero] at hc
    exact bad hc
  unfold Coherent DefectFamily.Safe at hn
  push Not at hn
  obtain ⟨r, r', w, _, w', _, hs, clean, x, defect⟩ := hn
  simp only [smul_zero, zero_add] at hs clean defect
  have hx : x ∉ V.seen (r,w) := fun h => defect ((trace_score B (Plan.same_trace hs h)).trans (clean x))
  have nn : 0 ≤ B.score (r',w') x := add_nonneg
    (le_min (le_max_right _ _) (le_max_right _ _)) (le_min (le_max_right _ _) (le_max_right _ _))
  exact ⟨(r,w), (r',w'), x, clean, hs, hx, by rw [Plan.same_seen hs]; exact hx, lt_of_le_of_ne nn (Ne.symm defect)⟩

/-- The nonlinear circuit dichotomy. The structural side quantifies over
 two bank geometries and their common first disclosure, never over plans,
 transcripts, unknown weights, or classifiers. -/
theorem whiteBox_dichotomy (C : CircuitClass) (B : DefectFamily C) :
    (∃ V : BoundedWhiteBoxAuditor C, CertifiesZeroDefect C B V) ↔
      StructuralAuditabilityCond C B := by
  constructor
  · rintro ⟨V, hv⟩
    by_contra bad
    obtain ⟨z,z',x,hz,hs,_,_,hx⟩ := indistinguishable B bad V
    exact hx.ne' (((hv z').mp ((Plan.same_run hs).mpr ((hv z).mpr hz))) x)
  · exact fun h => ⟨auditor B h, auditor_correct B h⟩

end
end CircuitAudit.Gated
