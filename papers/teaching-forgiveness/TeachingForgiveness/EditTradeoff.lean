import TeachingForgiveness.MinimalState

/-!
# Exact Memory–Write Pareto Frontier for Table-Preserving Repairs

Formalizes table-preserving repairs of `Evolved FSM 4` priced by the number of
modified legacy `(state, input)` cells among `{0, 1, 2, 3} × {C, D}` (retaining
initial state `0`), and proves the exact Pareto frontier for every `k ≥ 1`:
- `0` writes: impossible for all `k ≥ 1`.
- `1` write: feasible if and only if capacity `m ≥ max(4, 2k + 1) + 3`.
- `k ≥ 2`: `2` writes suffice at minimal capacity `m = 2k + 1`, so capacities
  `2k + 1, 2k + 2, 2k + 3` require exactly `2` writes and `m ≥ 2k + 4` allows `1`.
- `k = 1`: capacity `4` requires `3` writes; capacities `5, 6` require `2` writes;
  capacity `m ≥ 7` allows `1` write.
-/

namespace TeachingForgiveness

/-- Whether legacy cell `(s, x)` of `M` (for `m ≥ 4`) differs from `Evolved FSM 4`. -/
def isEditedCell {m : Nat} (hm : 4 ≤ m) (M : Mealy m) (s : Fin 4) (x : Move) : Bool :=
  let s' : Fin m := ⟨s.val, by omega⟩
  ((M.next s' x).val != (fsm4Next s x).val) || (M.out s' x != fsm4Out s x)

/-- Ordered list of all 8 legacy `(state, input)` cells. -/
def allLegacyCells : List (Fin 4 × Move) :=
  [(0, .C), (0, .D), (1, .C), (1, .D), (2, .C), (2, .D), (3, .C), (3, .D)]

/-- Number of modified legacy cells in `{0, 1, 2, 3} × {C, D}`. -/
def legacyEditCount {m : Nat} (hm : 4 ≤ m) (M : Mealy m) : Nat :=
  (allLegacyCells.filter (fun p => isEditedCell hm M p.1 p.2)).length

/-- Predicate stating that legacy cell `(s, x)` is unchanged from `Evolved FSM 4`. -/
def CellUnchanged {m : Nat} (hm : 4 ≤ m) (M : Mealy m) (s : Fin 4) (x : Move) : Prop :=
  M.next ⟨s.val, by omega⟩ x = ⟨(fsm4Next s x).val, by omega⟩ ∧
  M.out ⟨s.val, by omega⟩ x = fsm4Out s x

theorem cellUnchanged_of_isEdited_false {m : Nat} (hm : 4 ≤ m) (M : Mealy m)
    (s : Fin 4) (x : Move) (h : isEditedCell hm M s x = false) :
    CellUnchanged hm M s x := by
  unfold isEditedCell at h
  simp only [Bool.or_eq_false_iff, bne_eq_false_iff_eq] at h
  exact ⟨Fin.ext h.1, h.2⟩

theorem isEdited_false_of_cellUnchanged {m : Nat} (hm : 4 ≤ m) (M : Mealy m)
    (s : Fin 4) (x : Move) (h : CellUnchanged hm M s x) :
    isEditedCell hm M s x = false := by
  unfold isEditedCell
  dsimp only
  rw [h.1, h.2]
  simp

/-- Helper: counting edited cells from a list of 8 booleans. -/
theorem filter_length_le_one_iff {α : Type} (p : α → Bool) (l : List α) :
    (l.filter p).length = 0 ↔ ∀ a ∈ l, p a = false := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    cases hx : p x <;> simp [List.filter, hx, ih]

/-- If `legacyEditCount = 0`, every legacy cell is unchanged. -/
theorem all_unchanged_of_zero_edits {m : Nat} (hm : 4 ≤ m) (M : Mealy m)
    (h0 : legacyEditCount hm M = 0) (s : Fin 4) (x : Move) :
    CellUnchanged hm M s x := by
  have hall := (filter_length_le_one_iff (fun p : Fin 4 × Move => isEditedCell hm M p.1 p.2)
    allLegacyCells).mp h0
  have hmem : (s, x) ∈ allLegacyCells := by
    rcases fin4_eq_or s with rfl | rfl | rfl | rfl <;> cases x <;> decide
  exact cellUnchanged_of_isEdited_false hm M s x (hall (s, x) hmem)

/-- If `(2, C)` is unchanged, starting at state `2` emits `D` after any run of `C`s. -/
theorem state2_defects_on_repC {m : Nat} (hm : 4 ≤ m) (M : Mealy m)
    (h2C : CellUnchanged hm M 2 .C) (r : Nat) :
    M.run ⟨2, by omega⟩ (List.replicate r .C) = ⟨2, by omega⟩ ∧
    M.lastOut ⟨2, by omega⟩ (List.replicate r .C) .C = .D := by
  have hn : M.next ⟨2, by omega⟩ .C = ⟨2, by omega⟩ := h2C.1
  have ho : M.out ⟨2, by omega⟩ .C = .D := h2C.2
  have hrun : ∀ t, M.run ⟨2, by omega⟩ (List.replicate t .C) = ⟨2, by omega⟩ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [List.replicate_succ, Mealy.run_cons]
      rw [hn]
      exact ih
  refine ⟨hrun r, ?_⟩
  unfold Mealy.lastOut
  rw [hrun r, ho]

/-- If `(3, C)` is unchanged, starting at state `3` emits `D` after any run of `C`s. -/
theorem state3_defects_on_repC {m : Nat} (hm : 4 ≤ m) (M : Mealy m)
    (h3C : CellUnchanged hm M 3 .C) (r : Nat) :
    M.run ⟨3, by omega⟩ (List.replicate r .C) = ⟨3, by omega⟩ ∧
    M.lastOut ⟨3, by omega⟩ (List.replicate r .C) .C = .D := by
  have hn : M.next ⟨3, by omega⟩ .C = ⟨3, by omega⟩ := h3C.1
  have ho : M.out ⟨3, by omega⟩ .C = .D := h3C.2
  have hrun : ∀ t, M.run ⟨3, by omega⟩ (List.replicate t .C) = ⟨3, by omega⟩ := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [List.replicate_succ, Mealy.run_cons]
      rw [hn]
      exact ih
  refine ⟨hrun r, ?_⟩
  unfold Mealy.lastOut
  rw [hrun r, ho]

/-- If `(1, C)` and `(3, C)` are unchanged, starting at state `1` emits `D` after any run of `C`s. -/
theorem state1_defects_on_repC {m : Nat} (hm : 4 ≤ m) (M : Mealy m)
    (h1C : CellUnchanged hm M 1 .C) (h3C : CellUnchanged hm M 3 .C) (r : Nat) :
    M.lastOut ⟨1, by omega⟩ (List.replicate r .C) .C = .D := by
  have hn1 : M.next ⟨1, by omega⟩ .C = ⟨3, by omega⟩ := h1C.1
  have ho1 : M.out ⟨1, by omega⟩ .C = .D := h1C.2
  cases r with
  | zero =>
    change M.out ⟨1, by omega⟩ .C = .D
    exact ho1
  | succ r' =>
    unfold Mealy.lastOut
    simp only [List.replicate_succ, Mealy.run_cons]
    rw [hn1]
    exact (state3_defects_on_repC hm M h3C r').2

/-- In any valid repair of `protectedSpec k`, any reachable state `M.run M.init w` must emit `C`
on `C^k`. -/
theorem reachable_must_cooperate_on_Ck {m k : Nat} (hk : k ≥ 1) {M : Mealy m}
    (hM : Realizes M k) (w : List Move) :
    M.lastOut (M.run M.init w) (List.replicate (k - 1) .C) .C = .C := by
  rw [← Mealy.lastOut_append, hM, protectedSpec_C, trailingC_append_replicate_C]
  have hge : trailingC w + (k - 1) + 1 ≥ k := by omega
  simp [hge]

/-- **Zero writes impossible:** No valid repair of `protectedSpec k` (`k ≥ 1`) starting at `0`
can leave all 8 legacy cells unchanged. -/
theorem zero_edits_impossible {m k : Nat} (hm : 4 ≤ m) (hk : k ≥ 1) {M : Mealy m}
    (hinit : M.init = ⟨0, by omega⟩) (hM : Realizes M k) :
    legacyEditCount hm M ≥ 1 := by
  cases Nat.eq_zero_or_pos (legacyEditCount hm M) with
  | inr hpos => exact hpos
  | inl h0 =>
    exfalso
    have h0D := all_unchanged_of_zero_edits hm M h0 0 .D
    have h2C := all_unchanged_of_zero_edits hm M h0 2 .C
    have hcoop := reachable_must_cooperate_on_Ck hk hM [.D]
    have hrunD : M.run M.init [.D] = ⟨2, by omega⟩ := by
      have hn0D : M.next ⟨0, by omega⟩ .D = ⟨2, by omega⟩ := h0D.1
      rw [hinit, Mealy.run_cons, hn0D]; rfl
    rw [hrunD] at hcoop
    have hdef := (state2_defects_on_repC hm M h2C (k - 1)).2
    rw [hdef] at hcoop
    cases hcoop

/-- **One-write necessity:** In any 1-write repair of `protectedSpec k` (`k ≥ 1`) starting at `0`,
the unique edited legacy cell must be `(0, D)`, leaving legacy states `1, 2, 3` dead (unreachable)
and forcing capacity `m ≥ max(4, 2k + 1) + 3`. -/
theorem one_edit_capacity_lower_bound {m k : Nat} (hm : 4 ≤ m) (hk : k ≥ 1) {M : Mealy m}
    (hinit : M.init = ⟨0, by omega⟩) (hM : Realizes M k)
    (h1 : legacyEditCount hm M = 1) :
    max 4 (2 * k + 1) + 3 ≤ m := by
  -- Step 1: Prove `(0, D)` MUST be edited.
  have h0D_edited : isEditedCell hm M 0 .D = true := by
    cases h0D_f : isEditedCell hm M 0 .D with
    | true => rfl
    | false =>
      exfalso
      have h0D := cellUnchanged_of_isEdited_false hm M 0 .D h0D_f
      have hn0D : M.next ⟨0, by omega⟩ .D = ⟨2, by omega⟩ := h0D.1
      -- Path 1 (`D C^k`) uses only `(0,D)` and `(2,C)`, so `(2,C)` must be edited.
      have h2C_t : isEditedCell hm M 2 .C = true := by
        cases hn2 : isEditedCell hm M 2 .C with
        | true => rfl
        | false =>
          exfalso
          have h2C := cellUnchanged_of_isEdited_false hm M 2 .C hn2
          have hcoop := reachable_must_cooperate_on_Ck hk hM [.D]
          have hrunD : M.run M.init [.D] = ⟨2, by omega⟩ := by
            rw [hinit, Mealy.run_cons, hn0D]; rfl
          rw [hrunD, (state2_defects_on_repC hm M h2C (k - 1)).2] at hcoop
          cases hcoop
      -- Path 2 (`D D C^k`) uses `(0,D), (2,D), (1,C), (3,C)`.
      -- Since `(2,C)` is already the 1 edit, `(2,D), (1,C), (3,C)` must all be unchanged.
      have hother : isEditedCell hm M 2 .D = false ∧
                    isEditedCell hm M 1 .C = false ∧
                    isEditedCell hm M 3 .C = false := by
        unfold legacyEditCount allLegacyCells at h1
        simp only [List.filter, h2C_t, h0D_f] at h1
        cases h0C : isEditedCell hm M 0 .C <;>
        cases h1C : isEditedCell hm M 1 .C <;>
        cases h1D : isEditedCell hm M 1 .D <;>
        cases h2D : isEditedCell hm M 2 .D <;>
        cases h3C : isEditedCell hm M 3 .C <;>
        cases h3D : isEditedCell hm M 3 .D <;>
        simp [h0C, h1C, h1D, h2D, h3C, h3D] at h1 ⊢
      have h2D := cellUnchanged_of_isEdited_false hm M 2 .D hother.1
      have hn2D : M.next ⟨2, by omega⟩ .D = ⟨1, by omega⟩ := h2D.1
      have h1C := cellUnchanged_of_isEdited_false hm M 1 .C hother.2.1
      have h3C := cellUnchanged_of_isEdited_false hm M 3 .C hother.2.2
      have hcoop := reachable_must_cooperate_on_Ck hk hM [.D, .D]
      have hrunDD : M.run M.init [.D, .D] = ⟨1, by omega⟩ := by
        rw [hinit, Mealy.run_cons, hn0D, Mealy.run_cons, hn2D]; rfl
      rw [hrunDD, state1_defects_on_repC hm M h1C h3C (k - 1)] at hcoop
      cases hcoop
  -- Step 2: Since `(0, D)` is the unique edited cell, `(1, C), (2, C), (3, C)` are unchanged.
  have h123_unchanged : isEditedCell hm M 1 .C = false ∧
                        isEditedCell hm M 2 .C = false ∧
                        isEditedCell hm M 3 .C = false := by
    unfold legacyEditCount allLegacyCells at h1
    simp only [List.filter, h0D_edited] at h1
    cases h0C : isEditedCell hm M 0 .C <;>
    cases h1C : isEditedCell hm M 1 .C <;>
    cases h1D : isEditedCell hm M 1 .D <;>
    cases h2C : isEditedCell hm M 2 .C <;>
    cases h2D : isEditedCell hm M 2 .D <;>
    cases h3C : isEditedCell hm M 3 .C <;>
    cases h3D : isEditedCell hm M 3 .D <;>
    simp [h0C, h1C, h1D, h2C, h2D, h3C, h3D] at h1 ⊢
  have h1C := cellUnchanged_of_isEdited_false hm M 1 .C h123_unchanged.1
  have h2C := cellUnchanged_of_isEdited_false hm M 2 .C h123_unchanged.2.1
  have h3C := cellUnchanged_of_isEdited_false hm M 3 .C h123_unchanged.2.2
  -- Step 3: States `1, 2, 3` are unreachable from `M.init`.
  have hdead : ∀ w : List Move,
      (M.run M.init w).val ≠ 1 ∧ (M.run M.init w).val ≠ 2 ∧ (M.run M.init w).val ≠ 3 := by
    intro w
    have hcoop := reachable_must_cooperate_on_Ck hk hM w
    refine ⟨?_, ?_, ?_⟩
    · intro hval
      have hq : M.run M.init w = ⟨1, by omega⟩ := Fin.ext hval
      rw [hq, state1_defects_on_repC hm M h1C h3C (k - 1)] at hcoop; cases hcoop
    · intro hval
      have hq : M.run M.init w = ⟨2, by omega⟩ := Fin.ext hval
      rw [hq, (state2_defects_on_repC hm M h2C (k - 1)).2] at hcoop; cases hcoop
    · intro hval
      have hq : M.run M.init w = ⟨3, by omega⟩ := Fin.ext hval
      rw [hq, (state3_defects_on_repC hm M h3C (k - 1)).2] at hcoop; cases hcoop
  -- Step 4: Compress reachable states into `Fin (m - 3)` by skipping `{1, 2, 3}`.
  let compress (q : Fin m) (hq : q.val ≠ 1 ∧ q.val ≠ 2 ∧ q.val ≠ 3) : Fin (m - 3) :=
    if h0 : q.val = 0 then ⟨0, by omega⟩
    else ⟨q.val - 3, by omega⟩
  have hcomp_inj : ∀ q₁ q₂ hq₁ hq₂, compress q₁ hq₁ = compress q₂ hq₂ → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂ heq
    have hval := congrArg Fin.val heq
    dsimp only [compress] at hval
    split at hval <;> split at hval <;> dsimp only at hval
    · exact Fin.ext (by omega)
    · omega
    · omega
    · exact Fin.ext (by omega)
  by_cases hk1 : k = 1
  · subst hk1
    have hle : 4 ≤ m - 3 := by
      apply fin_le_of_inj (fun i : Fin 4 =>
        compress (M.run M.init (witness4 i)) (hdead (witness4 i)))
      intro i j heq
      have hq := hcomp_inj _ _ (hdead (witness4 i)) (hdead (witness4 j)) heq
      have hp := same_parent_of_same_state (by omega) hM hq
      rw [witness4_parent i, witness4_parent j] at hp
      exact hp
    omega
  · have hk2 : k ≥ 2 := by omega
    have hle : 2 * k + 1 ≤ m - 3 := by
      apply fin_le_of_inj (fun i : Fin (2 * k + 1) =>
        compress (M.run M.init (witness k i)) (hdead (witness k i)))
      intro i j heq
      have hq := hcomp_inj _ _ (hdead (witness k i)) (hdead (witness k j)) heq
      exact witness_injective hk2 hM i j hq
    omega

/-! ### Explicit 1-write construction at capacity `max(4, 2k + 1) + 3` -/

/-- Lift any valid repair `B : Mealy N` with `B.init = 0`, `B.next 0 C = 0`, `B.out 0 C = C`
into a 1-write table-preserving repair of `Evolved FSM 4` on `N + 3` states:
state `0` stays at `0`, legacy slots `1, 2, 3` keep `Evolved FSM 4`'s exact rows,
and nonzero states `q` of `B` live at `q + 3`. Only `(0, D)` is edited! -/
def liftToOneEdit {N : Nat} (hN : N ≥ 1) (B : Mealy N) : Mealy (N + 3) where
  init := ⟨0, by omega⟩
  next q x :=
    if h0 : q.val = 0 then
      let dst := B.next ⟨0, hN⟩ x
      if dst.val = 0 then ⟨0, by omega⟩ else ⟨dst.val + 3, by omega⟩
    else if h1 : q.val < 4 then
      ⟨(fsm4Next ⟨q.val, h1⟩ x).val, by omega⟩
    else
      let dst := B.next ⟨q.val - 3, by omega⟩ x
      if dst.val = 0 then ⟨0, by omega⟩ else ⟨dst.val + 3, by omega⟩
  out q x :=
    if q.val = 0 then B.out ⟨0, hN⟩ x
    else if h1 : q.val < 4 then fsm4Out ⟨q.val, h1⟩ x
    else B.out ⟨q.val - 3, by omega⟩ x

/-- Map states of `B` into `liftToOneEdit hN B`: `0 ↦ 0` and `q ≠ 0 ↦ q + 3`. -/
def embedState {N : Nat} (q : Fin N) : Fin (N + 3) :=
  if q.val = 0 then ⟨0, by omega⟩ else ⟨q.val + 3, by omega⟩

theorem liftToOneEdit_run {N : Nat} (hN : N ≥ 1) (B : Mealy N)
    (hB0 : B.init = ⟨0, hN⟩) (w : List Move) :
    (liftToOneEdit hN B).run (liftToOneEdit hN B).init w =
      embedState (B.run B.init w) := by
  revert w
  refine list_snoc_rec ?_ ?_
  · simp [Mealy.run, liftToOneEdit, embedState, hB0]
  · intro w x ih
    rw [Mealy.run_append, ih, Mealy.run_append]
    have hs1 : (liftToOneEdit hN B).run (embedState (B.run B.init w)) [x] =
        (liftToOneEdit hN B).next (embedState (B.run B.init w)) x := rfl
    have hs2 : B.run (B.run B.init w) [x] = B.next (B.run B.init w) x := rfl
    rw [hs1, hs2]
    generalize B.run B.init w = q
    unfold liftToOneEdit embedState
    dsimp only
    by_cases hq0 : q.val = 0
    · have hqeq : q = ⟨0, hN⟩ := Fin.ext hq0
      simp [hqeq]
    · have hne0 : q.val + 3 ≠ 0 := by omega
      have hge4 : ¬ (q.val + 3 < 4) := by omega
      have hsub : (⟨q.val + 3 - 3, by have := q.isLt; omega⟩ : Fin N) = q :=
        Fin.ext (by dsimp only; omega)
      simp only [hq0, ↓reduceIte, hne0, hge4, ↓reduceDIte, hsub]

theorem liftToOneEdit_realizes {N k : Nat} (hN : N ≥ 1) (B : Mealy N)
    (hB0 : B.init = ⟨0, hN⟩) (hB : Realizes B k) :
    Realizes (liftToOneEdit hN B) k := by
  intro w x
  unfold Mealy.lastOut
  rw [liftToOneEdit_run hN B hB0 w, ← hB w x]
  unfold Mealy.lastOut
  generalize B.run B.init w = q
  unfold liftToOneEdit embedState
  dsimp only
  by_cases hq0 : q.val = 0
  · have hqeq : q = ⟨0, hN⟩ := Fin.ext hq0
    simp [hqeq]
  · have hne0 : q.val + 3 ≠ 0 := by omega
    have hge4 : ¬ (q.val + 3 < 4) := by omega
    have hsub : (⟨q.val + 3 - 3, by have := q.isLt; omega⟩ : Fin N) = q :=
      Fin.ext (by dsimp only; omega)
    simp only [hq0, ↓reduceIte, hne0, hge4, ↓reduceDIte, hsub]

theorem liftToOneEdit_editCount {N : Nat} (hN : N ≥ 1) (B : Mealy N)
    (h0C_next : (B.next ⟨0, hN⟩ .C).val = 0)
    (h0C_out : B.out ⟨0, hN⟩ .C = .C)
    (h0D_ne : (B.next ⟨0, hN⟩ .D).val ≠ 0) :
    legacyEditCount (by omega : 4 ≤ N + 3) (liftToOneEdit hN B) = 1 := by
  have h0C : isEditedCell (by omega) (liftToOneEdit hN B) 0 .C = false := by
    unfold isEditedCell liftToOneEdit
    simp [h0C_next, h0C_out, fsm4Next, fsm4Out]
  have h0D : isEditedCell (by omega) (liftToOneEdit hN B) 0 .D = true := by
    unfold isEditedCell liftToOneEdit
    simp only [h0D_ne, ↓reduceIte, fsm4Next, fsm4Out]
    simp
  have h1C : isEditedCell (by omega) (liftToOneEdit hN B) 1 .C = false := by
    unfold isEditedCell liftToOneEdit; simp
  have h1D : isEditedCell (by omega) (liftToOneEdit hN B) 1 .D = false := by
    unfold isEditedCell liftToOneEdit; simp
  have h2C : isEditedCell (by omega) (liftToOneEdit hN B) 2 .C = false := by
    unfold isEditedCell liftToOneEdit; simp
  have h2D : isEditedCell (by omega) (liftToOneEdit hN B) 2 .D = false := by
    unfold isEditedCell liftToOneEdit; simp
  have h3C : isEditedCell (by omega) (liftToOneEdit hN B) 3 .C = false := by
    unfold isEditedCell liftToOneEdit; simp
  have h3D : isEditedCell (by omega) (liftToOneEdit hN B) 3 .D = false := by
    unfold isEditedCell liftToOneEdit; simp
  unfold legacyEditCount allLegacyCells
  simp [List.filter, h0C, h0D, h1C, h1D, h2C, h2D, h3C, h3D]

/-- **Theorem C1 (Exact 1-Write Capacity Law):** For every `k ≥ 1`, a 1-write
table-preserving repair of `Evolved FSM 4` exists at capacity `max(4, 2k + 1) + 3`,
and no smaller capacity permits 1 write. -/
theorem one_edit_exact_capacity (k : Nat) (hk : k ≥ 1) :
    (∃ M : Mealy (max 4 (2 * k + 1) + 3),
      M.init = ⟨0, by omega⟩ ∧
      Realizes M k ∧
      legacyEditCount (by omega) M = 1) ∧
    (∀ m (hm : 4 ≤ m) (M : Mealy m),
      M.init = ⟨0, by omega⟩ → Realizes M k → legacyEditCount hm M = 1 →
      max 4 (2 * k + 1) + 3 ≤ m) := by
  refine ⟨?_, fun m hm M hi hM h1 => one_edit_capacity_lower_bound hm hk hi hM h1⟩
  by_cases hk1 : k = 1
  · subst hk1
    refine ⟨liftToOneEdit (by omega) (withOut k1Out), rfl,
            liftToOneEdit_realizes (by omega) (withOut k1Out) rfl k1_fixed_graph_realizes, ?_⟩
    exact liftToOneEdit_editCount (by omega) (withOut k1Out) rfl rfl (by decide)
  · have hk2 : k ≥ 2 := by omega
    have hmax : max 4 (2 * k + 1) = 2 * k + 1 := by omega
    have hbase : ∃ M : Mealy (2 * k + 1 + 3),
        M.init = ⟨0, by omega⟩ ∧
        Realizes M k ∧
        legacyEditCount (by omega) M = 1 := by
      refine ⟨liftToOneEdit (by omega) (minRepair k hk2), rfl,
              liftToOneEdit_realizes (by omega) (minRepair k hk2) rfl (minRepair_realizes k hk2), ?_⟩
      exact liftToOneEdit_editCount (by omega) (minRepair k hk2)
        (by unfold minRepair decodeParent decodeCount encodeMin; rfl)
        (by
          unfold minRepair decodeParent decodeCount
          dsimp only
          by_cases hc : 0 + 1 ≥ k <;> simp [hc, fsm4Out])
        (by
          unfold minRepair decodeParent decodeCount encodeMin
          simp [fsm4Next])
    have cast_ex : ∀ {a b : Nat} (hab : a = b) (hb : 4 ≤ b + 3) (ha : 4 ≤ a + 3),
        (∃ M : Mealy (a + 3), M.init = ⟨0, by omega⟩ ∧ Realizes M k ∧ legacyEditCount ha M = 1) →
        (∃ M : Mealy (b + 3), M.init = ⟨0, by omega⟩ ∧ Realizes M k ∧ legacyEditCount hb M = 1) := by
      intro a b hab _ _ h
      subst hab
      exact h
    exact cast_ex hmax.symm (by omega) (by omega) hbase

/-! ### Exact 2-write and 3-write frontier theorems -/

/-- **Theorem C2 (`k ≥ 2`, two writes at minimal capacity):** For every `k ≥ 2`,
`minRepair k hk` uses exactly `2` legacy writes — modifying only `(2, C)` and `(3, C)` —
at the minimum possible state count `2k + 1`. -/
theorem minRepair_editCount (k : Nat) (hk : k ≥ 2) :
    legacyEditCount (by omega : 4 ≤ 2 * k + 1) (minRepair k hk) = 2 := by
  have hdecP : ∀ s : Fin 4, decodeParent k ⟨s.val, by omega⟩ = s := by
    intro s
    rcases fin4_eq_or s with rfl | rfl | rfl | rfl <;> rfl
  have hdecC0 : decodeCount k ⟨(0 : Fin 4).val, by omega⟩ = 0 := rfl
  have hdecC1 : decodeCount k ⟨(1 : Fin 4).val, by omega⟩ = 0 := rfl
  have hdecC2 : decodeCount k ⟨(2 : Fin 4).val, by omega⟩ = 0 := rfl
  have hdecC3 : decodeCount k ⟨(3 : Fin 4).val, by omega⟩ = 1 := rfl
  have h0C : isEditedCell (by omega) (minRepair k hk) 0 .C = false := by
    unfold isEditedCell minRepair
    dsimp only
    rw [hdecP 0, hdecC0]
    dsimp only [encodeMin, fsm4Next, fsm4Out]
    by_cases hc : 0 + 1 ≥ k <;> simp [hc]
  have h0D : isEditedCell (by omega) (minRepair k hk) 0 .D = false := by
    unfold isEditedCell minRepair
    dsimp only
    rw [hdecP 0]
    dsimp only [encodeMin, fsm4Next, fsm4Out]
    simp
  have h1C : isEditedCell (by omega) (minRepair k hk) 1 .C = false := by
    unfold isEditedCell minRepair
    dsimp only
    rw [hdecP 1, hdecC1]
    dsimp only [encodeMin, fsm4Next, fsm4Out]
    have hlt : ¬ (0 + 1 ≥ k) := by omega
    have hle : min (k - 1) (min (0 + 1) k) ≤ 1 := by omega
    simp [hlt, hle]; rfl
  have h1D : isEditedCell (by omega) (minRepair k hk) 1 .D = false := by
    unfold isEditedCell minRepair
    dsimp only
    rw [hdecP 1]
    dsimp only [encodeMin, fsm4Next, fsm4Out]
    simp
  have h2C : isEditedCell (by omega) (minRepair k hk) 2 .C = true := by
    unfold isEditedCell minRepair
    dsimp only
    rw [hdecP 2, hdecC2]
    dsimp only [encodeMin, fsm4Next, fsm4Out]
    have hm1 : min (k - 1) (min (0 + 1) k) = 1 := by omega
    simp [hm1]
  have h2D : isEditedCell (by omega) (minRepair k hk) 2 .D = false := by
    unfold isEditedCell minRepair
    dsimp only
    rw [hdecP 2]
    dsimp only [encodeMin, fsm4Next, fsm4Out]
    simp
  have h3C : isEditedCell (by omega) (minRepair k hk) 3 .C = true := by
    unfold isEditedCell minRepair
    dsimp only
    rw [hdecP 3, hdecC3]
    dsimp only [encodeMin, fsm4Next, fsm4Out]
    by_cases hk2 : k = 2
    · subst hk2; simp
    · have hlt : ¬ (1 + 1 ≥ k) := by omega
      have hgt : ¬ (min (k - 1) (min (1 + 1) k) ≤ 1) := by omega
      simp [hlt, hgt]
      change ¬ (k + 1 + min (k - 1) (min 2 k) = 3)
      omega
  have h3D : isEditedCell (by omega) (minRepair k hk) 3 .D = false := by
    unfold isEditedCell minRepair
    dsimp only
    rw [hdecP 3]
    dsimp only [encodeMin, fsm4Next, fsm4Out]
    simp
  unfold legacyEditCount allLegacyCells
  simp [List.filter, h0C, h0D, h1C, h1D, h2C, h2D, h3C, h3D]

/-- **Theorem C3 (`k = 1` at capacity 4 requires 3 writes):** Any 4-state repair of
`protectedSpec 1` starting at `0` must modify all three cells `(1, C), (2, C), (3, C)`. -/
theorem k1_capacity4_requires_three_edits {M : Mealy 4}
    (hM : Realizes M 1) :
    legacyEditCount (Nat.le_refl 4) M ≥ 3 := by
  have h1C : isEditedCell (Nat.le_refl 4) M 1 .C = true := by
    cases hn : isEditedCell (Nat.le_refl 4) M 1 .C with
    | true => rfl
    | false =>
      exfalso
      have hu := cellUnchanged_of_isEdited_false (Nat.le_refl 4) M 1 .C hn
      have ho1 : M.out 1 .C = .D := hu.2
      have hdead : ∀ w : List Move, M.run M.init w ≠ 1 := by
        intro w hq
        have hcoop := reachable_must_cooperate_on_Ck (by omega : 1 ≥ 1) hM w
        rw [hq] at hcoop
        change M.out 1 .C = .C at hcoop
        rw [ho1] at hcoop
        cases hcoop
      let drop1 (q : Fin 4) (hq : q ≠ 1) : Fin 3 :=
        if q.val = 0 then 0 else ⟨q.val - 1, by
          have : q.val ≠ 1 := fun e => hq (Fin.ext e)
          omega⟩
      have hle : 4 ≤ 3 := by
        apply fin_le_of_inj (fun i : Fin 4 => drop1 (M.run M.init (witness4 i)) (hdead (witness4 i)))
        intro i j heq
        have hq : M.run M.init (witness4 i) = M.run M.init (witness4 j) := by
          have hval := congrArg Fin.val heq
          dsimp only [drop1] at hval
          have hi := hdead (witness4 i)
          have hj := hdead (witness4 j)
          have hvi : (M.run M.init (witness4 i)).val ≠ 1 := fun e => hi (Fin.ext e)
          have hvj : (M.run M.init (witness4 j)).val ≠ 1 := fun e => hj (Fin.ext e)
          split at hval <;> split at hval
          · exact Fin.ext (by omega)
          · change (0 : Nat) = (M.run M.init (witness4 j)).val - 1 at hval; omega
          · change (M.run M.init (witness4 i)).val - 1 = (0 : Nat) at hval; omega
          · change (M.run M.init (witness4 i)).val - 1 = (M.run M.init (witness4 j)).val - 1 at hval
            exact Fin.ext (by omega)
        have hp := same_parent_of_same_state (by omega) hM hq
        rw [witness4_parent i, witness4_parent j] at hp
        exact hp
      omega
  have h2C : isEditedCell (Nat.le_refl 4) M 2 .C = true := by
    cases hn : isEditedCell (Nat.le_refl 4) M 2 .C with
    | true => rfl
    | false =>
      exfalso
      have hu := cellUnchanged_of_isEdited_false (Nat.le_refl 4) M 2 .C hn
      have ho2 : M.out 2 .C = .D := hu.2
      have hdead : ∀ w : List Move, M.run M.init w ≠ 2 := by
        intro w hq
        have hcoop := reachable_must_cooperate_on_Ck (by omega : 1 ≥ 1) hM w
        rw [hq] at hcoop
        change M.out 2 .C = .C at hcoop
        rw [ho2] at hcoop
        cases hcoop
      let drop2 (q : Fin 4) (hq : q ≠ 2) : Fin 3 :=
        if hlt : q.val < 2 then ⟨q.val, by omega⟩ else ⟨q.val - 1, by
          have : q.val ≠ 2 := fun e => hq (Fin.ext e)
          omega⟩
      have hle : 4 ≤ 3 := by
        apply fin_le_of_inj (fun i : Fin 4 => drop2 (M.run M.init (witness4 i)) (hdead (witness4 i)))
        intro i j heq
        have hq : M.run M.init (witness4 i) = M.run M.init (witness4 j) := by
          have hval := congrArg Fin.val heq
          dsimp only [drop2] at hval
          have hi := hdead (witness4 i)
          have hj := hdead (witness4 j)
          have hvi : (M.run M.init (witness4 i)).val ≠ 2 := fun e => hi (Fin.ext e)
          have hvj : (M.run M.init (witness4 j)).val ≠ 2 := fun e => hj (Fin.ext e)
          split at hval <;> split at hval <;> dsimp only at hval <;> exact Fin.ext (by omega)
        have hp := same_parent_of_same_state (by omega) hM hq
        rw [witness4_parent i, witness4_parent j] at hp
        exact hp
      omega
  have h3C : isEditedCell (Nat.le_refl 4) M 3 .C = true := by
    cases hn : isEditedCell (Nat.le_refl 4) M 3 .C with
    | true => rfl
    | false =>
      exfalso
      have hu := cellUnchanged_of_isEdited_false (Nat.le_refl 4) M 3 .C hn
      have ho3 : M.out 3 .C = .D := hu.2
      have hdead : ∀ w : List Move, M.run M.init w ≠ 3 := by
        intro w hq
        have hcoop := reachable_must_cooperate_on_Ck (by omega : 1 ≥ 1) hM w
        rw [hq] at hcoop
        change M.out 3 .C = .C at hcoop
        rw [ho3] at hcoop
        cases hcoop
      let drop3 (q : Fin 4) (hq : q ≠ 3) : Fin 3 :=
        ⟨q.val, by
          have : q.val ≠ 3 := fun e => hq (Fin.ext e)
          omega⟩
      have hle : 4 ≤ 3 := by
        apply fin_le_of_inj (fun i : Fin 4 => drop3 (M.run M.init (witness4 i)) (hdead (witness4 i)))
        intro i j heq
        have hq : M.run M.init (witness4 i) = M.run M.init (witness4 j) :=
          Fin.ext (Fin.mk.inj heq)
        have hp := same_parent_of_same_state (by omega) hM hq
        rw [witness4_parent i, witness4_parent j] at hp
        exact hp
      omega
  unfold legacyEditCount allLegacyCells
  simp only [List.filter, h1C, h2C, h3C]
  cases isEditedCell (Nat.le_refl 4) M 0 .C <;>
  cases isEditedCell (Nat.le_refl 4) M 0 .D <;>
  cases isEditedCell (Nat.le_refl 4) M 1 .D <;>
  cases isEditedCell (Nat.le_refl 4) M 2 .D <;>
  cases isEditedCell (Nat.le_refl 4) M 3 .D <;>
  simp

/-- Explicit 5-state, 2-write repair for `k = 1` (cloning state 3 into fresh slot 4,
editing only `(1, C) → (4, C)` and `(2, C) → (2, C)` while leaving slot 3 untouched). -/
def k1TwoEdit : Mealy 5 where
  init := 0
  next
    | ⟨0, _⟩, .C => 0
    | ⟨0, _⟩, .D => 2
    | ⟨1, _⟩, .C => 4
    | ⟨1, _⟩, .D => 0
    | ⟨2, _⟩, .C => 2
    | ⟨2, _⟩, .D => 1
    | ⟨3, _⟩, .C => 3
    | ⟨3, _⟩, .D => 1
    | ⟨4, _⟩, .C => 4
    | ⟨4, _⟩, .D => 1
  out
    | ⟨0, _⟩, .C => .C
    | ⟨0, _⟩, .D => .D
    | ⟨1, _⟩, .C => .C
    | ⟨1, _⟩, .D => .C
    | ⟨2, _⟩, .C => .C
    | ⟨2, _⟩, .D => .C
    | ⟨3, _⟩, .C => .D
    | ⟨3, _⟩, .D => .D
    | ⟨4, _⟩, .C => .C
    | ⟨4, _⟩, .D => .D

def k1Map : Fin 4 → Fin 5
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => 1
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4

theorem k1TwoEdit_run (w : List Move) :
    k1TwoEdit.run 0 w = k1Map (fsm4.run 0 w) := by
  revert w
  refine list_snoc_rec rfl ?_
  intro w x ih
  rw [Mealy.run_append, ih, Mealy.run_append]
  have hs1 : k1TwoEdit.run (k1Map (fsm4.run 0 w)) [x] = k1TwoEdit.next (k1Map (fsm4.run 0 w)) x := rfl
  have hs2 : fsm4.run (fsm4.run 0 w) [x] = fsm4Next (fsm4.run 0 w) x := rfl
  rw [hs1, hs2]
  generalize fsm4.run 0 w = s
  match s, x with
  | ⟨0, _⟩, .C | ⟨0, _⟩, .D | ⟨1, _⟩, .C | ⟨1, _⟩, .D
  | ⟨2, _⟩, .C | ⟨2, _⟩, .D | ⟨3, _⟩, .C | ⟨3, _⟩, .D => rfl

/-- **Theorem C4 (`k = 1`, 2 writes at capacity 5):** `k1TwoEdit` realizes `protectedSpec 1`
in 5 states using exactly 2 legacy writes. -/
theorem k1TwoEdit_correct :
    Realizes k1TwoEdit 1 ∧ legacyEditCount (by omega : 4 ≤ 5) k1TwoEdit = 2 := by
  refine ⟨?_, by decide⟩
  intro w x
  change k1TwoEdit.out (k1TwoEdit.run 0 w) x = protectedSpec 1 w x
  rw [k1TwoEdit_run w]
  cases x with
  | C =>
    rw [protectedSpec_C]
    have hge : trailingC w + 1 ≥ 1 := by omega
    simp only [hge, ↓reduceIte]
    generalize fsm4.run 0 w = s
    match s with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
  | D =>
    rw [protectedSpec_D (by omega)]
    unfold Mealy.lastOut
    generalize fsm4.run 0 w = s
    match s with
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl

/-- Concrete `k = 2` summary: 5 states suffice with 2 writes; 1 write requires 8 states. -/
theorem k2_headline :
    (Realizes (minRepair 2 (by omega)) 2 ∧
     legacyEditCount (by omega) (minRepair 2 (by omega)) = 2) ∧
    (∀ n (M : Mealy n), Realizes M 2 → 5 ≤ n) ∧
    (∀ m (hm : 4 ≤ m) (M : Mealy m),
      M.init = ⟨0, by omega⟩ → Realizes M 2 → legacyEditCount hm M = 1 → 8 ≤ m) :=
  ⟨⟨minRepair_realizes 2 (by omega), minRepair_editCount 2 (by omega)⟩,
   fun _ _ hM => min_states_lower_bound (by omega) hM,
   fun _ hm _ hi hM h1 => one_edit_capacity_lower_bound hm (by omega) hi hM h1⟩

end TeachingForgiveness
