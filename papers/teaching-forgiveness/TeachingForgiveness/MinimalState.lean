import TeachingForgiveness.Model

/-!
# Exact Minimum State Count: `N(k) = max(4, 2k + 1)`

Proves for every integer `k ≥ 1` that the minimum number of states of any
deterministic Mealy machine realizing the protected `k`-forgiveness
specification of `Evolved FSM 4` is `max(4, 2k + 1)`.
-/

namespace TeachingForgiveness

/-! ### Self-contained finite pigeonhole principle -/

/-- Injecting `Fin m` into `Fin n` forces `m ≤ n`. -/
theorem fin_le_of_inj {m n : Nat} (f : Fin m → Fin n)
    (hinj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => exact Nat.le_refl 0
    | succ m' => exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ m'⟩)
  | succ n ih =>
    cases m with
    | zero => exact Nat.zero_le _
    | succ m' =>
      let t := f ⟨m', Nat.lt_succ_self m'⟩
      let drop (y : Fin (n + 1)) (hy : y ≠ t) : Fin n :=
        if hlt : y.val < t.val then
          ⟨y.val, by omega⟩
        else
          ⟨y.val - 1, by
            have hne : y.val ≠ t.val := fun heq => hy (Fin.ext heq)
            omega⟩
      have hdrop_inj : ∀ {y₁ y₂ h₁ h₂}, drop y₁ h₁ = drop y₂ h₂ → y₁ = y₂ := by
        intro y₁ y₂ h₁ h₂ heq
        have hval := congrArg Fin.val heq
        dsimp only [drop] at hval
        split at hval <;> split at hval <;> dsimp only at hval
        · exact Fin.ext hval
        · have : y₂.val ≠ t.val := fun e => h₂ (Fin.ext e)
          omega
        · have : y₁.val ≠ t.val := fun e => h₁ (Fin.ext e)
          omega
        · have hne1 : y₁.val ≠ t.val := fun e => h₁ (Fin.ext e)
          have hne2 : y₂.val ≠ t.val := fun e => h₂ (Fin.ext e)
          exact Fin.ext (by omega)
      let g_ne (i : Fin m') : f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ≠ t := by
        intro heq
        have hi := hinj ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩ ⟨m', Nat.lt_succ_self m'⟩ heq
        have hv := congrArg Fin.val hi
        dsimp at hv
        omega
      let g : Fin m' → Fin n := fun i => drop (f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) (g_ne i)
      have hg_inj : ∀ i j, g i = g j → i = j := by
        intro i j heq
        have hf := hdrop_inj (h₁ := g_ne i) (h₂ := g_ne j) heq
        have hij := hinj _ _ hf
        exact Fin.ext (Fin.mk.inj hij)
      have hle := ih g hg_inj
      omega

/-! ### Helper lemmas for `fsm4` runs along `C` runs and `D` probes -/

theorem fsm4_run_replicate_C_2 (r : Nat) :
    fsm4.run 2 (List.replicate r .C) = 2 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, Mealy.run_cons]
    exact ih

theorem fsm4_run_replicate_C_3 (r : Nat) :
    fsm4.run 3 (List.replicate r .C) = 3 := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [List.replicate_succ, Mealy.run_cons]
    exact ih

theorem fsm4_run_D_repC (r : Nat) :
    fsm4.run 0 (.D :: List.replicate r .C) = 2 := by
  rw [Mealy.run_cons]
  exact fsm4_run_replicate_C_2 r

theorem fsm4_run_DD_repC (r : Nat) (hr : r ≥ 1) :
    fsm4.run 0 (.D :: .D :: List.replicate r .C) = 3 := by
  cases r with
  | zero => omega
  | succ r' =>
    rw [List.replicate_succ, Mealy.run_cons, Mealy.run_cons, Mealy.run_cons]
    exact fsm4_run_replicate_C_3 r'

/-- Any two distinct states of `Evolved FSM 4` are separated by one of `D`, `DD`, or `DDD`. -/
theorem fsm4_D_separates (s₁ s₂ : Fin 4) (hne : s₁ ≠ s₂) :
    fsm4.lastOut s₁ [] .D ≠ fsm4.lastOut s₂ [] .D ∨
    fsm4.lastOut s₁ [.D] .D ≠ fsm4.lastOut s₂ [.D] .D ∨
    fsm4.lastOut s₁ [.D, .D] .D ≠ fsm4.lastOut s₂ [.D, .D] .D := by
  rcases fin4_eq_or s₁ with rfl | rfl | rfl | rfl <;>
  rcases fin4_eq_or s₂ with rfl | rfl | rfl | rfl <;>
  first | exact absurd rfl hne | decide

/-- If two histories reach the same state in a machine realizing `protectedSpec k` (`k ≥ 1`),
they must reach the same parent state in `Evolved FSM 4`. -/
theorem same_parent_of_same_state {n k : Nat} (hk : k ≥ 1) {M : Mealy n}
    (hM : Realizes M k) {w₁ w₂ : List Move}
    (heq : M.run M.init w₁ = M.run M.init w₂) :
    fsm4.run 0 w₁ = fsm4.run 0 w₂ := by
  by_cases h : fsm4.run 0 w₁ = fsm4.run 0 w₂
  · exact h
  · exfalso
    have hsep := fsm4_D_separates (fsm4.run 0 w₁) (fsm4.run 0 w₂) h
    have hD : ∀ (u : List Move), fsm4.lastOut (fsm4.run 0 w₁) u .D =
        fsm4.lastOut (fsm4.run 0 w₂) u .D := by
      intro u
      rw [← Mealy.lastOut_append, ← Mealy.lastOut_append,
          ← protectedSpec_D hk (w₁ ++ u), ← protectedSpec_D hk (w₂ ++ u),
          ← hM (w₁ ++ u) .D, ← hM (w₂ ++ u) .D,
          Mealy.lastOut_append, Mealy.lastOut_append, heq]
    rcases hsep with h1 | h2 | h3
    · exact h1 (hD [])
    · exact h2 (hD [.D])
    · exact h3 (hD [.D, .D])

/-! ### Lower bound: `n ≥ max(4, 2k + 1)` -/

/-- Four Myhill–Nerode witnesses for `k = 1`. -/
def witness4 : Fin 4 → List Move
  | ⟨0, _⟩ => []
  | ⟨1, _⟩ => [.D, .D]
  | ⟨2, _⟩ => [.D]
  | ⟨3, _⟩ => [.D, .D, .C]

theorem witness4_parent (i : Fin 4) : fsm4.run 0 (witness4 i) = i :=
  match i with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl

/-- For `k ≥ 1`, every deterministic Mealy machine realizing `protectedSpec k` has `n ≥ 4`. -/
theorem min_states_ge_4 {n k : Nat} (hk : k ≥ 1) {M : Mealy n} (hM : Realizes M k) :
    4 ≤ n := by
  apply fin_le_of_inj (fun i : Fin 4 => M.run M.init (witness4 i))
  intro i j heq
  have hp := same_parent_of_same_state hk hM heq
  rw [witness4_parent i, witness4_parent j] at hp
  exact hp

/-- `2k + 1` pairwise Myhill–Nerode inequivalent witness histories for `k ≥ 2`. -/
def witness (k : Nat) (i : Fin (2 * k + 1)) : List Move :=
  if i.val = 0 then []
  else if i.val = 1 then [.D, .D]
  else if i.val < k + 2 then .D :: List.replicate (i.val - 2) .C
  else .D :: .D :: List.replicate (i.val - (k + 1)) .C

theorem witness_parent {k : Nat} (i : Fin (2 * k + 1)) :
    fsm4.run 0 (witness k i) =
      if i.val = 0 then 0
      else if i.val = 1 then 1
      else if i.val < k + 2 then 2
      else 3 := by
  unfold witness
  split
  · rfl
  · split
    · rfl
    · split
      · exact fsm4_run_D_repC (i.val - 2)
      · exact fsm4_run_DD_repC (i.val - (k + 1)) (by omega)

/-- Separating two distinct counts `r₁ < r₂ ≤ k - 1` within parent state 2. -/
theorem separate_state2 {n k : Nat} (hk : k ≥ 2) {M : Mealy n} (hM : Realizes M k)
    {r₁ r₂ : Nat} (hlt : r₁ < r₂) (hbound : r₂ ≤ k - 1) :
    M.run M.init (.D :: List.replicate r₁ .C) ≠
    M.run M.init (.D :: List.replicate r₂ .C) := by
  intro heq
  let u := List.replicate (k - 1 - r₂) Move.C
  have hout : M.lastOut M.init ((.D :: List.replicate r₁ .C) ++ u) .C =
              M.lastOut M.init ((.D :: List.replicate r₂ .C) ++ u) .C := by
    rw [Mealy.lastOut_append, Mealy.lastOut_append, heq]
  rw [hM, hM, protectedSpec_C, protectedSpec_C] at hout
  have ht1 : trailingC ((.D :: List.replicate r₁ .C) ++ u) = r₁ + (k - 1 - r₂) := by
    rw [trailingC_append_replicate_C, trailingC_cons_D_replicate_C]
  have ht2 : trailingC ((.D :: List.replicate r₂ .C) ++ u) = r₂ + (k - 1 - r₂) := by
    rw [trailingC_append_replicate_C, trailingC_cons_D_replicate_C]
  rw [ht1, ht2] at hout
  have hge2 : r₂ + (k - 1 - r₂) + 1 ≥ k := by omega
  have hlt1 : ¬ (r₁ + (k - 1 - r₂) + 1 ≥ k) := by omega
  simp only [hge2, hlt1, ↓reduceIte] at hout
  have hf1 : fsm4.lastOut 0 ((.D :: List.replicate r₁ .C) ++ u) .C = .D := by
    unfold Mealy.lastOut
    rw [Mealy.run_append, fsm4_run_D_repC, fsm4_run_replicate_C_2]
    rfl
  rw [hf1] at hout
  cases hout

/-- Separating two distinct counts `1 ≤ r₁ < r₂ ≤ k - 1` within parent state 3. -/
theorem separate_state3 {n k : Nat} (hk : k ≥ 2) {M : Mealy n} (hM : Realizes M k)
    {r₁ r₂ : Nat} (hr1 : r₁ ≥ 1) (hlt : r₁ < r₂) (hbound : r₂ ≤ k - 1) :
    M.run M.init (.D :: .D :: List.replicate r₁ .C) ≠
    M.run M.init (.D :: .D :: List.replicate r₂ .C) := by
  intro heq
  let u := List.replicate (k - 1 - r₂) Move.C
  have hout : M.lastOut M.init ((.D :: .D :: List.replicate r₁ .C) ++ u) .C =
              M.lastOut M.init ((.D :: .D :: List.replicate r₂ .C) ++ u) .C := by
    rw [Mealy.lastOut_append, Mealy.lastOut_append, heq]
  rw [hM, hM, protectedSpec_C, protectedSpec_C] at hout
  have ht1 : trailingC ((.D :: .D :: List.replicate r₁ .C) ++ u) = r₁ + (k - 1 - r₂) := by
    rw [trailingC_append_replicate_C, trailingC_cons_DD_replicate_C]
  have ht2 : trailingC ((.D :: .D :: List.replicate r₂ .C) ++ u) = r₂ + (k - 1 - r₂) := by
    rw [trailingC_append_replicate_C, trailingC_cons_DD_replicate_C]
  rw [ht1, ht2] at hout
  have hge2 : r₂ + (k - 1 - r₂) + 1 ≥ k := by omega
  have hlt1 : ¬ (r₁ + (k - 1 - r₂) + 1 ≥ k) := by omega
  simp only [hge2, hlt1, ↓reduceIte] at hout
  have hf1 : fsm4.lastOut 0 ((.D :: .D :: List.replicate r₁ .C) ++ u) .C = .D := by
    unfold Mealy.lastOut
    rw [Mealy.run_append, fsm4_run_DD_repC r₁ hr1, fsm4_run_replicate_C_3]
    rfl
  rw [hf1] at hout
  cases hout

/-- All `2k + 1` witness histories reach pairwise distinct states in any valid repair for `k ≥ 2`. -/
theorem witness_injective {n k : Nat} (hk : k ≥ 2) {M : Mealy n} (hM : Realizes M k) :
    ∀ i j : Fin (2 * k + 1),
      M.run M.init (witness k i) = M.run M.init (witness k j) → i = j := by
  intro i j heq
  have hp := same_parent_of_same_state (by omega) hM heq
  rw [witness_parent i, witness_parent j] at hp
  by_cases hi0 : i.val = 0
  · by_cases hj0 : j.val = 0
    · exact Fin.ext (by omega)
    · exfalso
      simp only [hi0, hj0, ↓reduceIte] at hp
      split at hp
      · exact absurd hp (by decide)
      · split at hp
        · exact absurd hp (by decide)
        · exact absurd hp (by decide)
  · by_cases hi1 : i.val = 1
    · by_cases hj0 : j.val = 0
      · exfalso; simp [hi1, hj0] at hp
      · by_cases hj1 : j.val = 1
        · exact Fin.ext (by omega)
        · exfalso
          by_cases hj2 : j.val < k + 2
          · simp [hi1, hj0, hj1, hj2] at hp
          · simp [hi1, hj0, hj1, hj2] at hp
    · by_cases hi2 : i.val < k + 2
      · by_cases hj0 : j.val = 0
        · exfalso; simp [hi0, hi1, hi2, hj0] at hp
        · by_cases hj1 : j.val = 1
          · exfalso; simp [hi0, hi1, hi2, hj1] at hp
          · by_cases hj2 : j.val < k + 2
            · simp only [witness, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at heq
              by_cases hlt : i.val < j.val
              · exact absurd heq (separate_state2 hk hM (by omega) (by omega))
              · by_cases hgt : j.val < i.val
                · exact absurd heq.symm (separate_state2 hk hM (by omega) (by omega))
                · exact Fin.ext (by omega)
            · exfalso; simp [hi0, hi1, hi2, hj0, hj1, hj2] at hp
      · by_cases hj0 : j.val = 0
        · exfalso; simp [hi0, hi1, hi2, hj0] at hp
        · by_cases hj1 : j.val = 1
          · exfalso; simp [hi0, hi1, hi2, hj1] at hp
          · by_cases hj2 : j.val < k + 2
            · exfalso; simp [hi0, hi1, hi2, hj0, hj1, hj2] at hp
            · simp only [witness, hi0, hi1, hi2, hj0, hj1, hj2, ↓reduceIte] at heq
              by_cases hlt : i.val < j.val
              · exact absurd heq (separate_state3 hk hM (by omega) (by omega) (by omega))
              · by_cases hgt : j.val < i.val
                · exact absurd heq.symm (separate_state3 hk hM (by omega) (by omega) (by omega))
                · exact Fin.ext (by omega)

/-- **Theorem B (Lower bound):** Every deterministic Mealy machine realizing protected
`k`-forgiveness (`k ≥ 1`) has at least `max(4, 2k + 1)` states. -/
theorem min_states_lower_bound {n k : Nat} (hk : k ≥ 1) {M : Mealy n} (hM : Realizes M k) :
    max 4 (2 * k + 1) ≤ n := by
  by_cases hk1 : k = 1
  · subst hk1
    have h4 := min_states_ge_4 (by omega) hM
    omega
  · have hk2 : k ≥ 2 := by omega
    have h2k : 2 * k + 1 ≤ n := fin_le_of_inj _ (witness_injective hk2 hM)
    omega

/-! ### Upper bound: explicit `(2k + 1)`-state construction for every `k ≥ 2` -/

/-- Canonical index of state `(parent, count)` in the minimal `(2k + 1)`-state machine (`k ≥ 2`):
- `0` encodes parent state `0`
- `1` encodes parent state `1`
- `2` encodes `2₀` (reusing legacy slot 2)
- `3` encodes `3₁` (reusing legacy slot 3)
- `3 + r` (`1 ≤ r ≤ k - 1`) encodes `2_r`
- `k + 1 + r` (`2 ≤ r ≤ k - 1`) encodes `3_r`. -/
def encodeMin (k : Nat) (hk : k ≥ 2) (s : Fin 4) (c : Nat) : Fin (2 * k + 1) :=
  let c' := min (k - 1) c
  match s with
  | ⟨0, _⟩ => ⟨0, by omega⟩
  | ⟨1, _⟩ => ⟨1, by omega⟩
  | ⟨2, _⟩ =>
    if c' = 0 then ⟨2, by omega⟩
    else ⟨3 + c', by omega⟩
  | ⟨3, _⟩ =>
    if c' ≤ 1 then ⟨3, by omega⟩
    else ⟨k + 1 + c', by omega⟩

/-- Decode the parent state in `Fin 4` from an index in `Fin (2k + 1)`. -/
def decodeParent (k : Nat) (q : Fin (2 * k + 1)) : Fin 4 :=
  if q.val = 0 then 0
  else if q.val = 1 then 1
  else if q.val = 2 then 2
  else if q.val = 3 then 3
  else if q.val < k + 3 then 2
  else 3

/-- Decode the tracked capped trailing-`C` count from an index in `Fin (2k + 1)`. -/
def decodeCount (k : Nat) (q : Fin (2 * k + 1)) : Nat :=
  if q.val = 0 then 0
  else if q.val = 1 then 0
  else if q.val = 2 then 0
  else if q.val = 3 then 1
  else if q.val < k + 3 then q.val - 3
  else q.val - (k + 1)

/-- Minimal `(2k + 1)`-state Mealy machine realizing protected `k`-forgiveness for every `k ≥ 2`.
It reuses legacy slots `0, 1, 2 (= 2₀), 3 (= 3₁)` and modifies only cells `(2, C)` and `(3, C)`. -/
def minRepair (k : Nat) (hk : k ≥ 2) : Mealy (2 * k + 1) where
  init := ⟨0, by omega⟩
  next q x :=
    let s := decodeParent k q
    let c := decodeCount k q
    let n := match x with | .C => min (c + 1) k | .D => 0
    encodeMin k hk (fsm4Next s x) n
  out q x :=
    let s := decodeParent k q
    let c := decodeCount k q
    match x with
    | .D => fsm4Out s .D
    | .C => if c + 1 ≥ k then .C else fsm4Out s .C

/-- Reachability invariant of `Evolved FSM 4`:
- whenever `fsm4` is in state `1`, the last move was `D`, so `trailingC w = 0`;
- whenever `fsm4` is in state `3`, the last move was `C`, so `trailingC w ≥ 1`. -/
theorem fsm4_trailingC_invariant (w : List Move) :
    (fsm4.run 0 w = 1 → trailingC w = 0) ∧
    (fsm4.run 0 w = 3 → trailingC w ≥ 1) := by
  revert w
  refine list_snoc_rec ?_ ?_
  · constructor <;> intro h <;> simp [Mealy.run] at h
  · intro w x _ih
    rw [Mealy.run_append]
    cases x with
    | C =>
      rw [trailingC_append_C]
      have hrun : fsm4.run (fsm4.run 0 w) [.C] = fsm4Next (fsm4.run 0 w) .C := rfl
      rw [hrun]
      rcases fin4_eq_or (fsm4.run 0 w) with hs | hs | hs | hs <;> rw [hs] <;>
        constructor <;> intro h <;> first | omega | (simp [fsm4Next] at h)
    | D =>
      rw [trailingC_append_D]
      have hrun : fsm4.run (fsm4.run 0 w) [.D] = fsm4Next (fsm4.run 0 w) .D := rfl
      rw [hrun]
      rcases fin4_eq_or (fsm4.run 0 w) with hs | hs | hs | hs <;> rw [hs] <;>
        constructor <;> intro h <;> first | rfl | (simp [fsm4Next] at h)

theorem decodeParent_encodeMin (k : Nat) (hk : k ≥ 2) (s : Fin 4) (c : Nat) :
    decodeParent k (encodeMin k hk s c) = s := by
  rcases fin4_eq_or s with rfl | rfl | rfl | rfl
  · rfl
  · rfl
  · unfold encodeMin decodeParent
    dsimp only
    split
    · rfl
    · rename_i h0
      have h1 : 3 + min (k - 1) c ≠ 0 := by omega
      have h2 : 3 + min (k - 1) c ≠ 1 := by omega
      have h3 : 3 + min (k - 1) c ≠ 2 := by omega
      have h4 : 3 + min (k - 1) c ≠ 3 := by omega
      have h5 : 3 + min (k - 1) c < k + 3 := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte]
  · unfold encodeMin decodeParent
    dsimp only
    split
    · rfl
    · rename_i hle
      have h1 : k + 1 + min (k - 1) c ≠ 0 := by omega
      have h2 : k + 1 + min (k - 1) c ≠ 1 := by omega
      have h3 : k + 1 + min (k - 1) c ≠ 2 := by omega
      have h4 : k + 1 + min (k - 1) c ≠ 3 := by omega
      have h5 : ¬ (k + 1 + min (k - 1) c < k + 3) := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte]

theorem decodeCount_encodeMin (k : Nat) (hk : k ≥ 2) (s : Fin 4) (c : Nat)
    (hs1 : s = 1 → c = 0) (hs3 : s = 3 → c ≥ 1) :
    (s = 2 ∨ s = 3 → decodeCount k (encodeMin k hk s c) = min (k - 1) c) ∧
    (s = 0 → decodeCount k (encodeMin k hk s c) = 0) ∧
    (s = 1 → decodeCount k (encodeMin k hk s c) = 0) := by
  rcases fin4_eq_or s with rfl | rfl | rfl | rfl
  · refine ⟨by intro h; rcases h with h | h <;> simp at h, fun _ => rfl, fun h => by simp at h⟩
  · refine ⟨by intro h; rcases h with h | h <;> simp at h, fun h => by simp at h, fun _ => rfl⟩
  · refine ⟨?_, fun h => by simp at h, fun h => by simp at h⟩
    intro _
    unfold encodeMin decodeCount
    dsimp only
    split
    · rename_i h0; simp only [h0, ↓reduceIte]; rfl
    · rename_i h0
      have h1 : 3 + min (k - 1) c ≠ 0 := by omega
      have h2 : 3 + min (k - 1) c ≠ 1 := by omega
      have h3 : 3 + min (k - 1) c ≠ 2 := by omega
      have h4 : 3 + min (k - 1) c ≠ 3 := by omega
      have h5 : 3 + min (k - 1) c < k + 3 := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      omega
  · refine ⟨?_, fun h => by simp at h, fun h => by simp at h⟩
    intro _
    have hc1 : c ≥ 1 := hs3 rfl
    unfold encodeMin decodeCount
    dsimp only
    split
    · rename_i hle
      have : min (k - 1) c = 1 := by omega
      simp only [this, ↓reduceIte]; rfl
    · rename_i hle
      have h1 : k + 1 + min (k - 1) c ≠ 0 := by omega
      have h2 : k + 1 + min (k - 1) c ≠ 1 := by omega
      have h3 : k + 1 + min (k - 1) c ≠ 2 := by omega
      have h4 : k + 1 + min (k - 1) c ≠ 3 := by omega
      have h5 : ¬ (k + 1 + min (k - 1) c < k + 3) := by omega
      simp only [h1, h2, h3, h4, h5, ↓reduceIte]
      omega

theorem encodeMin_eq_of_min_eq (k : Nat) (hk : k ≥ 2) (s : Fin 4) {c₁ c₂ : Nat}
    (h : min (k - 1) c₁ = min (k - 1) c₂) :
    encodeMin k hk s c₁ = encodeMin k hk s c₂ := by
  unfold encodeMin
  simp only [h]

/-- Forward simulation invariant of `minRepair k hk`: after any history `w`, `minRepair`
is in `encodeMin k hk (fsm4.run 0 w) (trailingC w)`. -/
theorem minRepair_run (k : Nat) (hk : k ≥ 2) (w : List Move) :
    (minRepair k hk).run (minRepair k hk).init w =
      encodeMin k hk (fsm4.run 0 w) (trailingC w) := by
  revert w
  refine list_snoc_rec rfl ?_
  intro w x ih
  rw [Mealy.run_append, ih, Mealy.run_append]
  have hstep1 : (minRepair k hk).run (encodeMin k hk (fsm4.run 0 w) (trailingC w)) [x] =
      (minRepair k hk).next (encodeMin k hk (fsm4.run 0 w) (trailingC w)) x := rfl
  have hstep2 : fsm4.run (fsm4.run 0 w) [x] = fsm4Next (fsm4.run 0 w) x := rfl
  rw [hstep1, hstep2]
  unfold minRepair
  dsimp only
  rw [decodeParent_encodeMin]
  have hinv := fsm4_trailingC_invariant w
  have hdec := decodeCount_encodeMin k hk (fsm4.run 0 w) (trailingC w) hinv.1 hinv.2
  cases x with
  | D =>
    rw [trailingC_append_D]
  | C =>
    rw [trailingC_append_C]
    rcases fin4_eq_or (fsm4.run 0 w) with hs | hs | hs | hs <;> rw [hs] at hinv hdec ⊢
    · rfl
    · have h0 : trailingC w = 0 := hinv.1 rfl
      have hd0 : decodeCount k (encodeMin k hk 1 (trailingC w)) = 0 := hdec.2.2 rfl
      rw [hd0, h0]
      exact encodeMin_eq_of_min_eq k hk (fsm4Next 1 .C) (by dsimp only; omega)
    · have hd2 : decodeCount k (encodeMin k hk 2 (trailingC w)) = min (k - 1) (trailingC w) :=
        hdec.1 (Or.inl rfl)
      rw [hd2]
      exact encodeMin_eq_of_min_eq k hk (fsm4Next 2 .C) (by dsimp only; omega)
    · have hd3 : decodeCount k (encodeMin k hk 3 (trailingC w)) = min (k - 1) (trailingC w) :=
        hdec.1 (Or.inr rfl)
      rw [hd3]
      exact encodeMin_eq_of_min_eq k hk (fsm4Next 3 .C) (by dsimp only; omega)

/-- **Theorem B (Upper bound for `k ≥ 2`):** `minRepair k hk` realizes `protectedSpec k`
using exactly `2k + 1` states. -/
theorem minRepair_realizes (k : Nat) (hk : k ≥ 2) : Realizes (minRepair k hk) k := by
  intro w x
  unfold Mealy.lastOut
  rw [minRepair_run k hk w]
  unfold minRepair
  dsimp only
  rw [decodeParent_encodeMin]
  have hinv := fsm4_trailingC_invariant w
  have hdec := decodeCount_encodeMin k hk (fsm4.run 0 w) (trailingC w) hinv.1 hinv.2
  cases x with
  | D =>
    rw [protectedSpec_D (by omega)]
    rfl
  | C =>
    rw [protectedSpec_C]
    unfold Mealy.lastOut
    rcases fin4_eq_or (fsm4.run 0 w) with hs | hs | hs | hs <;> rw [hs] at hinv hdec ⊢
    · dsimp [fsm4, fsm4Out]; split <;> split <;> rfl
    · have h0 : trailingC w = 0 := hinv.1 rfl
      have hd0 : decodeCount k (encodeMin k hk 1 (trailingC w)) = 0 := hdec.2.2 rfl
      rw [hd0, h0]
      have hlt : ¬ (0 + 1 ≥ k) := by omega
      simp only [hlt, ↓reduceIte, fsm4]
    · have hd2 : decodeCount k (encodeMin k hk 2 (trailingC w)) = min (k - 1) (trailingC w) :=
        hdec.1 (Or.inl rfl)
      rw [hd2]
      have hiff : (min (k - 1) (trailingC w) + 1 ≥ k) ↔ (trailingC w + 1 ≥ k) := by omega
      by_cases hc : trailingC w + 1 ≥ k
      · have hc' : min (k - 1) (trailingC w) + 1 ≥ k := hiff.mpr hc
        simp only [hc, hc', ↓reduceIte]
      · have hc' : ¬ (min (k - 1) (trailingC w) + 1 ≥ k) := fun h => hc (hiff.mp h)
        simp only [hc, hc', ↓reduceIte, fsm4]
    · have hd3 : decodeCount k (encodeMin k hk 3 (trailingC w)) = min (k - 1) (trailingC w) :=
        hdec.1 (Or.inr rfl)
      rw [hd3]
      have hiff : (min (k - 1) (trailingC w) + 1 ≥ k) ↔ (trailingC w + 1 ≥ k) := by omega
      by_cases hc : trailingC w + 1 ≥ k
      · have hc' : min (k - 1) (trailingC w) + 1 ≥ k := hiff.mpr hc
        simp only [hc, hc', ↓reduceIte]
      · have hc' : ¬ (min (k - 1) (trailingC w) + 1 ≥ k) := fun h => hc (hiff.mp h)
        simp only [hc, hc', ↓reduceIte, fsm4]

/-- **Theorem B (Combined Exact State Count):** For every `k ≥ 1`, there exists a deterministic
Mealy machine of size `max(4, 2k + 1)` realizing `protectedSpec k`, and no smaller machine can. -/
theorem exact_min_states (k : Nat) (hk : k ≥ 1) :
    (∃ M : Mealy (max 4 (2 * k + 1)), Realizes M k) ∧
    (∀ n (M : Mealy n), Realizes M k → max 4 (2 * k + 1) ≤ n) := by
  refine ⟨?_, fun n M hM => min_states_lower_bound hk hM⟩
  by_cases hk1 : k = 1
  · subst hk1
    exact ⟨withOut k1Out, k1_fixed_graph_realizes⟩
  · have hk2 : k ≥ 2 := by omega
    have hmax : max 4 (2 * k + 1) = 2 * k + 1 := by omega
    rw [hmax]
    exact ⟨minRepair k hk2, minRepair_realizes k hk2⟩

/-- **Mid-match initialization obstruction:** Original state `2` merges `D` and `DC`,
whose required replies on the next `C` differ at `k = 2`. -/
theorem mid_match_state2_obstruction :
    fsm4.run 0 [.D] = 2 ∧
    fsm4.run 0 [.D, .C] = 2 ∧
    protectedSpec 2 [.D] .C = .D ∧
    protectedSpec 2 [.D, .C] .C = .C := by
  decide

end TeachingForgiveness
