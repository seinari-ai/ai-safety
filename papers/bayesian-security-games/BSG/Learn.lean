module

public import BSG.LearnSpec

/-! Learn a menu by binary refinement. After a failed query, offer every power-of-two
increment of each reported probe, clipped to the grid. For a witness in a marked gap,
the largest increment that fits removes at least one bit of its distance to the menu.
The learner never needs the witnesses themselves. -/

@[expose] public section

namespace BSG

open Groundwork

private def offers (N : ℕ) (probes : List ℕ) : Menu :=
  probes.flatMap fun z => (List.range N.size).map fun i => min N (z + 2 ^ min i N.size)

private def refineMenu (N K : ℕ) (q : Menu → Bool × List ℕ) (M : Menu) (_ : Unit) : Menu :=
  bif (q M).1 then M else offers N ((q M).2.take K) ++ M

private theorem offers_range (N : ℕ) (probes : List ℕ) : InMenuRange N (offers N probes) := by
  intro y hy
  obtain ⟨_, _, h⟩ := List.mem_flatMap.mp hy
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  exact min_le_left _ _

/-- Minimum bit distance to a menu point at or below `w`, starting with the grid size. -/
private def rank (N w : ℕ) : Menu → ℕ
  | [] => N.size
  | y :: ys => if y ≤ w then min (w - y).size (rank N w ys) else rank N w ys

private theorem rank_append (N w : ℕ) (A M : Menu) : rank N w (A ++ M) ≤ rank N w M := by
  induction A with
  | nil => exact le_rfl
  | cons y ys ih =>
    rw [List.cons_append, rank]
    split
    · exact (min_le_right _ _).trans ih
    · exact ih

private theorem rank_mem {N w y : ℕ} {M : Menu} (hy : y ∈ M) (hle : y ≤ w) :
    rank N w M ≤ (w - y).size := by
  induction M with
  | nil => simp at hy
  | cons x xs ih =>
    rcases List.mem_cons.mp hy with rfl | h
    · rw [rank, ite_eq_left hle]; exact min_le_left _ _
    · rw [rank]
      split
      · exact (min_le_right _ _).trans (ih h)
      · exact ih h

private theorem rank_gap {N w z : ℕ} {M : Menu} (hw : w ≤ N) (hg : Gap M z w) :
    (w - z).size ≤ rank N w M := by
  induction M with
  | nil => exact Nat.size_le_size (by omega : w - z ≤ N)
  | cons y ys ih =>
    have h := ih ⟨hg.1, fun a ha => hg.2 a (List.mem_cons_of_mem _ ha)⟩
    rw [rank]
    split
    · have := hg.2 y List.mem_cons_self
      exact le_min (Nat.size_le_size (by omega)) h
    · exact h

private theorem rank_drop {N w z : ℕ} {M probes : Menu} (hw : w ≤ N) (hz : z ∈ probes)
    (hg : Gap M z w) : rank N w (offers N probes ++ M) < rank N w M := by
  let i := (w - z).size - 1
  have hp : 0 < (w - z).size := Nat.size_pos.mpr (Nat.sub_pos_of_lt hg.1)
  have hi : i + 1 = (w - z).size := by unfold i; omega
  have hiN : i < N.size := by
    have := Nat.size_le_size (by omega : w - z ≤ N); omega
  have lo : 2 ^ i ≤ w - z := Nat.lt_size.mp (by omega)
  have up := Nat.lt_size_self (w - z)
  rw [← hi, pow_succ] at up
  have hm : z + 2 ^ i ∈ offers N probes := by
    refine List.mem_flatMap.mpr ⟨z, hz, List.mem_map.mpr ⟨i, List.mem_range.mpr hiN, ?_⟩⟩
    rw [min_eq_left hiN.le, min_eq_right (by omega)]
  have h := rank_mem (N := N) (List.mem_append_left M hm) (show z + 2 ^ i ≤ w by omega)
  have h' : (w - (z + 2 ^ i)).size ≤ i := Nat.size_le.mpr (by omega)
  have := rank_gap hw hg
  omega

private def potential (N : ℕ) (M W : Menu) : ℕ := (W.map fun w => rank N w M).sum

private theorem potential_empty (N : ℕ) (W : Menu) : potential N [] W = W.length * N.size := by
  induction W with
  | nil => simp [potential]
  | cons w ws ih =>
    change rank N w [] + potential N [] ws = _
    rw [rank, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem potential_drop {N : ℕ} {M probes W : Menu}
    (hit : ∃ w ∈ W, w ≤ N ∧ ∃ z ∈ probes, Gap M z w) :
    potential N (offers N probes ++ M) W < potential N M W := by
  have mono (T : Menu) : potential N (offers N probes ++ M) T ≤ potential N M T := by
    induction T with
    | nil => exact le_rfl
    | cons w ws ih => exact Nat.add_le_add (rank_append N w _ _) ih
  obtain ⟨w, hw, hN, z, hz, hg⟩ := hit
  induction W with
  | nil => simp at hw
  | cons y ys ih =>
    rcases List.mem_cons.mp hw with rfl | h
    · exact Nat.add_lt_add_of_lt_of_le (rank_drop hN hz hg) (mono ys)
    · exact Nat.add_lt_add_of_le_of_lt (rank_append N y _ _) (ih h)

private theorem learns {N K : ℕ} {q : Menu → Bool × List ℕ} (hq : Learnable N K q) :
    let M := (List.replicate (K * N.size) ()).foldl (refineMenu N K q) []
    InMenuRange N M ∧ (q M).1 = true := by
  obtain ⟨W, hW, fail⟩ := hq
  suffices run : ∀ (l : List Unit) (M : Menu), InMenuRange N M → (potential N M W ≤ l.length ∨ (q M).1 = true) →
      InMenuRange N (l.foldl (refineMenu N K q) M) ∧ (q (l.foldl (refineMenu N K q) M)).1 = true by
    exact run _ [] (by simp [InMenuRange]) (by
      left; rw [potential_empty, List.length_replicate]; exact Nat.mul_le_mul_right _ hW)
  intro l
  induction l with
  | nil =>
    intro M hM hb
    refine ⟨hM, ?_⟩
    cases h : (q M).1 with
    | true => exact h
    | false =>
      have := potential_drop (fail M hM h).2
      simp only [List.length_nil, h, Bool.false_eq_true, or_false] at hb
      omega
  | cons e l ih =>
    intro M hM hb
    rw [List.foldl_cons]
    apply ih
    · simp only [refineMenu]
      cases (q M).1 with
      | true => exact hM
      | false =>
        intro y hy
        exact (List.mem_append.mp hy).elim (offers_range N _ y) (hM y)
    · rw [List.length_cons] at hb
      cases h : (q M).1 with
      | false =>
        obtain ⟨hlen, hit⟩ := fail M hM h
        simp only [refineMenu, h, Bool.cond_false, List.take_of_length_le hlen]
        left
        simp only [h, Bool.false_eq_true, or_false] at hb
        have := potential_drop hit
        omega
      | true =>
        simp only [refineMenu, h, Bool.cond_true]
        exact Or.inr trivial

private theorem offers_length (N : ℕ) (probes : Menu) :
    (offers N probes).length = probes.length * N.size := by
  induction probes with
  | nil => simp [offers]
  | cons z zs ih =>
    unfold offers at *
    rw [List.flatMap_cons, List.length_append, ih, List.length_map, List.length_range,
      List.length_cons, Nat.succ_mul, Nat.add_comm]

private theorem append_bound {N : ℕ} {A : Menu} (ha : InMenuRange N A) (M : Menu) :
    len (A ++ M) ≤ len M + A.length * (len N + 2) := by
  induction A with
  | nil => simp
  | cons y ys ih =>
    have := ih (fun x hx => ha x (List.mem_cons_of_mem _ hx))
    have := len_nat_mono (ha y List.mem_cons_self)
    rw [List.cons_append, len_cons, List.length_cons, Nat.succ_mul]
    omega

/-- Truncation and clipping bound growth even for queries violating `Learnable`. -/
private theorem refine_bound (N K : ℕ) (q : Menu → Bool × List ℕ) (M : Menu) (e : Unit) :
    len (refineMenu N K q M e) ≤ len M + K * N.size * (len N + 2) := by
  unfold refineMenu
  cases (q M).1 with
  | true => exact Nat.le_add_right _ _
  | false =>
    refine (append_bound (offers_range N ((q M).2.take K)) M).trans ?_
    rw [offers_length]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (List.length_take_le _ _))) _

variable {α : Type} [Enc α] {N : α → ℕ}

private theorem unary_size (hN : PolyT N) : Unary fun x => (N x).size := by
  simpa only [Nat.size_eq_bits_len] using Unary.of_length hN.bits

private theorem offers_poly {P : α → Menu} (hN : PolyT N) (hP : PolyT P) :
    PolyT fun x => offers (N x) (P x) := by
  unfold offers
  apply PolyT.flatMap _ hP
  apply PolyT.map _ (PolyT.range ((unary_size hN).comp PolyT.id'.fst))
  apply PolyT.min' (by fun_prop)
  apply PolyT.add (by fun_prop)
  exact PolyT.two_pow (((unary_size hN).comp (PolyT.id'.fst.fst)).of_le
    (by fun_prop) (fun _ => min_le_right _ _))

/-- Each of the at most `K` witnesses can account for at most `Nat.size N` failures. -/
theorem exists_learner : Learner := by
  intro α inst N K q hN hK hq
  let step := fun x => refineMenu (N x) (K x) (fun M => q (x, M))
  have hstep : PolyT fun p : α × Menu × Unit => step p.1 p.2.1 p.2.2 := by
    have hk := hK.poly
    unfold step refineMenu
    exact PolyT.cond' (by fun_prop) (by fun_prop)
      (PolyT.append (offers_poly (by fun_prop) (by fun_prop)) (by fun_prop))
  have fuel : PolyT fun x => List.replicate (K x * (N x).size) () := hK.mul (unary_size hN)
  obtain ⟨t, ht, _, ht'⟩ := fuel.len_bound
  obtain ⟨s, hs, _, hs'⟩ := hN.len_bound
  refine ⟨_, PolyT.foldl_add (a := fun _ => ([] : Menu)) (g := step) fuel (PolyT.const []) hstep
    ⟨_, ht.mul (hs.add (PB.const 2)), ?_⟩, fun x h => learns h⟩
  intro x M e _
  have h := (length_le_len _).trans (ht' x)
  rw [List.length_replicate] at h
  exact (refine_bound _ _ _ M e).trans
    (Nat.add_le_add_left (Nat.mul_le_mul h (Nat.add_le_add_right (hs' x) 2)) _)

end BSG
