module

public import BSG.RecoverAlg
public import BSG.RecoverPolyLoop

/-! Machine size of the scaled adjugate recurrence. A dot product costs the width of
one product plus at most one extra digit per summand. Thus each step adds a bounded
number of digits to the largest entry, even if the input matrix is ragged. -/

@[expose] public section
namespace BSG.Correction
open Groundwork

private theorem len_list_le {α : Type} [Enc α] {b : ℕ} {l : List α}
    (h : ∀ a ∈ l, len a ≤ b) : len l ≤ l.length * (b + 2) + 2 := by
  induction l with
  | nil => simp [len_nil]
  | cons a l ih =>
    have := h a List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [len_cons, List.length_cons, Nat.succ_mul]; omega

private theorem len_sum_le {b : ℕ} {l : List ℤ} (hb : 5 ≤ b)
    (h : ∀ a ∈ l, len a ≤ b) : len l.sum ≤ b + 3 * l.length := by
  induction l with
  | nil => simpa [show len (0 : ℤ) = 5 by rfl] using hb
  | cons a l ih =>
    have := h a List.mem_cons_self
    have := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    rw [List.sum_cons, List.length_cons]
    have := len_addZ_le a l.sum
    omega

private theorem len_dot {b n : ℕ} {f : ℕ → ℤ} (hb : 5 ≤ b) (h : ∀ i, len (f i) ≤ b) :
    len ((List.range n).map f).sum ≤ b + 3 * n := by
  have h' : ∀ z ∈ (List.range n).map f, len z ≤ b := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact h i
  simpa only [List.length_map, List.length_range] using len_sum_le hb h'

private theorem len_atZ {A : Mat} {b : ℕ} (hb : 5 ≤ b)
    (h : ∀ r ∈ A, ∀ z ∈ r, len z ≤ b) (i j : ℕ) : len (atZ A i j) ≤ b := by
  unfold atZ
  cases hr : A[i]? with
  | none => simp [show len (0 : ℤ) = 5 by rfl, hb]
  | some r =>
    simp only [Option.getD_some]
    cases hz : r[j]? with
    | none => exact hb
    | some z => exact h r (List.mem_iff_getElem?.mpr ⟨i, hr⟩) z (List.mem_iff_getElem?.mpr ⟨j, hz⟩)

private theorem len_atZ_any (A : Mat) (i j : ℕ) : len (atZ A i j) ≤ len A + 5 := by
  refine len_atZ (by omega) (fun r hr _ hz => ?_) i j
  exact ((len_le_of_mem hz).trans (len_le_of_mem hr)).trans (Nat.le_add_right _ _)

private def Sized (n b : ℕ) (A : Mat) : Prop :=
  A.length = n ∧ ∀ r ∈ A, r.length = n ∧ ∀ z ∈ r, len z ≤ b

private theorem sized_tab {n b : ℕ} {f : ℕ → ℕ → ℤ} (h : ∀ i j, len (f i j) ≤ b) :
    Sized n b (tab n n f) := by
  refine ⟨by simp [tab], fun r hr => ?_⟩
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  refine ⟨by simp, fun z hz => ?_⟩
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hz
  exact h i j

private theorem Sized.entry {n b : ℕ} {A : Mat} (h : Sized n b A) (hb : 5 ≤ b) (i j : ℕ) :
    len (atZ A i j) ≤ b := len_atZ hb (fun r hr => (h.2 r hr).2) i j

private theorem Sized.total {n b : ℕ} {A : Mat} (h : Sized n b A) :
    len A ≤ n * (n * (b + 2) + 4) + 2 := by
  have hr (r : List ℤ) (hr : r ∈ A) : len r ≤ n * (b + 2) + 2 := by
    simpa only [(h.2 r hr).1] using len_list_le (h.2 r hr).2
  simpa only [h.1] using len_list_le hr

private theorem Sized.mul {n b : ℕ} {B : Mat} (h : Sized n b B) (hb : 5 ≤ b) (C : Mat) :
    Sized n (len C + 5 + b + 3 * n) (mul n C B) := by
  refine sized_tab fun i j => len_dot (by omega) fun l => ?_
  exact (len_mulZ_le _ _).trans (Nat.add_le_add (len_atZ_any C i l) (h.entry hb l j))

private theorem len_subZ (a b : ℤ) : len (a - b) ≤ max (len a) (len b) + 3 := by
  rw [sub_eq_add_neg]
  simpa only [len_int, Int.natAbs_neg] using len_addZ_le a (-b)

private theorem sized_adj (n : ℕ) (C : Mat) (J j : ℕ) (hj : j ≤ J) :
    Sized n (8 + j * (len C + 6*n + 3*J + 16)) (adj n C j) := by
  induction j with
  | zero =>
    rw [adj, zero_mul, add_zero]
    apply sized_tab
    intro i l; split <;> decide
  | succ j ih =>
    have hT := (ih (by omega)).mul (by omega) C
    have he := hT.entry (by omega)
    have ht := len_dot (n := n) (f := fun i => atZ (mul n C (adj n C j)) i i)
      (by omega) (fun i => he i i)
    change len (tr n (mul n C (adj n C j))) ≤ _ at ht
    have hj' : len ((j : ℤ) + 1) ≤ 3 * J + 5 := by
      rw [← Int.natCast_succ, len_int, Int.natAbs_natCast]
      have : Nat.size j.succ ≤ j.succ := Nat.size_le.mpr Nat.lt_two_pow_self
      omega
    rw [adj, Nat.succ_mul]
    refine sized_tab fun i l => (len_subZ _ _).trans ?_
    have hp := (len_mulZ_le _ _).trans (Nat.add_le_add hj' (he i l))
    have hz : len (0 : ℤ) = 5 := rfl
    split <;> omega

variable {α : Type} [Enc α] {n j : α → ℕ} {C B : α → Mat}

@[fun_prop] theorem poly_atZ {i : α → ℕ} (hC : PolyT C) (hi : PolyT i) (hj : PolyT j) :
    PolyT fun x => atZ (C x) (i x) (j x) := by unfold atZ; fun_prop

theorem poly_tab {m : α → ℕ} {f : α → ℕ → ℕ → ℤ} (hn : Unary n) (hm : Unary m)
    (hf : PolyT fun p : (α × ℕ) × ℕ => f p.1.1 p.1.2 p.2) :
    PolyT fun x => tab (n x) (m x) (f x) := by
  exact PolyT.map (f := fun x i => (List.range (m x)).map (f x i))
    (PolyT.map (f := fun p : α × ℕ => f p.1 p.2)
      (l := fun p => List.range (m p.1)) hf (PolyT.range (hm.comp PolyT.id'.fst)))
    (PolyT.range hn)

theorem poly_dot {f : α → ℕ → ℤ} (hn : Unary n)
    (hf : PolyT fun p : α × ℕ => f p.1 p.2) :
    PolyT fun x => ((List.range (n x)).map (f x)).sum :=
  PolyT.sumZ (PolyT.map (f := f) hf (PolyT.range hn))

theorem poly_mul (hn : Unary n) (hC : PolyT C) (hB : PolyT B) :
    PolyT fun x => mul (n x) (C x) (B x) := by
  unfold mul
  refine poly_tab hn hn ?_
  refine poly_dot (hn.comp PolyT.id'.fst.fst) ?_
  exact PolyT.mulZ
    (poly_atZ (hC.comp PolyT.id'.fst.fst.fst) PolyT.id'.fst.fst.snd PolyT.id'.snd)
    (poly_atZ (hB.comp PolyT.id'.fst.fst.fst) PolyT.id'.snd PolyT.id'.fst.snd)

theorem poly_tr (hn : Unary n) (hC : PolyT C) :
    PolyT fun x => tr (n x) (C x) := by
  have hr := PolyT.range hn
  unfold tr
  fun_prop

theorem poly_step (hn : Unary n) (hC : PolyT C) (hj : PolyT j) (hB : PolyT B) :
    PolyT fun x => step (n x) (C x) (j x) (B x) := by
  have hT := poly_mul hn hC hB
  have ht := poly_tr hn hT
  unfold step
  refine poly_tab hn hn ?_
  exact PolyT.subZ (PolyT.ite' (PolyT.decide_eq PolyT.id'.fst.snd PolyT.id'.snd)
    (ht.comp PolyT.id'.fst.fst) (PolyT.const 0))
    (PolyT.mulZ ((hj.comp PolyT.id'.fst.fst).natCast.addZ (PolyT.const 1))
      (poly_atZ (hT.comp PolyT.id'.fst.fst) PolyT.id'.fst.snd PolyT.id'.snd))

theorem poly_adj (hn : Unary n) (hC : PolyT C) (hj : Unary j) :
    PolyT fun x => adj (n x) (C x) (j x) := by
  have hc := ((hC.unary_len.add ((Unary.const 6).mul hn)).add ((Unary.const 3).mul hj)).add
    (Unary.const 16)
  have hd := (Unary.const 8).add (hj.mul hc)
  have hb := (hn.mul ((hn.mul (hd.add (Unary.const 2))).add (Unary.const 4))).add (Unary.const 2)
  refine PolyT.boundedRec (f := fun x i => adj (n x) (C x) i)
    (g := fun x B i => step (n x) (C x) i B) hj ?_ ?_ (fun x i => by rw [adj]) hb ?_
  · simp only [adj]
    refine poly_tab hn hn ?_
    exact PolyT.ite' (PolyT.decide_eq PolyT.id'.fst.snd PolyT.id'.snd)
      (PolyT.const 1) (PolyT.const 0)
  · exact poly_step (hn.comp PolyT.id'.fst) (hC.comp PolyT.id'.fst) PolyT.id'.snd.snd PolyT.id'.snd.fst
  · intro x i hi
    apply (sized_adj _ _ (j x) i hi).total.trans
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ hi) _) _)) _)) _

end BSG.Correction
