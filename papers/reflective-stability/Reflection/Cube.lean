import Mathlib.Data.ZMod.Basic
import Mathlib.Data.List.Perm.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
A cubical intermediate-value lemma. A vertex has one binary label per direction.
Corresponding opposite faces carry opposite labels. Some unit cell sees both labels
in *each* direction. The proof works on finite slices of an arbitrary product.

Over F₂ an unoriented coboundary squares to zero. Starting at the constant 1,
replace the cocycle a by d(label · a) once for each direction. Its integral stays 1
by telescoping. Its support is contained in the cells cut by all labels used so far.
-/

noncomputable section
namespace Reflection.Grid
open Finset
variable {ι : Type*} [DecidableEq ι]

abbrev Point (ι : Type*) := ι → ℕ
private abbrev F := ZMod 2
private abbrev Cochain (ι : Type*) := Finset ι → Point ι → F

private def axis (i : ι) (k : ℕ) : Point ι := Pi.single i k

@[simp] private lemma axis_apply (i : ι) (k : ℕ) (j : ι) :
    axis i k j = if j = i then k else 0 := Pi.single_apply _ _ _

private def d (a : Cochain ι) : Cochain ι := fun s x =>
  ∑ i ∈ s, (a (s.erase i) (x + axis i 1) - a (s.erase i) x)

private lemma closed (a : Cochain ι) (s : Finset ι) (x : Point ι) : d (d a) s x = 0 := by
  simp only [d, ← sum_sub_distrib]
  rw [sum_sigma' (σ := fun _ : ι => ι)]
  refine sum_involution (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨i, j⟩ _
    dsimp only
    rw [erase_right_comm (a := j) (b := i), add_right_comm x (axis j 1) (axis i 1)]
    rw [sub_sub_sub_comm, ZModModule.add_self]
  · rintro ⟨i, j⟩ h _ he
    exact (mem_erase.mp (mem_sigma.mp h).2).1 (congrArg Sigma.fst he)
  · rintro ⟨i, j⟩ h
    obtain ⟨hi, hj⟩ := mem_sigma.mp h
    exact mem_sigma.mpr ⟨(mem_erase.mp hj).2, mem_erase.mpr ⟨(mem_erase.mp hj).1.symm, hi⟩⟩
  · intros; rfl

/-! Summation over a translated n-by-⋯-by-n grid. -/
private def along (n : ℕ) (i : ι) (f : Point ι → F) (x : Point ι) : F :=
  ∑ k ∈ range n, f (x + axis i k)

private instance (n : ℕ) : LeftCommutative (along (ι := ι) n) where
  left_comm i j f := by
    funext x
    simp only [along]
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [add_right_comm]

private def total (n : ℕ) (s : Finset ι) (f : Point ι → F) : Point ι → F :=
  s.toList.foldr (along n) f

@[simp] private lemma total_empty (n : ℕ) (f : Point ι → F) : total n ∅ f = f := by
  simp [total]

private lemma total_insert (n : ℕ) {i : ι} {s : Finset ι} (hi : i ∉ s) (f : Point ι → F) :
    total n (insert i s) f = along n i (total n s f) :=
  (toList_insert hi).foldr_eq (f := along n) f

private lemma total_sub (n : ℕ) (s : Finset ι) (f g : Point ι → F) (x : Point ι) :
    total n s (fun y => f y - g y) x = total n s f x - total n s g x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih => simp only [total_insert n hi, along, ih, sum_sub_distrib]

private lemma total_shift (n : ℕ) (s : Finset ι) (f : Point ι → F) (u x : Point ι) :
    total n s (fun y => f (y + u)) x = total n s f (x + u) := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih =>
    simp only [total_insert n hi, along, ih]
    exact sum_congr rfl fun k _ => by rw [add_right_comm]

private lemma total_sum (n : ℕ) (s t : Finset ι) (f : ι → Point ι → F) (x : Point ι) :
    total n s (fun y => ∑ i ∈ t, f i y) x = ∑ i ∈ t, total n s (f i) x := by
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | @insert i s hi ih => simp only [total_insert n hi, along, ih]; rw [sum_comm]

private lemma stokes (n : ℕ) (s : Finset ι) (a : Cochain ι) (x : Point ι) :
    total n s (d a s) x = ∑ i ∈ s,
      (total n (s.erase i) (a (s.erase i)) (x + axis i n) -
       total n (s.erase i) (a (s.erase i)) x) := by
  unfold d
  rw [total_sum n s s (fun i y => a (s.erase i) (y + axis i 1) - a (s.erase i) y)]
  refine sum_congr rfl fun i hi => ?_
  have he : total n s = along n i ∘ total n (s.erase i) := by
    funext f
    simpa only [insert_erase hi, Function.comp_apply] using total_insert n (notMem_erase i s) f
  rw [he]
  simp only [Function.comp_apply, along, total_sub, total_shift]
  have hadd (k : ℕ) : x + axis i k + axis i 1 = x + axis i (k + 1) := by
    simp only [axis, Pi.single_add, add_assoc]
  simp only [hadd]
  simpa only [axis, Pi.single_zero, add_zero] using
    sum_range_sub (fun k => total n (s.erase i) (a (s.erase i)) (x + axis i k)) n

/-- Corners of the closed unit cell based at x, varying the coordinates in s. -/
def Corner (s : Finset ι) (x y : Point ι) : Prop :=
  ∀ j, x j ≤ y j ∧ y j ≤ x j + if j ∈ s then 1 else 0

private lemma base (s : Finset ι) (x : Point ι) : Corner s x x := by
  intro j; exact ⟨le_rfl, Nat.le_add_right _ _⟩

private lemma face {s : Finset ι} {x y : Point ι} {i : ι} (hi : i ∈ s)
    {k : ℕ} (hk : k ≤ 1) (h : Corner (s.erase i) (x + axis i k) y) : Corner s x y := by
  intro j
  have hj := h j
  by_cases e : j = i
  · subst j; simp [hi] at hj ⊢; omega
  · simpa [e] using hj

private lemma locate {n : ℕ} {s : Finset ι} {x : Point ι} {f : Point ι → F}
    (h : total n s f x ≠ 0) : ∃ y, f y ≠ 0 ∧
      ∀ j, if j ∈ s then x j ≤ y j ∧ y j < x j + n else y j = x j := by
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨x, by simpa using h, by simp⟩
  | @insert i s hi ih =>
    rw [total_insert n hi, along] at h
    obtain ⟨k, hk, h⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨y, hy, b⟩ := ih h
    refine ⟨y, hy, fun j => ?_⟩
    have bj := b j
    by_cases e : j = i
    · subst j; have := mem_range.mp hk; simp [hi] at bj ⊢; omega
    · simpa [e] using bj

private lemma face_total {n : ℕ} {s : Finset ι} {i : ι} (hi : i ∉ s)
    (x : Point ι) (f g : Point ι → F) (h : ∀ y, y i = x i → f y = g y) :
    total n s f x = total n s g x := by
  rw [← sub_eq_zero, ← total_sub]
  by_contra hn
  obtain ⟨y, hy, hb⟩ := locate hn
  exact hy (sub_eq_zero.mpr (h y (by simpa [hi] using hb i)))

private lemma total_zero (n : ℕ) (s : Finset ι) (x : Point ι) :
    total n s (fun _ => 0) x = 0 := by
  by_contra hn
  obtain ⟨_, h, _⟩ := locate hn
  exact h rfl

private def Cut (l : Point ι → F) (s : Finset ι) (x : Point ι) : Prop :=
  ∃ y z, Corner s x y ∧ Corner s x z ∧ l y ≠ l z

private lemma extend {a : Cochain ι} {s : Finset ι} {x : Point ι} (l : Point ι → F)
    (hc : d a s x = 0) (h : d (fun t y => l y * a t y) s x ≠ 0) : Cut l s x := by
  by_contra hn
  apply h
  rw [← mul_zero (l x), ← hc]
  unfold d
  rw [mul_sum]
  refine sum_congr rfl fun i hi => ?_
  have he : l (x + axis i 1) = l x := by
    by_contra hne
    exact hn ⟨_, _, face hi le_rfl (base _ _), base _ _, hne⟩
  simp only [he, mul_sub]

private lemma inherit_cut {a : Cochain ι} {s : Finset ι} {x : Point ι}
    {l b : Point ι → F} (hc : ∀ t y, a t y ≠ 0 → Cut b t y)
    (h : d (fun t y => l y * a t y) s x ≠ 0) : Cut b s x := by
  obtain ⟨i, hi, hn⟩ := exists_ne_zero_of_sum_ne_zero h
  have aux (k : ℕ) (hk : k ≤ 1) (ha : a (s.erase i) (x + axis i k) ≠ 0) : Cut b s x := by
    obtain ⟨y, z, hy, hz, ne⟩ := hc _ _ ha
    exact ⟨y, z, face hi hk hy, face hi hk hz, ne⟩
  by_cases ht : a (s.erase i) (x + axis i 1) = 0
  · apply aux 0 (by decide)
    simp only [axis, Pi.single_zero, add_zero]
    intro hb
    exact hn (by simp [ht, hb])
  · exact aux 1 le_rfl ht

private lemma degree (n : ℕ) (l : ι → Point ι → F) (s : Finset ι)
    (lo : ∀ i ∈ s, ∀ x, x i = 0 → l i x = 0)
    (hi : ∀ i ∈ s, ∀ x, x i = n → l i x = 1) :
    ∃ a : Cochain ι, (∀ t x, d a t x = 0) ∧
      (∀ t x, a t x ≠ 0 → ∀ i ∈ s, Cut (l i) t x) ∧
      ∀ x, (∀ i ∈ s, x i = 0) → total n s (a s) x = 1 := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 1, by simp [d], by simp, by simp⟩
  | @insert i s his ih =>
    obtain ⟨a, hc, ha, hv⟩ := ih (fun j hj => lo j (mem_insert_of_mem hj))
      (fun j hj => hi j (mem_insert_of_mem hj))
    let b : Cochain ι := fun t y => l i y * a t y
    refine ⟨d b, closed _, ?_, ?_⟩
    · intro t x hx j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact extend _ (hc t x) hx
      · exact inherit_cut (a := a) (l := l i) (fun u y hy => ha u y hy j hj) hx
    intro x hx
    rw [stokes, sum_eq_single_of_mem i (mem_insert_self i s)]
    · rw [erase_insert his]
      have xi := hx i (mem_insert_self i s)
      rw [face_total his (x + axis i n) (b s) (a s) (by
            intro y hy
            have hy' : y i = n := by simpa [xi] using hy
            simp [b, hi i (mem_insert_self i s) y hy']),
          face_total his x (b s) (fun _ => 0) (by
            intro y hy; simp [b, lo i (mem_insert_self i s) y (hy.trans xi)]),
          total_zero, sub_zero]
      exact hv _ fun j hj => by
        have ne : j ≠ i := by rintro rfl; contradiction
        simp [ne, hx j (mem_insert_of_mem hj)]
    · intro j hj hji
      have hj' := (mem_insert.mp hj).resolve_left hji
      let t := (insert i s).erase j
      have vanish (y : Point ι) (hy : y j = 0 ∨ y j = n) : total n t (b t) y = 0 := by
        by_contra hn
        obtain ⟨z, hz, bound⟩ := locate hn
        have ez : z j = y j := by simpa [t] using bound j
        have hne : a t z ≠ 0 := by intro he; exact hz (by simp [b, he])
        obtain ⟨u, v, hu, hv, ne⟩ := ha t z hne j hj'
        have eq (w) (hw : Corner t z w) : w j = y j := by
          have hwj := hw j; simp [t, ez] at hwj; omega
        apply ne
        rcases hy with hy | hy
        · rw [lo j hj u ((eq u hu).trans hy), lo j hj v ((eq v hv).trans hy)]
        · rw [hi j hj u ((eq u hu).trans hy), hi j hj v ((eq v hv).trans hy)]
      exact sub_eq_zero.mpr ((vanish _ (.inr (by simp [hx j hj]))).trans
        (vanish x (.inl (hx j hj))).symm)

/-- Cubical crossing, simultaneously in any finite family of coordinates. -/
theorem crossing (n : ℕ) (s : Finset ι) (l : ι → Point ι → Bool)
    (lo : ∀ i ∈ s, ∀ x, x i = 0 → l i x = false)
    (hi : ∀ i ∈ s, ∀ x, x i = n → l i x = true) :
    ∃ x : Point ι, (∀ j, if j ∈ s then x j < n else x j = 0) ∧
      ∀ i ∈ s, ∀ b : Bool, ∃ y, Corner s x y ∧ l i y = b := by
  obtain ⟨a, _, ha, hv⟩ := degree n (fun i y => if l i y then 1 else 0) s
    (fun i hi x hx => by simp [lo i hi x hx]) (fun i hs x hx => by simp [hi i hs x hx])
  obtain ⟨x, hx, bound⟩ := locate ((hv 0 (by simp)).trans_ne one_ne_zero)
  refine ⟨x, fun j => by simpa using bound j, ?_⟩
  intro i his b
  obtain ⟨y, z, hy, hz, ne⟩ := ha _ _ hx i his
  by_cases he : l i y = b
  · exact ⟨y, hy, he⟩
  · refine ⟨z, hz, ?_⟩
    cases ey : l i y <;> cases ez : l i z <;> cases b <;> simp_all

end Reflection.Grid
