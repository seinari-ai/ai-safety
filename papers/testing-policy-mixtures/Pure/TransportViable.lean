import Pure.TransportPhysical

/-! At most one quiet or singleton cylinder survives on each realized block. -/
namespace TransportGame.Pool.Clock
open Finset
open scoped Classical
noncomputable section
variable {G D : Type} [Fintype G] [Fintype D] {M H : ℕ} {P : G → D → ℝ} {p : History G D → G → ℝ}

theorem cyl_value {I : Type} (s : Finset I) (v x : I → Bool) :
    cyl s v x = if ∀ i ∈ s, x i = v i then 1 else 0 := by
  unfold cyl; split
  · rename_i e; exact prod_eq_one fun i hi => if_pos (e i hi)
  · rename_i e; push Not at e; obtain ⟨i,hi,h⟩ := e; exact prod_eq_zero hi (if_neg h)

omit [Fintype D] in
theorem cyl_mass (s : Finset (Cell D M H)) (x : Tape D M H) :
    cyl s (fun _ => false) x + ∑ i ∈ s, cyl s (singleton i) x ≤ 1 := by
  have miss (i : Cell D M H) (hi : i ∈ s) (h : x i ≠ true) : cyl s (singleton i) x = 0 := by
    rw [cyl_value]; exact if_neg fun e => h (by simpa [singleton] using e i hi)
  by_cases e : ∃ i ∈ s, x i = true
  · obtain ⟨i,hi,xi⟩ := e
    rw [sum_eq_single_of_mem i hi,cyl_value,if_neg (fun h => by simpa [xi] using h i hi),zero_add,cyl_value]
    · split <;> norm_num
    · intro j _ ne; rw [cyl_value]; exact if_neg (fun h => by simpa [singleton,xi,Ne.symm ne] using h i hi)
  · rw [sum_eq_zero (fun i hi => miss i hi fun v => e ⟨i,hi,v⟩),add_zero,cyl_value]; split <;> norm_num

inductive Viable (M : ℕ) (P : G → D → ℝ) (p : History G D → G → ℝ) (H : ℕ) (x : Tape D M H) :
    History G D → Prop where
  | nil : Viable M P p H x []
  | quiet {h} (prior : Viable M P p H x h) (zero : ∀ i ∈ block M P p H h, x i = false) :
      Viable M P p H x (none::h)
  | hit {h} (prior : Viable M P p H x h) (i : Cell D M H) (mem : i ∈ block M P p H h)
      (one : ∀ j ∈ block M P p H h, x j = singleton i j) (g : G) : Viable M P p H x (some (g,i.1)::h)

variable (hp : ∀ h, p h ∈ stdSimplex ℝ G) (hP : ∀ g, P g ∈ stdSimplex ℝ D)
variable {x : Tape D M H} {h : History G D}
include hp hP

theorem reveal_le (v : Viable M P p H x h) {f : History G D → ℝ} (n : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (bound : ∀ k, Viable M P p H x k → k.length = h.length + n → f k ≤ c) : reveal M P p H f n h x ≤ c := by
  induction n generalizing h with
  | zero => exact bound h v rfl
  | succ n ih =>
    let s := block M P p H h
    have next (o : Option (G × D)) (t : Tape D M H)
        (lift : (∀ i ∈ s, x i = t i) → Viable M P p H x (o::h)) :
        cyl s t x * reveal M P p H f n (o::h) x ≤ cyl s t x * c := by
      rw [cyl_value]; split
      · rename_i hit; simp only [one_mul]; exact ih (lift hit) (fun k l e => bound k l (by simp at e; omega))
      · simp
    simp only [reveal]
    refine le_trans (add_le_add (next none (fun _ => false) v.quiet) (sum_le_sum (g := fun i => cyl s (singleton i) x*c) ?_)) ?_
    · intro i hi
      have t := label_mem hp hP h i.1
      exact (avg_le t (g := fun _ => cyl s (singleton i) x*c) (fun g => next (some (g,i.1)) (singleton i) (fun e => v.hit i hi e g))).trans_eq (avg_const t _)
    · rw [← sum_mul,← add_mul]; exact mul_le_of_le_one_left hc (cyl_mass s x)

section
variable (M)

theorem cursor_le (hl : h.length ≤ H) (a : D) : cursor M P p h a ≤ M*H := by
  apply Nat.floor_le_of_le; push_cast
  exact (level_bounds M hp hP h a).2.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hl) (by positivity))

theorem cursor_mono (h : History G D) (o : Option (G × D)) (a : D) :
    cursor M P p h a ≤ cursor M P p (o::h) a := by
  rw [(tick_spec M hp hP h o a).1]; omega
end

omit hp hP
open Crossing
private theorem flat {n j k : ℕ} (y : Fin n → Bool) (jk : j ≤ k) (kn : k ≤ n)
    (e : ∀ i : Fin n, j ≤ i.val → i.val < k → y i = false) : prior y k = prior y j := by
  induction k, jk using Nat.le_induction with
  | base => rfl
  | succ k jk ih =>
    rw [Compensated.step_prior y (by omega : k < n),e _ jk (by simp),ih (by omega) (fun i a b => e i a (by omega))]; simp

private theorem once {n j k : ℕ} (y : Fin n → Bool) (i : Fin n) (ji : j ≤ i.val) (ik : i.val < k) (kn : k ≤ n)
    (e : ∀ z : Fin n, j ≤ z.val → z.val < k → y z = decide (z = i)) : prior y k = prior y j + 1 := by
  rw [flat y (j:=i.val+1) ik kn (fun z a b => by rw [e _ (by omega) b]; simp [show z ≠ i by omega]),
    Compensated.step_prior y i.isLt,flat y ji i.isLt.le (fun z a b => by rw [e _ a (by omega)]; simp [show z ≠ i by omega])]
  simp [e i ji ik]

include hp hP in
theorem Viable.seen_eq (v : Viable M P p H x h) (hl : h.length ≤ H) (a : D) :
    Physical.seen h a = prior (fun j => x (a,j)) (cursor M P p h a) := by
  induction v with
  | nil =>
    have z {n : ℕ} (u : Fin n → Bool) : prior u 0 = 0 := by cases n <;> simp [prior]
    simp [Physical.seen,cursor,level,exposure,z]
  | @quiet h v zero ih =>
    rw [Physical.seen,ih (by simp at hl; omega)]
    exact (flat _ (cursor_mono M hp hP h none a) (cursor_le M hp hP hl a)
      (fun z j k => zero (a,z) (mem_filter.mpr ⟨mem_univ _,j,k⟩))).symm
  | @hit h v i mem one g ih =>
    rw [Physical.seen,ih (by simp at hl; omega)]
    have eq := (tick_spec M hp hP h (some (g,i.1)) a).1.trans (tick_spec M hp hP h none a).1.symm
    rw [eq]
    have kn := cursor_le M hp hP (h:=none::h) hl a
    by_cases e : a = i.1
    · subst a; rw [if_pos rfl]
      have b := (mem_filter.mp mem).2
      symm; apply once _ i.2 b.1 b.2 kn; intro z j k
      rw [one (i.1,z) (mem_filter.mpr ⟨mem_univ _,j,k⟩)]; simp [singleton,Prod.ext_iff]
    · rw [if_neg e,add_zero]; symm
      apply flat _ (cursor_mono M hp hP h none a) kn; intro z j k
      rw [one (a,z) (mem_filter.mpr ⟨mem_univ _,j,k⟩)]; simp [singleton,Prod.ext_iff,e]

#print axioms reveal_le
#print axioms Viable.seen_eq
end
end TransportGame.Pool.Clock
