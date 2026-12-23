import Approx.Place

/-! # Mixed differences under two disjoint batches of transpositions -/

noncomputable section
open Finset
open scoped Classical
namespace ConvexReports.Approx.Arrange
open Ball

variable {X A B : Type*} [Fintype X] [Fintype A] [Fintype B]
    {U : Mat X} {D : ℝ}

omit [Fintype A] in
theorem extend (e f : A ↪ X) : ∃ p : Equiv.Perm X, ∀ i, p (e i) = f i := by
  let a := Equiv.ofInjective e e.injective
  let b := Equiv.ofInjective f f.injective
  let g := a.symm.trans b
  refine ⟨g.extendSubtype,fun i => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem g _ (Set.mem_range_self i)]
  change (g (a i)).val = _
  rw [show g (a i) = b i from congrArg b (a.symm_apply_apply i)]; rfl

omit [Fintype A] in
theorem arrange (e : A ↪ X) (f : A ↪ Fin (Fintype.card X)) : ∃ b : Place X, ∀ i, b (e i) = f i := by
  let j := Fintype.equivFin X
  obtain ⟨p,hp⟩ := extend e (f.trans j.symm.toEmbedding)
  exact ⟨p.trans j,fun i => by rw [Equiv.trans_apply,hp]; exact j.apply_symm_apply _⟩

theorem localize (f : X → ℝ) (a : A ↪ X) (h : ∀ i, i ∉ Set.range a → f i = 0) :
    ∑ i, f i = ∑ j, f (a j) := by
  rw [← sum_map]
  exact (sum_subset (subset_univ _) fun i _ hi => h i (by simpa using hi)).symm

theorem support (a : A ↪ X) (b : B ↪ X) (hx : ∀ i j, a i ≠ b j)
    (F : Mat X) (ht : twin F) (ha : ∀ i j, i ∉ Set.range a → j ∉ Set.range a → F i j = 0)
    (hb : ∀ i j, i ∉ Set.range b → j ∉ Set.range b → F i j = 0) :
    ∑ i, ∑ j, F i j = 2 * ∑ i, ∑ j, F (a i) (b j) := by
  have hn (i) : a i ∉ Set.range b := fun ⟨j,hj⟩ => hx i j hj.symm
  let G (i j : X) := if i ∈ Set.range a then F i j else 0
  have he (i j) : F i j = G i j + G j i := by
    unfold G
    split_ifs with h h' h'
    · obtain ⟨i,rfl⟩ := h; obtain ⟨j,rfl⟩ := h'
      rw [hb _ _ (hn i) (hn j),hb _ _ (hn j) (hn i),add_zero]
    · simp
    · simpa using ht i j
    rw [ha _ _ h h',add_zero]
  have hg : (∑ i, ∑ j, G i j) = ∑ i, ∑ j, F (a i) (b j) := by
    rw [localize (fun i => ∑ j, G i j) a (by intro i hi; simp only [G,if_neg hi,sum_const_zero])]
    apply sum_congr rfl; intro i _
    simp only [G,Set.mem_range_self,if_true]
    exact localize _ b fun j hj => hb _ _ (hn i) hj
  rw [show (∑ i, ∑ j, F i j) = ∑ i, ∑ j, (G i j + G j i) from sum_congr rfl fun i _ =>
    sum_congr rfl fun j _ => he i j]
  simp only [sum_add_distrib]; rw [sum_comm (f := fun i j => G j i),hg,two_mul]

def shift (b : Place X) (p : Equiv.Perm X) := p.trans b

def diff (U : Mat X) (r : Place X) (p q : Equiv.Perm X) (x y : X) :=
  term U r x y - term U (shift r p) x y -
    (term U (shift r q) x y - term U (shift (shift r p) q) x y)

theorem mixed (a : A ↪ X) (b : B ↪ X) (hx : ∀ i j, a i ≠ b j) (r : Place X)
    (p q : Equiv.Perm X) (hp : ∀ i, i ∉ Set.range a → p i = i)
    (hq : ∀ j, j ∉ Set.range b → q j = j) (ht : twin U) (h : spread U D) :
    |∑ i, ∑ j, diff U r p q (a i) (b j)| ≤ D := by
  have hm (i) (hi : i ∉ Set.range a) : p (q i) = q i := by
    apply hp; rintro ⟨j,hj⟩
    have he := hq _ (show a j ∉ Set.range b from fun ⟨k,hk⟩ => hx j k hk.symm)
    exact hi ⟨j,q.injective (he.trans hj)⟩
  have hf := support a b hx (diff U r p q) (by intro i j; simp only [diff,term,ht i j,max_comm])
    (fun i j hi hj => by simp [diff,term,shift,hm _ hi,hm _ hj,hp _ hi,hp _ hj])
    (fun i j hi hj => by simp [diff,term,shift,hq _ hi,hq _ hj])
  have hu : |∑ x, ∑ y, diff U r p q x y| ≤ 2*D := by
    simp only [diff,sum_sub_distrib]
    exact (abs_sub _ _).trans ((add_le_add (h _ _) (h _ _)).trans_eq (two_mul D).symm)
  rw [hf,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at hu
  linarith

end ConvexReports.Approx.Arrange
