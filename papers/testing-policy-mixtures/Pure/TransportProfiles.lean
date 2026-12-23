import Pure.TransportChain
import Mathlib.Algebra.BigOperators.Field

/-! Monotone, possibly discontinuous responses at an affine argument.
A finite layer decomposition suffices even for arbitrary real parameters:
the selector takes at most one value per sign vector. -/
namespace TransportGame.Pool.Threshold
open Finset Real
open scoped Classical
noncomputable section
variable {D G : Type} [Fintype D] [DecidableEq D] [Fintype G]

theorem scale (w : D → ℝ) (V : D → G → ℝ) (f : (D → Bool) → Finset D)
    (h : ∀ σ, Realized V (f σ)) :
    avg (signs D) (fun σ => signed σ (mask w (f σ))) ≤ 410 * √(Fintype.card G+1:ℝ) * √(∑ d, w d^2) := by
  let B := √(∑ d, w d^2)
  have nn := sum_nonneg (s:=univ) fun d => fun _ => sq_nonneg (w d)
  by_cases b : 0 < ∑ d, w d^2
  · have bp : 0 < B := sqrt_pos_of_pos b
    let v := fun d => w d / B
    have hw : weight v ∈ stdSimplex ℝ D := by
      refine ⟨fun d => sq_nonneg _,?_⟩
      simp only [weight,v,div_pow,← sum_div,B,sq_sqrt nn,div_self b.ne']
    have hs : ∀ S ∈ univ.image f, Realized V S := by
      intro S u; obtain ⟨a,_,rfl⟩ := mem_image.mp u; exact h a
    have c := chain hw hs f (fun σ => mem_image_of_mem f (mem_univ σ))
    have eq (σ : D → Bool) : signed σ (mask v (f σ)) = signed σ (mask w (f σ))/B := by
      unfold signed; rw [sum_div]; unfold mask v
      exact sum_congr rfl fun i _ => by split <;> ring
    simp_rw [eq] at c; unfold avg at c; simp only [← mul_div_assoc,← sum_div] at c
    exact (div_le_iff₀ bp).mp c
  · have z (d : D) : w d = 0 := by
      simpa using (sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (w a))).mp (le_antisymm (le_of_not_gt b) nn) d (mem_univ _)
    simp [z,avg,signed,mask]

omit [Fintype D] [DecidableEq D] [Fintype G] in
private theorem cut {I : Type} [Fintype I] [Nonempty I] (t r : I → ℝ)
    (mono : ∀ i j, t i ≤ t j → r i ≤ r j) (z : ℝ) :
    ∃ a, ∀ i, z < r i ↔ a < t i := by
  let S := univ.filter (fun i => r i ≤ z)
  by_cases k : S.Nonempty
  · obtain ⟨j,m,h⟩ := S.exists_max_image t k
    refine ⟨t j,fun i => ⟨fun l => lt_of_not_ge fun u => l.not_ge ((mono i j u).trans (mem_filter.mp m).2),
      fun l => lt_of_not_ge fun u => l.not_ge (h i (mem_filter.mpr ⟨mem_univ _,u⟩))⟩⟩
  · obtain ⟨i⟩ := ‹Nonempty I›
    obtain ⟨j,_,h⟩ := univ.exists_min_image t ⟨i,mem_univ _⟩
    exact ⟨t j-1,fun a => ⟨fun _ => by linarith [h a (mem_univ _)],fun _ => lt_of_not_ge fun l => k ⟨a,mem_filter.mpr ⟨mem_univ _,l⟩⟩⟩⟩

omit [DecidableEq D] [Fintype G] in
private theorem layers {I : Type} [Fintype I] (v u : I → ℝ) (hu : ∀ i, 0 ≤ u i) {C : ℝ} (cp : 0 ≤ C)
    (b : ∀ z : ℝ, 0 ≤ z → (∑ i, v i * if z < u i then 1 else 0) ≤ C) :
    ∀ (S : Finset ℝ) (M : ℝ), 0 ≤ M → (∀ i, u i ≤ M) → (∀ i, 0 < u i → u i ∈ S) →
      (∑ i, v i * u i) ≤ M*C := by
  intro S; induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    intro M mp up mem
    by_cases k : ∃ i, 0 < u i
    · let R := univ.filter (fun i => 0 < u i)
      obtain ⟨i,hi,h⟩ := R.exists_max_image u (by obtain ⟨j,p⟩ := k; exact ⟨j,mem_filter.mpr ⟨mem_univ _,p⟩⟩)
      let B := insert 0 (S.filter (fun x => x < u i))
      let z := B.max' ⟨0,mem_insert_self _ _⟩
      have zp : 0 ≤ z := B.le_max' _ (mem_insert_self _ _)
      have zi : z < u i := by
        rcases mem_insert.mp (B.max'_mem ⟨_,mem_insert_self 0 _⟩) with q|q
        · change z = 0 at q; rw [q]; exact (mem_filter.mp hi).2
        · exact (mem_filter.mp q).2
      let r := fun j => min (u j) z
      have g (j : I) (l : u j < u i) : u j ≤ z := by
        by_cases p : 0 < u j
        · exact B.le_max' _ (mem_insert_of_mem (mem_filter.mpr ⟨mem j p,l⟩))
        · exact (le_of_not_gt p).trans zp
      have top (j : I) : u j ≤ u i := by
        by_cases p : 0 < u j
        · exact h j (mem_filter.mpr ⟨mem_univ _,p⟩)
        · exact (le_of_not_gt p).trans (mem_filter.mp hi).2.le
      have sub : S.erase (u i) ⊂ S := erase_ssubset (mem i (mem_filter.mp hi).2)
      have rem (j : I) (p : 0 < r j) : r j ∈ S.erase (u i) := by
        refine mem_erase.mpr ⟨((min_le_right _ _).trans_lt zi).ne,?_⟩
        unfold r at *; rcases le_total (u j) z with l|l
        · rw [min_eq_left l] at p ⊢; exact mem j p
        · rw [min_eq_right l] at p ⊢
          rcases mem_insert.mp (B.max'_mem ⟨_,mem_insert_self 0 _⟩) with m|m
          · change z = 0 at m; linarith
          · exact (mem_filter.mp m).1
      have rest := ih _ sub r (fun j => le_min (hu j) zp) (fun y yp => by
        by_cases yz : y < z
        · simpa [r,lt_min_iff,yz] using b y yp
        · simpa [r,lt_min_iff,yz] using cp) z zp (fun j => min_le_right _ _) rem
      have eq : ∑ j, v j * u j = (∑ j, v j * r j) + (u i-z) * ∑ j, v j * if z < u j then 1 else 0 := by
        rw [mul_sum,← sum_add_distrib]; refine sum_congr rfl fun j _ => ?_
        by_cases q : z < u j
        · have a : u j = u i := le_antisymm (top j) (le_of_not_gt fun l => q.not_ge (g j l))
          simp [r,min_eq_right q.le,q]; rw [a]; ring
        · simp [r,min_eq_left (le_of_not_gt q),q]
      rw [eq]; linarith only [rest,mul_le_mul_of_nonneg_left (b z zp) (sub_nonneg.mpr zi.le),mul_le_mul_of_nonneg_right (up i) cp]
    · push Not at k; have w (i : I) : u i = 0 := le_antisymm (k i) (hu i)
      simpa [w] using mul_nonneg mp cp

/-- Selected monotone profiles, including discontinuous jumps. The
weights may have arbitrary signs, and hence permit reversed profiles. -/
theorem monotone (w : D → ℝ) (V : D → G → ℝ) (m : (D → Bool) → G → ℝ)
    (r : (D → Bool) → D → ℝ) (b : ∀ σ a, r σ a ∈ Set.Icc (0:ℝ) 1)
    (mono : ∀ a σ τ, (∑ g, V a g*m σ g) ≤ (∑ g, V a g*m τ g) → r σ a ≤ r τ a) :
    avg (signs D) (fun σ => signed σ (fun a => w a * r σ a)) ≤
      410 * √(Fintype.card G+2:ℝ) * √(∑ d, w d^2) := by
  let u := fun i : (D → Bool) × D => r i.1 i.2
  let v := fun i : (D → Bool) × D => signs D i.1 * sign (i.1 i.2) * w i.2
  have eq (q : (D → Bool) × D → ℝ) : (∑ i, v i * q i) =
      avg (signs D) (fun σ => signed σ (fun a => w a * q (σ,a))) := by
    simp only [Fintype.sum_prod_type,v,avg,signed,mul_sum,mul_assoc]
  rw [← eq u]
  apply le_trans (b:=1*(410 * √(Fintype.card G+2:ℝ) * √(∑ d, w d^2))) _ (one_mul _).le
  refine layers v u (fun i => (b _ _).1) (by positivity) ?_ (univ.image u) 1 zero_le_one (fun i => (b _ _).2)
    (fun i _ => mem_image_of_mem _ (mem_univ i))
  intro z _
  choose c hc using fun a => cut (fun σ => ∑ g, V a g*m σ g) (fun σ => r σ a) (mono a) z
  let P := fun a (g : Option G) => g.elim (-c a) (V a)
  let f := fun σ => univ.filter (fun a => z < r σ a)
  have h (σ : D → Bool) : Realized P (f σ) := by
    refine ⟨fun g => g.elim 1 (m σ),fun a => ?_⟩
    simp [f,P,hc,Fintype.sum_option]
  rw [eq]; have a := scale w P f h
  simp only [Fintype.card_option,Nat.cast_add,Nat.cast_one,add_assoc,one_add_one_eq_two] at a
  apply le_trans _ a; apply le_of_eq; congr 1; funext σ; unfold signed
  refine sum_congr rfl fun i _ => ?_
  simp [u,mask,f,mul_ite]

#print axioms monotone
end
end TransportGame.Pool.Threshold
