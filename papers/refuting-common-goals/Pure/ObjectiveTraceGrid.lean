import Pure.ObjectiveTripleLower
import Mathlib.Combinatorics.Pigeonhole

/-! A Cartesian variant of Pohoata's construction (arXiv:2607.20422, §§3–4).
The finite input is a ring with real embeddings, a norm gap and integral
square traces. Restrict the short axis to one trace shell. This allows the
long axis to be a fixed trace slice, independent of the short coordinate. -/
namespace ObjectiveTransport.Triple.TraceGrid
open Finset
open scoped Classical
noncomputable section
variable {K I : Type} [CommRing K] [Fintype I] (σ : I → K →+* ℝ) (o : I)

def tr (x : K) : ℝ := ∑ i, σ i x

theorem isolated (inj : Function.Injective (σ o)) {x x' y y' : K}
    (hx : tr σ x = tr σ x') (hy : tr σ (y^2) = tr σ (y'^2))
    (ne : (y,x) ≠ (y',x')) : x'-x-y*(y'-y) ≠ 0 := by
  intro zero
  have eq : ∑ i, (σ i y'-σ i y)^2 = 0 := by
    calc
      _ = ∑ i, (σ i (y'^2)-σ i (y^2)-2*(σ i x'-σ i x)) := by
        refine sum_congr rfl (fun i _ => ?_)
        have h := congrArg (σ i) zero
        simp only [map_sub,map_mul,map_zero] at h
        simp only [map_pow]; linarith
      _ = 0 := by
        simp only [sum_sub_distrib, ← mul_sum]
        unfold tr at hx hy
        rw [hx,hy]; ring
  have le := single_le_sum (f := fun i => (σ i y'-σ i y)^2)
    (fun _ _ => sq_nonneg _) (mem_univ o)
  rw [eq] at le
  have yy := inj (sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm le (sq_nonneg _))))
  subst y'
  simp only [sub_self,mul_zero,sub_zero,sub_eq_zero] at zero
  exact ne (by rw [zero])

variable {M : ℝ}

theorem gap (pos : 0 < M) (norm : ∀ z : K, z ≠ 0 → 1 ≤ ∏ i, |σ i z|)
    {x x' y y' : K} (hx : ∀ i, |σ i x| ≤ M^2) (hx' : ∀ i, |σ i x'| ≤ M^2)
    (hy : ∀ i, |σ i y| ≤ M) (hy' : ∀ i, |σ i y'| ≤ M)
    (nz : x'-x-y*(y'-y) ≠ 0) :
    1 ≤ (4*M^2)^(Fintype.card I - 1) * |σ o (x'-x-y*(y'-y))| := by
  let z := x'-x-y*(y'-y)
  have cap (i : I) : |σ i z| ≤ 4*M^2 := by
    simp only [z,map_sub,map_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul]
    have term := mul_le_mul (hy i) ((abs_sub _ _).trans (add_le_add (hy' i) (hy i)))
      (abs_nonneg _) pos.le
    linarith [(abs_sub _ _).trans (add_le_add (hx' i) (hx i))]
  have est := prod_le_prod (s := univ.erase o) (f := fun i => |σ i z|)
    (g := fun _ => 4*M^2) (fun _ _ => abs_nonneg _) (fun i _ => cap i)
  rw [prod_const,card_erase_of_mem (mem_univ _),card_univ] at est
  have h := norm z nz
  rw [← prod_erase_mul _ _ (mem_univ o)] at h
  exact h.trans (mul_le_mul_of_nonneg_right est (abs_nonneg _))

def axis (r t : ℝ) := (t+r)/(4*r)

private theorem axis_mem {r t : ℝ} (pos : 0 < r) (bound : |t| ≤ r) :
    0 ≤ axis r t ∧ axis r t ≤ 1/2 := by
  obtain ⟨l,u⟩ := abs_le.mp bound
  unfold axis
  exact ⟨div_nonneg (by linarith) (by positivity),
    (div_le_iff₀ (by positivity : 0 < 4*r)).mpr (by linarith)⟩

omit [Fintype I] in
private theorem axis_inj {r : ℝ} (pos : 0 < r) (inj : Function.Injective (σ o)) :
    Function.Injective (fun x => axis r (σ o x)) := by
  intro x y h; apply inj
  unfold axis at h; dsimp at h
  exact add_right_cancel ((div_left_inj' (by positivity : 4*r ≠ 0)).mp h)

/-- The integer norm pays for exactly one small real factor. -/
theorem grid (pos : 0 < M) (inj : Function.Injective (σ o))
    (norm : ∀ z : K, z ≠ 0 → 1 ≤ ∏ i, |σ i z|) (X Y : Finset K)
    (bx : ∀ x ∈ X, ∀ i, |σ i x| ≤ M^2) (by' : ∀ y ∈ Y, ∀ i, |σ i y| ≤ M)
    (tx : ∀ x ∈ X, ∀ x' ∈ X, tr σ x = tr σ x')
    (ty : ∀ y ∈ Y, ∀ y' ∈ Y, tr σ (y^2) = tr σ (y'^2)) :
    Grid (Y.image fun y => axis M (σ o y)) (X.image fun x => axis (M^2) (σ o x))
      (1/(4*M^2)^Fintype.card I) := by
  constructor
  · rintro ⟨s,t⟩ hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    obtain ⟨a,b⟩ := axis_mem pos (by' y hy o)
    obtain ⟨c,d⟩ := axis_mem (sq_pos_of_pos pos) (bx x hx o)
    exact ⟨a,c,by dsimp; linarith⟩
  · rintro ⟨s,t⟩ hp
    obtain ⟨hs,ht⟩ := mem_product.mp hp
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hs
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    refine ⟨(-σ o y/M,1),?_,by norm_num,?_⟩
    · simp only [abs_div,abs_neg,abs_of_pos pos]
      exact (div_le_one pos).mpr (by' y hy o)
    rintro ⟨s,t⟩ hq ne
    obtain ⟨hs,ht⟩ := mem_product.mp hq
    obtain ⟨y',hy',rfl⟩ := mem_image.mp hs
    obtain ⟨x',hx',rfl⟩ := mem_image.mp ht
    have nz := isolated σ o inj (tx x hx x' hx') (ty y hy y' hy') (by
      intro eq; obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq; exact ne rfl)
    have sep := gap σ o pos norm (bx _ hx) (bx _ hx') (by' _ hy) (by' _ hy') nz
    have eq : dot (-σ o y/M,1) ((axis M (σ o y'),axis (M^2) (σ o x')) -
        (axis M (σ o y),axis (M^2) (σ o x))) = σ o (x'-x-y*(y'-y))/(4*M^2) := by
      simp [dot,axis]; field_simp; ring
    rw [eq,abs_div,abs_of_pos (by positivity : 0 < 4*M^2)]
    have card : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨o⟩
    rw [le_div_iff₀ (by positivity : 0 < 4*M^2),div_mul_eq_mul_div,
      div_le_iff₀ (by positivity : 0 < (4*M^2)^Fintype.card I)]
    have pw : (4*M^2)^Fintype.card I = (4*M^2)^(Fintype.card I-1)*(4*M^2) :=
      by rw [← pow_succ,Nat.sub_add_cancel card]
    rw [pw]; linarith [mul_le_mul_of_nonneg_right sep (by positivity : 0 ≤ 4*M^2)]

/-- The number of trace shells is at most dM² + 1. -/
theorem shell (M : ℕ) (Y : Finset K) (by' : ∀ y ∈ Y, ∀ i, |σ i y| ≤ (M:ℝ))
    (integral : ∀ y ∈ Y, ∃ n : ℕ, tr σ (y^2) = n)
    (n : ℕ) (count : (Fintype.card I*M^2+1)*n ≤ Y.card) :
    ∃ Z : Finset K, Z ⊆ Y ∧ n ≤ Z.card ∧
      ∀ y ∈ Z, ∀ y' ∈ Z, tr σ (y^2) = tr σ (y'^2) := by
  let f (y : K) := ⌊tr σ (y^2)⌋₊
  have val (y) (hy : y ∈ Y) : (f y : ℝ) = tr σ (y^2) := by
    obtain ⟨k,hk⟩ := integral y hy
    unfold f; rw [hk,Nat.floor_natCast]
  have maps (y) (hy : y ∈ Y) : f y ∈ range (Fintype.card I*M^2+1) := by
    rw [mem_range,Nat.lt_succ_iff]
    apply Nat.floor_le_of_le
    calc
      _ ≤ ∑ _i : I, (M:ℝ)^2 := sum_le_sum fun i _ => by
        rw [map_pow,← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (by' y hy i) _
      _ = _ := by simp
  obtain ⟨k,_,num⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to maps
    nonempty_range_add_one (n := n) (by simpa using count)
  refine ⟨_,filter_subset _ _,num,fun y h y' h' => ?_⟩
  obtain ⟨hy,eq⟩ := mem_filter.mp h
  obtain ⟨hy',eq'⟩ := mem_filter.mp h'
  rw [← val _ hy,← val _ hy',eq,eq']

/-- Two already selected trace fibers. -/
theorem slicedLower (M : ℕ) (pos : 0 < M) (inj : Function.Injective (σ o))
    (norm : ∀ z : K, z ≠ 0 → 1 ≤ ∏ i, |σ i z|) (X Z : Finset K)
    (bx : ∀ x ∈ X, ∀ i, |σ i x| ≤ (M:ℝ)^2) (by' : ∀ y ∈ Z, ∀ i, |σ i y| ≤ (M:ℝ))
    (tx : ∀ x ∈ X, ∀ x' ∈ X, tr σ x = tr σ x')
    (ty : ∀ y ∈ Z, ∀ y' ∈ Z, tr σ (y^2) = tr σ (y'^2))
    (e : ℝ) (he : 0 < e) (small : 24*e ≤ 1/(4*(M:ℝ)^2)^Fintype.card I) :
    X.card*Z.card ≤ worst e := by
  have m : 1 ≤ (M:ℝ) := by exact_mod_cast pos
  have mp : 0 < (M:ℝ) := by linarith
  have big : 1 ≤ (4*(M:ℝ)^2)^Fintype.card I := one_le_pow₀ (by nlinarith)
  have se : e ≤ 1/4 := by linarith [one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1) big]
  obtain ⟨valid,sep⟩ := grid σ o mp inj norm X Z bx by' tx ty
  have g : Grid (Z.image fun y => axis M (σ o y)) (X.image fun x => axis ((M:ℝ)^2) (σ o x)) (24*e) := by
    refine ⟨valid,fun p hp => ?_⟩
    obtain ⟨u,a,b,s⟩ := sep p hp
    exact ⟨u,a,b,fun q hq ne => small.trans (s q hq ne)⟩
  have b := grid_lower he se g
  rw [card_image_of_injective _ (axis_inj σ o mp inj),
    card_image_of_injective _ (axis_inj σ o (sq_pos_of_pos mp) inj),mul_comm] at b
  exact b

/-- Finite reduction: the only counting inputs are the two boxes.
`e` may be any positive margin up to 1/(24(4M²)^d). -/
theorem lower (M : ℕ) (pos : 0 < M) (inj : Function.Injective (σ o))
    (norm : ∀ z : K, z ≠ 0 → 1 ≤ ∏ i, |σ i z|) (X Y : Finset K)
    (bx : ∀ x ∈ X, ∀ i, |σ i x| ≤ (M:ℝ)^2) (by' : ∀ y ∈ Y, ∀ i, |σ i y| ≤ (M:ℝ))
    (tx : ∀ x ∈ X, ∀ x' ∈ X, tr σ x = tr σ x')
    (integral : ∀ y ∈ Y, ∃ k : ℕ, tr σ (y^2) = k)
    (n : ℕ) (count : (Fintype.card I*M^2+1)*n ≤ Y.card)
    (e : ℝ) (he : 0 < e) (small : 24*e ≤ 1/(4*(M:ℝ)^2)^Fintype.card I) :
    X.card*n ≤ worst e := by
  obtain ⟨Z,sub,num,ty⟩ := shell σ M Y by' integral n count
  exact (Nat.mul_le_mul_left X.card num).trans (slicedLower σ o M pos inj norm X Z bx
    (fun y hy => by' y (sub hy)) tx ty e he small)

#print axioms lower
end
end ObjectiveTransport.Triple.TraceGrid
