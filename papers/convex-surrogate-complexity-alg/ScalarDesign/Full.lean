import ScalarDesign.Simplex

/-!
Quantitative scalar and planar codes for the full-simplex reduction. The
same mass threshold works for every ordering and for the planar code.
-/

open Finset ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign.Simplex
open Faces

variable {A J : Type*} [Fintype A] [Fintype J] {T : J → Triple A}

def limit (A J : Type*) [Fintype A] [Fintype J] : ℝ :=
  (Fintype.card J + (1:ℝ)) * (8 * (Fintype.card A + (1:ℝ))^2)

/-- A quantitative single-coordinate witness for a strict triangle. -/
theorem code {U K : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [Fintype K]
    (T : J → Triple A) (base : A) (v : A → U) (g : K → U →ₗ[ℝ] ℝ)
    (hk : Fintype.card K ≤ Fintype.card J + 1)
    (hd : ∀ x y k, |g k (v x) - g k (v y)| ≤ 8 * (Fintype.card A + (1:ℝ))^2)
    (he : ∀ x y, x ≠ y → ∃ k, 2 ≤ |g k (v x) - g k (v y)|)
    (hs : ∀ j, ∃ k, |g k (v (T j).x) - g k (v (T j).z)| + 4 ≤
      |g k (v (T j).x) - g k (v (T j).b)| + |g k (v (T j).b) - g k (v (T j).z)|) :
    ConvexLoss (fun a => cost g (v a)) ∧ ∃ f, Meets T base (limit A J) (fun a => cost g (v a)) f := by
  have self (x : U) : cost g x x = 0 := by simp [cost]
  have flip (x y : U) : cost g x y = cost g y x := by
    apply sum_congr rfl
    intro k _; exact abs_sub_comm _ _
  have tri (x y z : U) : cost g x z ≤ cost g x y + cost g y z := by
    unfold cost
    rw [← sum_add_distrib]
    exact sum_le_sum fun _ _ => abs_sub_le _ _ _
  have sep (x y) (h : x ≠ y) : 2 ≤ cost g (v x) (v y) := by
    obtain ⟨k,hk'⟩ := he x y h
    exact hk'.trans (single_le_sum (f := fun a => |g a (v x) - g a (v y)|)
        (fun _ _ => abs_nonneg _) (mem_univ k))
  have detour (j : J) : cost g (v (T j).x) (v (T j).z) + 4 ≤
      cost g (v (T j).x) (v (T j).b) + cost g (v (T j).b) (v (T j).z) := by
    obtain ⟨k,hk'⟩ := hs j
    let price (a b : A) (i) := |g i (v a) - g i (v b)|
    let slack (i) := price (T j).x (T j).b i + price (T j).b (T j).z i - price (T j).x (T j).z i
    have h : 4 ≤ slack k := by unfold slack price; linarith
    have h' := h.trans (single_le_sum (f := slack) (fun _ _ => sub_nonneg.mpr (abs_sub_le _ _ _))
      (mem_univ k))
    unfold slack price at h'
    rw [sum_sub_distrib,sum_add_distrib] at h'
    unfold cost; linarith
  have diam (x y) : cost g (v x) (v y) ≤ limit A J := by
    have h := sum_le_card_nsmul univ _ _ (fun k _ => hd x y k)
    rw [card_univ,nsmul_eq_mul] at h
    exact h.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity))
  let c : Code T U := ⟨v,cost g,self,flip,tri,(fun x y h => lt_of_lt_of_le (by norm_num) (sep x y h)),
    (fun j => lt_of_lt_of_le (by linarith) (detour j))⟩
  exact ⟨fun _ => cost_convex g _,sound c base sep diam detour⟩

omit [Fintype J] in
theorem rank (r : A → ℝ) :
    ∃ w : A → ℝ, (∀ x, 0 ≤ w x ∧ w x ≤ Fintype.card A) ∧
      ∀ x y, r x < r y → w x + 1 ≤ w y := by
  let S := fun a => univ.filter (fun i => r i < r a)
  refine ⟨fun x => #(S x),fun x => ⟨by positivity,Nat.cast_le.mpr (card_le_univ (S x))⟩,?_⟩
  intro x y h
  have hsub : S x ⊆ S y := fun i hi => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2.trans h⟩
  have ht : S x ⊂ S y := (ssubset_iff_of_subset hsub).mpr ⟨x,mem_filter.mpr ⟨mem_univ _,h⟩,by simp [S]⟩
  simpa using (Nat.cast_le (α := ℝ)).mpr (Nat.add_one_le_iff.mpr (card_lt_card ht))

omit [Fintype A] [Fintype J] in
theorem diff {r w : A → ℝ} (hi : Function.Injective r)
    (hr : ∀ x y, r x < r y → w x + 1 ≤ w y) (x y : A) (h : x ≠ y) :
    1 ≤ |w x - w y| := by
  rcases (hi.ne h).lt_or_gt with hx|hx
  · linarith [hr x y hx,neg_le_abs (w x - w y)]
  linarith [hr y x hx,le_abs_self (w x - w y)]

theorem scalar {r : A → ℝ} (h : Orders T r) (base : A) :
    ∃ (L : A → ℝ → ℝ) (f : ℝ → A), ConvexLoss L ∧ Meets T base (limit A J) L f := by
  obtain ⟨w,hw,hr⟩ := rank r
  let v := fun a => 2 * w a
  let g : Unit → ℝ →ₗ[ℝ] ℝ := fun _ => LinearMap.id
  have hd (x y : A) (_ : Unit) : |v x - v y| ≤ 8 * (Fintype.card A + (1:ℝ))^2 := by
    unfold v
    apply abs_le.mpr
    constructor <;> nlinarith [hw x,hw y]
  have he (x y) (hxy : x ≠ y) : 2 ≤ |v x - v y| := by
    unfold v; rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [diff h.1 hr x y hxy]
  have hs (j) : |v (T j).x - v (T j).z| + 4 ≤
      |v (T j).x - v (T j).b| + |v (T j).b - v (T j).z| := by
    unfold v
    apply (le_sub_iff_add_le.mp ?_)
    apply abs_le.mpr
    rcases (h.1.ne (T j).xb).lt_or_gt with hlt|hgt
    · have hx := hr _ _ hlt
      have hz := hr _ _ ((h.2 j).mp hlt)
      rw [abs_of_nonpos (by linarith : 2*w (T j).x - 2*w (T j).b ≤ 0),
        abs_of_nonneg (by linarith : 0 ≤ 2*w (T j).b - 2*w (T j).z)]
      constructor <;> linarith
    have hx := hr _ _ hgt
    have hz := hr _ _ (lt_of_le_of_ne (le_of_not_gt (mt (h.2 j).mpr hgt.not_gt))
        (h.1.ne (T j).zb.symm))
    rw [abs_of_nonneg (by linarith : 0 ≤ 2*w (T j).x - 2*w (T j).b),
      abs_of_nonpos (by linarith : 2*w (T j).b - 2*w (T j).z ≤ 0)]
    constructor <;> linarith
  obtain ⟨hc,f,hf⟩ := code T base v g (by simp) hd (fun x y h' => ⟨(),he x y h'⟩) (fun j => ⟨(),hs j⟩)
  exact ⟨_,f,hc,hf⟩

theorem scalar_iff (T : J → Triple A) (base : A) (hb : ∀ j, (T j).b ≠ base) :
    (∃ (L : A → ℝ → ℝ) (f : ℝ → A), ConvexLoss L ∧ Meets T base (limit A J) L f) ↔
    ∃ r, Orders T r := by
  constructor
  · rintro ⟨_,_,hc,h⟩; exact extract hb hc h
  · rintro ⟨_,h⟩; exact scalar h base

theorem planar (T : J → Triple A) (base : A) :
    ∃ (L : A → ℝ × ℝ → ℝ) (f : ℝ × ℝ → A), ConvexLoss L ∧ Meets T base (limit A J) L f := by
  let w (a : A) := ((Fintype.equivFin A a).val : ℝ)
  have hw (x) : 0 ≤ w x ∧ w x ≤ Fintype.card A :=
    ⟨Nat.cast_nonneg _,Nat.cast_le.mpr (Fintype.equivFin A x).isLt.le⟩
  have hr (x y) (hxy : x ≠ y) : 1 ≤ |w x - w y| := by
    have h : (Fintype.equivFin A x).val ≠ (Fintype.equivFin A y).val :=
      fun e => hxy ((Fintype.equivFin A).injective (Fin.ext e))
    rcases h.lt_or_gt with hx|hx
    · have e : w x + 1 ≤ w y := by simpa [w] using (Nat.cast_le (α := ℝ)).mpr (Nat.add_one_le_iff.mpr hx)
      linarith [neg_le_abs (w x - w y)]
    have e : w y + 1 ≤ w x := by simpa [w] using (Nat.cast_le (α := ℝ)).mpr (Nat.add_one_le_iff.mpr hx)
    linarith [le_abs_self (w x - w y)]
  let v (x : A) := (2 * w x, 2 * w x ^ 2)
  let fst := LinearMap.fst ℝ ℝ ℝ
  let snd := LinearMap.snd ℝ ℝ ℝ
  let g : Option J → ℝ × ℝ →ₗ[ℝ] ℝ := fun s => match s with
    | none => fst
    | some j => snd - (w (T j).x + w (T j).z) • fst
  have eval (j) (a : A) : g (some j) (v a) = 2 * (w a ^ 2 - (w (T j).x + w (T j).z) * w a) := by
    change 2*w a ^ 2 - (w (T j).x + w (T j).z) * (2*w a) = _
    ring
  have hd (x y : A) (k : Option J) : |g k (v x) - g k (v y)| ≤ 8 * (Fintype.card A + (1:ℝ))^2 := by
    cases k with
    | none =>
      change |2*w x - 2*w y| ≤ _
      apply abs_le.mpr
      constructor <;> nlinarith [hw x, hw y]
    | some j =>
      rw [eval,eval]
      let n := (Fintype.card A : ℝ)
      have bd (a) : -(4*n^2) ≤ 2 * (w a ^ 2 - (w (T j).x + w (T j).z) * w a) ∧
          2 * (w a ^ 2 - (w (T j).x + w (T j).z) * w a) ≤ 4*n^2 := by
        have hr' : (w (T j).x + w (T j).z)*w a ≤ 2*n*n :=
          mul_le_mul (by unfold n; linarith [hw (T j).x,hw (T j).z]) (hw a).2 (hw a).1 (by positivity)
        have hpos := mul_nonneg (add_nonneg (hw (T j).x).1 (hw (T j).z).1) (hw a).1
        have hpow := pow_le_pow_left₀ (hw a).1 (hw a).2 2
        unfold n at *; constructor <;> nlinarith
      have hx := bd x; have hy := bd y
      unfold n at hx hy
      apply abs_le.mpr
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card A)]
  have he (x y : A) (hxy : x ≠ y) : 2 ≤ |g none (v x) - g none (v y)| := by
    change 2 ≤ |2*w x - 2*w y|
    rw [← mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [hr _ _ hxy]
  have hs (j) : |g (some j) (v (T j).x) - g (some j) (v (T j).z)| + 4 ≤
      |g (some j) (v (T j).x) - g (some j) (v (T j).b)| +
      |g (some j) (v (T j).b) - g (some j) (v (T j).z)| := by
    have e : g (some j) (v (T j).x) = g (some j) (v (T j).z) := by rw [eval,eval]; ring
    have h : g (some j) (v (T j).b) - g (some j) (v (T j).z) =
        2*((w (T j).b - w (T j).x) * (w (T j).b - w (T j).z)) := by rw [eval,eval]; ring
    rw [e,sub_self,abs_zero,abs_sub_comm,h,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [one_le_mul_of_one_le_of_one_le (hr _ _ (T j).xb.symm) (hr _ _ (T j).zb.symm)]
  obtain ⟨hc,f,hf⟩ := code T base v g (by simp) hd (fun x y h' => ⟨none,he x y h'⟩)
    (fun j => ⟨some j,hs j⟩)
  exact ⟨_,f,hc,hf⟩

end ScalarDesign.Simplex
