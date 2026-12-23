import Pure.ObjectiveTraceGrid
import Mathlib.NumberTheory.NumberField.CMField
import Mathlib.NumberTheory.NumberField.Norm

/-! Unbounded-degree totally real fields for the trace grid. An integral
basis gives the two boxes. Pigeonhole the long box by trace and the short
box by square trace; both fibers cost at most a constant times m². -/
namespace ObjectiveTransport.Triple.TraceGrid
open NumberField Module Finset
open scoped Classical
noncomputable section
variable (K : Type) [Field K] [NumberField K] [IsTotallyReal K]

abbrev Emb := K →ₐ[ℚ] ℂ

def realMap (i : Emb K) : 𝓞 K →+* ℝ :=
  (IsTotallyReal.complexEmbedding_isReal i.toRingHom).embedding.comp (algebraMap (𝓞 K) K)

theorem realMap_inj (i : Emb K) : Function.Injective (realMap K i) :=
  (IsTotallyReal.complexEmbedding_isReal i.toRingHom).embedding.injective.comp
    RingOfIntegers.coe_injective

@[simp] theorem realMap_coe (i : Emb K) (z : 𝓞 K) : (realMap K i z : ℂ) = i (z : K) :=
  ComplexEmbedding.IsReal.coe_embedding_apply (IsTotallyReal.complexEmbedding_isReal i.toRingHom) _

theorem intTrace (z : 𝓞 K) : tr (realMap K) z = (Algebra.trace ℤ (𝓞 K) z : ℝ) := by
  apply Complex.ofReal_injective
  have e := trace_eq_sum_embeddings ℂ (K := ℚ) (x := (z : K))
  rw [← Algebra.coe_trace_int] at e
  simpa [tr,Emb] using e.symm

theorem intNorm (z : 𝓞 K) (nz : z ≠ 0) : 1 ≤ ∏ i, |realMap K i z| := by
  have eq : (∏ i, realMap K i z) = (Algebra.norm ℤ z : ℝ) := by
    apply Complex.ofReal_injective
    have e := Algebra.norm_eq_prod_embeddings ℚ ℂ (z : K)
    rw [← Algebra.coe_norm_int] at e
    simpa [Emb] using e.symm
  rw [← abs_prod,eq]
  exact_mod_cast Int.one_le_abs (show Algebra.norm ℤ z ≠ 0 from mt Algebra.norm_eq_zero_iff.mp nz)

/-- An integral basis is enough: coefficients 0,…,m−1 give m^d elements. -/
theorem boxes : ∃ B : ℕ, 0 < B ∧ ∀ m : ℕ, ∃ S : Finset (𝓞 K),
    S.card = m^finrank ℚ K ∧ ∀ x ∈ S, ∀ i, |realMap K i x| ≤ (B:ℝ)*m := by
  let J := Free.ChooseBasisIndex ℤ (𝓞 K)
  let b : Basis J ℤ (𝓞 K) := RingOfIntegers.basis K
  let B := 1 + ∑ i : Emb K, ∑ j : J, ⌈|realMap K i (b j)|⌉₊
  refine ⟨B,by unfold B; omega,fun m => ?_⟩
  let f (c : J → Fin m) := b.equivFun.symm (fun j => ((c j).val : ℤ))
  have inj : Function.Injective f := by
    intro c d eq
    have same := b.equivFun.symm.injective eq
    funext j; apply Fin.ext; exact_mod_cast congrFun same j
  refine ⟨univ.image f,?_,?_⟩
  · rw [card_image_of_injective _ inj,card_univ,Fintype.card_fun,Fintype.card_fin,
      ← finrank_eq_card_basis b,RingOfIntegers.rank]
  intro x hx i
  obtain ⟨c,_,rfl⟩ := mem_image.mp hx
  have bd : ∑ j : J, |realMap K i (b j)| ≤ (B:ℝ) := by
    have step := single_le_sum (f := fun k : Emb K => ∑ j : J, ⌈|realMap K k (b j)|⌉₊)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    have le : ∑ j : J, ⌈|realMap K i (b j)|⌉₊ ≤ B := by unfold B; omega
    refine (sum_le_sum (fun j _ => Nat.le_ceil |realMap K i (b j)|)).trans ?_
    exact_mod_cast le
  unfold f
  rw [Basis.equivFun_symm_apply,map_sum]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans
    ((sum_mul ..).symm.le.trans (mul_le_mul_of_nonneg_right bd (Nat.cast_nonneg m))))
  intro j _
  simp only [zsmul_eq_mul,Int.cast_natCast,map_mul,map_natCast,abs_mul,Nat.abs_cast]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (c j).isLt.le) (abs_nonneg _)

/-- Prime cyclotomic fields have real subfields of degree (p−1)/2. -/
theorem fields (D : ℕ) : ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : IsTotallyReal L),
    D ≤ finrank ℚ L := by
  obtain ⟨p,hp,prime⟩ := Nat.exists_infinite_primes (2*D+3)
  let : NeZero p := ⟨prime.ne_zero⟩
  let E := CyclotomicField p ℚ
  let : IsCyclotomicExtension {p} ℚ E := by
    have aux := CyclotomicField.isCyclotomicExtension p ℚ
    convert aux using 1
    · rfl
    · exact Subsingleton.elim (α := Algebra ℚ E) _ _
  let : IsCMField E := IsCyclotomicExtension.Rat.isCMField E (S := {p}) ⟨p,rfl,by omega⟩
  refine ⟨maximalRealSubfield E,inferInstance,inferInstance,inferInstance,?_⟩
  have deg := IsCyclotomicExtension.finrank E (Polynomial.cyclotomic.irreducible_rat prime.pos)
  rw [← finrank_mul_finrank ℚ (maximalRealSubfield E) E,
      Algebra.IsQuadraticExtension.finrank_eq_two (maximalRealSubfield E) E, Nat.totient_prime prime] at deg
  omega

/-- A maximum fiber avoids a floor loss even for small boxes. Apply this
with f = id on the long box and f = square on the short one. -/
theorem traceFiber (S : Finset (𝓞 K)) (f : 𝓞 K → 𝓞 K) (M : ℕ)
    (bd : ∀ z ∈ S, ∀ i, |realMap K i (f z)| ≤ (M:ℝ)^2) :
    ∃ T : Finset (𝓞 K), T ⊆ S ∧ S.card ≤ (2*finrank ℚ K*M^2+1)*T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, tr (realMap K) (f x) = tr (realMap K) (f y) := by
  let N := finrank ℚ K*M^2
  let L := Icc (-(N:ℤ)) (N:ℤ)
  let v (x : 𝓞 K) := Algebra.trace ℤ (𝓞 K) (f x)
  have maps (x) (hx : x ∈ S) : v x ∈ L := by
    have le : |(v x:ℝ)| ≤ (N:ℝ) := by
      rw [show (v x:ℝ) = tr (realMap K) (f x) from (intTrace K _).symm]
      exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => bd x hx i)).trans
        (by simp [N,Emb,AlgHom.card]))
    rw [mem_Icc, ← abs_le]; exact_mod_cast le
  have size : L.card = 2*finrank ℚ K*M^2+1 := by
    unfold L; rw [Int.card_Icc]
    rw [mul_assoc]; change _ = 2*N+1; omega
  have pos : L.Nonempty := ⟨0,mem_Icc.mpr ⟨by simp,by simp⟩⟩
  obtain ⟨k,_,maximal⟩ := exists_max_image L (fun j => (S.filter fun x => v x = j).card) pos
  refine ⟨_,filter_subset (fun x => v x = k) S,?_,?_⟩
  · have eq := sum_card_fiberwise_eq_card_filter S L v
    rw [filter_true_of_mem maps] at eq
    rw [← eq]
    exact (sum_le_sum maximal).trans (by simp [size])
  intro x hx y hy
  rw [intTrace,intTrace]
  exact congrArg Int.cast ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm)

/-- A single trace slice and k square-trace shells. The constants are uniform
in the grid side m, including the loss from selecting each shell. -/
theorem traceProduct (k : ℕ) (hd : 2 ≤ finrank ℚ K) :
    ∃ B H : ℕ, 0 < B ∧ ∀ m : ℕ, 0 < m → ∃ X Z : Finset (𝓞 K),
      (∀ x ∈ X, ∀ i, |realMap K i x| ≤ ((B*m : ℕ):ℝ)^2) ∧
      (∀ y ∈ Z, ∀ i, |realMap K i y| ≤ ((B*m : ℕ):ℝ)) ∧
      (∀ x ∈ X, ∀ x' ∈ X, tr (realMap K) x = tr (realMap K) x') ∧
      (∀ y ∈ Z, ∀ y' ∈ Z, tr (realMap K) (y^2) = tr (realMap K) (y'^2)) ∧
      m^((k+2)*finrank ℚ K-2*(k+1)) ≤ H*(X.card*Z.card^k) := by
  let d := finrank ℚ K
  obtain ⟨B,hB,box⟩ := boxes K
  let A := 2*d*B^2+1
  refine ⟨B,A^(k+1),hB,fun m hm => ?_⟩
  let M := B*m
  obtain ⟨U,cu,bu⟩ := box (m^2)
  obtain ⟨V,cv,bv⟩ := box m
  have bx (x) (hx : x ∈ U) (i) : |realMap K i x| ≤ (M:ℝ)^2 := by
    refine (bu x hx i).trans ?_
    unfold M; push_cast; rw [mul_pow]
    have b : 1 ≤ (B:ℝ) := by exact_mod_cast hB
    exact mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)
  have by' (y) (hy : y ∈ V) (i) : |realMap K i y| ≤ (M:ℝ) := by
    simpa [M] using bv y hy i
  obtain ⟨X,sx,cx,tx⟩ := traceFiber K U id M bx
  obtain ⟨Z,sz,cz,tz⟩ := traceFiber K V (fun y => y^2) M (by
    intro y hy i; rw [map_pow,← sq_abs,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (abs_nonneg _) (by' y hy i) 2)
  refine ⟨X,Z,fun x hx => bx x (sx hx),fun y hy => by' y (sz hy),tx,tz,?_⟩
  have cap : 2*finrank ℚ K*M^2+1 ≤ A*m^2 := by
    unfold A M d; rw [mul_pow,add_mul,one_mul,← mul_assoc]
    exact Nat.add_le_add_left (Nat.one_le_iff_ne_zero.mpr (pow_ne_zero 2 hm.ne')) _
  rw [cu] at cx; rw [cv] at cz
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hm (2*(k+1)))
  calc
    _ = (m^2)^d*(m^d)^k := by
      have le : 2*(k+1) ≤ (k+2)*finrank ℚ K := by nlinarith
      rw [← pow_add,Nat.sub_add_cancel le, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1; unfold d; ring
    _ ≤ (A*m^2*X.card)*(A*m^2*Z.card)^k := Nat.mul_le_mul
      (cx.trans (Nat.mul_le_mul_right _ cap)) (Nat.pow_le_pow_left (cz.trans (Nat.mul_le_mul_right _ cap)) k)
    _ = _ := by rw [pow_mul m 2, pow_succ A, pow_succ (m^2), mul_pow, mul_pow]; ring

/-- Count both axes at a common scale M = Bm. -/
theorem fieldLower (hd : 2 ≤ finrank ℚ K) : ∃ C : ℕ, 0 < C ∧
    ∀ m : ℕ, 0 < m → ∀ e : ℝ, 0 < e → 24*e ≤ 1/(4*((C:ℝ)*m)^2)^finrank ℚ K →
      m^(3*finrank ℚ K-4) ≤ C*worst e := by
  let d := finrank ℚ K
  obtain ⟨B,H,hB,products⟩ := traceProduct K 1 hd
  let C := B + H
  refine ⟨C,by unfold C; omega,fun m hm e he small => ?_⟩
  obtain ⟨X,Z,bx,by',tx,tz,count⟩ := products m hm
  let M := B*m
  have hM : 0 < M := Nat.mul_pos hB hm
  have card : Fintype.card (Emb K) = d := AlgHom.card ℚ K ℂ
  obtain ⟨o⟩ : Nonempty (Emb K) := Fintype.card_pos_iff.mp (by rw [card]; unfold d; omega)
  have panel : X.card*Z.card ≤ worst e := by
    refine slicedLower (realMap K) o M hM (realMap_inj K o) (intNorm K) X Z
      bx by' tx tz e he ?_
    rw [card]
    have le : (M:ℝ) ≤ (C:ℝ)*m := by
      exact_mod_cast Nat.mul_le_mul_right m (show B ≤ C by unfold C; omega)
    exact small.trans (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Nat.cast_nonneg M) le _) (by norm_num)) d))
  rw [pow_one] at count
  exact count.trans (Nat.mul_le_mul (show H ≤ C by unfold C; omega) panel)

/-- Arbitrarily large attainable exponents, with one constant controlling
both the margin and the count. -/
theorem family : ∀ D : ℕ, ∃ d C : ℕ, D ≤ d ∧ 0 < C ∧ ∀ m : ℕ, 0 < m →
    ∀ e : ℝ, 0 < e → 24*e ≤ 1/(4*((C:ℝ)*m)^2)^d → m^(3*d-4) ≤ C*worst e := by
  intro D
  obtain ⟨L,hL,nL,rL,degree⟩ := fields (D+2)
  obtain ⟨C,pos,le⟩ := fieldLower L (by omega)
  exact ⟨finrank ℚ L,C,by omega,pos,le⟩

#print axioms family
end
end ObjectiveTransport.Triple.TraceGrid
