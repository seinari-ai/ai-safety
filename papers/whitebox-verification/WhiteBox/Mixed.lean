import WhiteBox.Thresholds
import Mathlib.Tactic.FieldSimp

/-! Dense selector interventions are strictly more powerful than single-cell
patching. A scalar query is still allowed to couple arbitrary cells and channels. -/

namespace WhiteBox
open Module
noncomputable section

variable {B D I K C : Type} [Fintype B] {s p q f b : ℕ}
  (U : Submodule ℝ (Vec D))

/-- Collect whole-vector patches with their actual codomain restricted to the
unknown channels. No patch can contribute more dimensions than this codomain. -/
private def bundle (W : Submodule ℝ (B → Vec D)) (hw : ∀ x ∈ W, ∀ i, x i ∈ U)
    (a : K → Vec B) : W →ₗ[ℝ] (K → U) :=
  LinearMap.pi fun k => LinearMap.codRestrict U ((mixPatch D (a k)).domRestrict W)
    (fun x => U.sum_mem fun i _ => U.smul_mem _ (hw x x.property i))

private theorem bundle_zero (W : Submodule ℝ (B → Vec D)) (hw : ∀ x ∈ W, ∀ i, x i ∈ U)
    (a : K → Vec B) (x : W) (h : bundle U W hw a x = 0) (k : K) : mixPatch D (a k) x.val = 0 :=
  congrArg Subtype.val (congrFun h k)

variable [Fintype D]

/-- A rank bound for an arbitrary patch schedule. Repeats across seeds cannot help. -/
private theorem mixed_bound (t : Finset B) (S : I → Finset (Vec B)) (J : Finset I)
    (hs : ∀ i, (S i).card ≤ p) :
    t.card * finrank ℝ U ≤ finrank ℝ (residual (mixPatch D) (blocks (fun _ => U) t) S J) +
      J.card * p * finrank ℝ U := by
  classical
  let keys := J.biUnion S
  let W := blocks (fun _ => U) t
  let V := residual (mixPatch D) W S J
  let L := bundle U W (fun _ h => h.1) (fun a : keys => a.val)
  have hr : finrank ℝ L.range ≤ J.card * p * finrank ℝ U := by
    have hc : keys.card ≤ J.card * p := by
      refine Finset.card_biUnion_le.trans ?_
      simpa using Finset.sum_le_card_nsmul J (fun i => (S i).card) p (fun i _ => hs i)
    have hb := L.range.finrank_le
    rw [finrank_pi_fintype] at hb
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_coe,smul_eq_mul] at hb
    exact hb.trans (Nat.mul_le_mul_right _ hc)
  have hk : finrank ℝ L.ker ≤ finrank ℝ V := by
    let incl : L.ker →ₗ[ℝ] V := LinearMap.codRestrict V (W.subtype.comp L.ker.subtype) fun x =>
      ⟨x.val.property,fun i hi j hj => bundle_zero U W (fun _ h => h.1)
        (fun a : keys => a.val) x.val x.property ⟨j,Finset.mem_biUnion.mpr ⟨i,hi,hj⟩⟩⟩
    exact LinearMap.finrank_le_finrank_of_injective (f := incl)
      (fun x y h => Subtype.ext (Subtype.ext (congrArg (fun t : V => t.val) h)))
  have hw : finrank ℝ W = t.card * finrank ℝ U := by
    dsimp only [W]
    rw [blocks_rank]
    simp
  rw [← hw,← L.finrank_range_add_finrank_ker, add_comm]
  exact Nat.add_le_add hk hr

omit [Fintype D] in
/-- A Cauchy matrix with arbitrary positive, distinct row and column nodes.
Eliminate one column and one equation together: on the remaining nodes
multiplication by the displayed nonzero factors preserves the support. -/
theorem cauchy_zero {X : K → ℝ} {Y : B → ℝ} (hx : Function.Injective X)
    (hy : Function.Injective Y) (hp : ∀ k i, 0 < X k + Y i)
    (t : Finset B) (r : Finset K) (hc : t.card ≤ r.card)
    (v : Vec B) (ht : ∀ i ∉ t, v i = 0)
    (hz : ∀ k ∈ r, ∑ i, (X k + Y i)⁻¹ * v i = 0) : v = 0 := by
  classical
  induction t using Finset.induction_on generalizing r v with
  | empty => exact funext fun i => ht i (by simp)
  | @insert b t hb ih =>
    rw [Finset.card_insert_of_notMem hb] at hc
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hc)
    let w (i : B) := (Y i - Y b) * (X k + Y i)⁻¹ * v i
    have hw : w = 0 := by
      apply ih (r.erase k) (by rw [Finset.card_erase_of_mem hk]; omega)
      · intro i hi
        by_cases he : i = b
        · simp [w,he]
        · simp [w, ht i (by simp [hi,he])]
      · intro j hj
        obtain ⟨hne,hj'⟩ := Finset.mem_erase.mp hj
        apply mul_left_cancel₀ (sub_ne_zero.mpr (hx.ne hne))
        rw [mul_zero]
        calc
          _ = (X j + Y b) * (∑ i, (X j + Y i)⁻¹ * v i) -
              (X k + Y b) * (∑ i, (X k + Y i)⁻¹ * v i) := by
            rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            unfold w
            field_simp [(hp j i).ne', (hp k i).ne']
            ring
          _ = 0 := by rw [hz j hj',hz k hk,mul_zero,mul_zero,sub_zero]
    have hn (i : B) (hi : i ≠ b) : v i = 0 :=
      (mul_eq_zero.mp (show w i = 0 from congrFun hw i)).resolve_left
        (mul_ne_zero (sub_ne_zero.mpr (hy.ne hi)) (inv_ne_zero (hp k i).ne'))
    have hz' := hz k hk
    rw [Finset.sum_eq_single b (fun i _ hi => by rw [hn i hi,mul_zero])
      (by simp)] at hz'
    exact funext fun i => if h : i = b then h.symm ▸
      (mul_eq_zero.mp hz').resolve_left (inv_ne_zero (hp k b).ne') else hn i h

private def node (A : Type) [Fintype A] (a : A) : ℝ := ((Fintype.equivFin A a).val : ℝ) + 1

private theorem node_inj (A : Type) [Fintype A] : Function.Injective (node A) :=
  fun _ _ h => (Fintype.equivFin A).injective
    (Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h)))

/-- All coalitions see enough masks after adding `l` auxiliary slots. The
auxiliaries are used to bound a dimension, never handed to the inspector. -/
theorem mixed_design [Fintype I] (l : ℕ)
    (hsize : min s (Fintype.card B) ≤ (f+1)*p + l) :
    ∃ S : I → Finset (Vec B), (∀ i, (S i).card ≤ p) ∧
      (0 < p → ∀ i, ∃ m ∈ S i, ∀ b, 0 < m b) ∧
      ∀ J : Finset I, J.card = f+1 → ∀ t : Small B s,
        finrank ℝ (residual (mixPatch D) (signals (fun _ => U) s t) S J) ≤ l * finrank ℝ U := by
  classical
  let T := {J : Finset I // J.card = f+1} × Small B s
  let slots (z : T) := (z.1.val ×ˢ (Finset.univ : Finset (Fin p))).disjSum
    (Finset.univ : Finset (Fin l))
  let R := (I × Fin p) ⊕ Fin l
  let mask (r : R) (i : B) := (node R r + node B i)⁻¹
  have hp (r : R) (i : B) : 0 < node R r + node B i := by unfold node; positivity
  let S (i : I) := Finset.univ.image fun j => mask (.inl (i,j))
  refine ⟨S,fun i => Finset.card_image_le.trans (by simp),?_,?_⟩
  · intro h i
    exact ⟨_, Finset.mem_image.mpr ⟨⟨0,h⟩,Finset.mem_univ _,rfl⟩, fun b => inv_pos.mpr (hp _ b)⟩
  intro J hJ t
  let z : T := (⟨J,hJ⟩,t)
  let V := residual (mixPatch D) (signals (fun _ => U) s t) S J
  let L := bundle U V (fun _ h => h.1.1) (fun j : Fin l => mask (.inr j))
  have hi : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro x hx
    apply Subtype.ext
    funext i d
    have hz : (fun j => x.val j d) = 0 := by
      apply cauchy_zero (node_inj R) (node_inj B) hp t.val (slots z)
      · rw [show (slots z).card = (f+1)*p + l by simp [slots,z,hJ]]
        exact (le_min t.property t.val.card_le_univ).trans hsize
      · exact fun j hj => congrFun (x.property.1.2 j hj) d
      intro r hmem
      have hm : mixPatch D (mask r) x.val d = ∑ j, mask r j * x.val j d := by
        simp [mixPatch, Finset.sum_apply]
      rw [← hm]
      cases r with
      | inl ij =>
        have hm : ij.1 ∈ J := (Finset.mem_product.mp (Finset.inl_mem_disjSum.mp hmem)).1
        exact congrFun (x.property.2 ij.1 hm _ (Finset.mem_image.mpr
          ⟨ij.2,Finset.mem_univ _,rfl⟩)) d
      | inr j =>
        exact congrFun (bundle_zero U V (fun _ h => h.1.1) (fun j => mask (.inr j)) x hx j) d
    exact congrFun hz i
  have hb := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_pi_fintype] at hb
  simpa using hb

variable [Fintype I] {U} {obs : (B → Vec D) → C} {bad : (B → Vec D) → Prop}

/-- Closed form with arbitrary real-valued selector interventions. Each vector
patch pays for `r` scalar observations even with limited randomization. -/
theorem mixed_law (h : Hidden obs bad (signals (fun _ => U) s)) :
    CanAudit (mixPatch D) obs bad I p q b f ↔ Fintype.card I ≤ b + f ∨
      min s (Fintype.card B) * finrank ℝ U ≤ (f+1)*(q+p*finrank ℝ U) := by
  classical
  rw [coalition _ _ h]
  constructor
  · rintro ⟨L,S,hL,hS,hcut⟩
    by_cases he : Fintype.card I ≤ b + f
    · exact Or.inl he
    obtain ⟨J,hJ,hcard⟩ := Finset.exists_subset_card_eq (show f+1 ≤ L.card by omega)
    obtain ⟨t,_,ht⟩ := Finset.exists_subset_card_eq (min_le_right s (Finset.univ : Finset B).card)
    rw [Finset.card_univ] at ht
    have hc := hcut J hJ hcard ⟨t,ht.trans_le (min_le_left ..)⟩
    have hm := mixed_bound U t S J hS
    rw [ht,hcard] at hm
    right
    rw [Nat.mul_add,← Nat.mul_assoc]
    exact hm.trans (Nat.add_le_add_right hc _)
  · rintro (he|hn)
    · obtain ⟨L,_,hL⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset I))
        (n := Fintype.card I - b) (by simp)
      refine ⟨L,fun _ => ∅,by omega,by simp,fun J hJ hj => ?_⟩
      have := Finset.card_le_card hJ
      omega
    · let l := min s (Fintype.card B) - (f+1)*p
      obtain ⟨S,hS,_,hc⟩ := mixed_design U (B := B) (I := I) (s := s) (p := p) (f := f) l (by omega)
      refine ⟨Finset.univ,S,by simp,hS,fun J _ hj t => (hc J hj t).trans ?_⟩
      unfold l
      rw [Nat.sub_mul,Nat.sub_le_iff_le_add,Nat.mul_assoc]
      rwa [Nat.mul_add] at hn

/-- Realized finite-depth classifier with the dense-patch interface. -/
theorem Trial.sharp_mixed {F : Type} [Fintype F] {w : Trial F D C} (h : w.Regular)
    (hf : w.monitor.Fiber w.ε U) :
    CanAudit (mixPatch D) w.report w.Bad I p q b f ↔
      |w.g|^w.L*w.ε < w.margin ∨ Fintype.card I ≤ b+f ∨
      min w.s ((Fintype.card F).choose w.k) * finrank ℝ U ≤ (f+1)*(q+p*finrank ℝ U) := by
  by_cases hm : w.gain*w.ε < w.margin
  · exact iff_of_true (above h hf _ hm) (Or.inl hm)
  have he := mixed_law (I := I) (p := p) (q := q) (b := b) (f := f)
    (hidden h hf (le_of_not_gt hm))
  rw [show Fintype.card w.Branch = (Fintype.card F).choose w.k from pattern_count] at he
  exact he.trans (or_iff_right hm).symm

end
end WhiteBox
