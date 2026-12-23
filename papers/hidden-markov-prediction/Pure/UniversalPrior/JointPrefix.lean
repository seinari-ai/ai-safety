import Pure.UniversalPrior.MaskedFinal
import Pure.UniversalPrior.PrefixMeasure

/-! Transport the three randomness notions through a positive cylinder.
Pull back the enumerations and use one fixed index shift. For Schnorr
measures pull back finite subunions with a scaled error guarantee. -/
namespace UniversalPrior.Masked
open Weak MeasureTheory Primrec Filter Atomless Oracle

variable {ν μ : Measure Path} [IsProbabilityMeasure ν] [IsProbabilityMeasure μ]
  {β : Path} (y : Word)

private def pull (A : Word → Prop) (z : Word) := ∃ w, A w ∧ w <+: y++z

private theorem pull_eq (A : Word → Prop) : opens (pull y A) = prepend y ⁻¹' opens A := by
  ext γ
  constructor
  · rintro ⟨z,⟨w,h,hw⟩,hz⟩
    refine ⟨w,h,sub_cyl hw ?_⟩
    change pref (prepend y γ) (y++z).length = y++z
    rw [List.length_append,pref_prepend,show pref γ z.length = z from hz]
  · rintro ⟨w,h,hw⟩
    have he := prefix_at hw (show w.length ≤ y.length + w.length by omega)
    rw [pref_prepend] at he
    exact ⟨pref γ w.length,⟨_,h,he⟩,by simp [Weak.cyl,pref]⟩

private theorem re_pull_open {X : Type} [Primcodable X] {A : X → Word → Prop}
    (he : REPred (fun z : X × Word => A z.1 z.2)) :
    REPred (fun z : X × Word => pull y (A z.1) z.2) :=
  re_ex (re_and (re_pull he ((fst.comp fst).pair snd))
    (re_prim (prim_prefix.comp snd (list_append.comp (const y) (snd.comp fst)))))

private theorem pull_graph {G : OpenGraph} (hg : REPred G) (k : ℕ) :
    ∃ H : OpenGraph, REPred H ∧ (fun i => prepend y ⁻¹' oracleOpen G (i+k)) = oracleOpen H := by
  let H : OpenGraph := fun z => ∃ w, G ((z.1.1+k,w),z.2) ∧ w <+: y++z.1.2
  have he : REPred H := re_ex (re_and (re_pull hg
    (((nat_add.comp (fst.comp (fst.comp fst)) (const k)).pair snd).pair (snd.comp fst)))
    (re_prim (prim_prefix.comp snd (list_append.comp (const y) (snd.comp (fst.comp fst))))))
  refine ⟨H,he,?_⟩
  funext i; unfold oracleOpen; rw [← pull_eq]; congr 1; funext z
  apply propext
  constructor
  · rintro ⟨w,⟨p,hp,h⟩,hw⟩; exact ⟨p,hp,w,h,hw⟩
  · rintro ⟨p,hp,w,h,hw⟩; exact ⟨w,⟨p,hp,h⟩,hw⟩

private theorem pull_measures (k : ℕ) {G : OpenGraph} (hg : REPred G)
    (hm : ComputableReal (fun i => ν.real (oracleOpen G i)))
    {d : ℝ} (hp : 0 < d) {D : ℕ} (hD : 1 ≤ (D:ℝ)*d)
    (hpull : ∀ A : Set Path, MeasurableSet A → μ.real (prepend y ⁻¹' A) * d ≤ ν.real A)
    (en : Relative.LowerOpens ν) (em : Relative.LowerOpens μ) :
    ComputableReal (fun i => μ.real (prepend y ⁻¹' oracleOpen G (i+k))) := by
  obtain ⟨Q,hQ,eQ⟩ := Relative.oracle_requests ν en hg (U := oracleOpen G) (fun _ => rfl) hm
  have mem : PrimrecRel (fun l : List Word => fun w => w ∈ l) := Primrec.eq.exists_mem_list.of_eq (by simp)
  have hl : Lower (fun l : List Word => μ.real (prepend y ⁻¹' opens (· ∈ l))) := by
    simp_rw [← pull_eq]
    exact em (A := fun l => pull y (· ∈ l)) (re_pull_open y (A := fun l w => w ∈ l) (re_prim mem))
  obtain ⟨a,ha,ea⟩ := (LimitReal.lower hl).computable
  let q (z : ℕ × ℕ) := (z.1+k,D*(2*z.2+2))
  let r (z : ℕ × ℕ) := 2*z.2+1
  refine ⟨fun z => a (Q (q z),r z),computes_iff.mpr ?_,fun i n => ?_⟩
  · obtain ⟨b,hb,eb⟩ := computes_iff.mp hQ
    obtain ⟨c,hc,ec⟩ := computes_iff.mp ha
    have hq : Primrec q := (nat_add.comp fst (const k)).pair
      (nat_mul.comp (const D) (nat_add.comp (nat_mul.comp (const 2) snd) (const 2)))
    have hr : Primrec r := succ.comp (nat_mul.comp (const 2) snd)
    refine ⟨_,hc.comp (((hb.comp ((hq.comp fst).pair snd)).pair (hr.comp fst)).pair snd),fun z => ?_⟩
    filter_upwards [eb (q z),ec (Q (q z),r z)] with s hs hc
    rw [hs]; exact hc
  · let U := oracleOpen G (i+k)
    let L := Q (q (i,n))
    let V := opens (· ∈ L)
    let B := prepend y ⁻¹' V
    let A := prepend y ⁻¹' U
    have hsub : Uᶜ ⊆ Vᶜ := (eQ (i+k) (D*(2*n+2))).1
    have sub : V ⊆ U := by tauto_set
    have lo : μ.real B ≤ μ.real A := measureReal_mono (Set.preimage_mono sub)
    have bd := (eQ (i+k) (D*(2*n+2))).2
    change ν.real (Vᶜ \ Uᶜ) ≤ _ at bd
    rw [show Vᶜ \ Uᶜ = U \ V by tauto_set] at bd
    have err := (hpull (U \ V) ((opens_open _).measurableSet.diff (opens_open _).measurableSet)).trans bd
    have half : μ.real (A \ B) ≤ 1/((n:ℝ)+1)/2 := by
      have h0 : 0 ≤ μ.real (A \ B) := measureReal_nonneg
      have hd := mul_le_mul_of_nonneg_left hD h0
      change μ.real (A \ B) * d ≤ _ at err
      push_cast at err
      rw [div_div,le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ (by positivity)] at err
      nlinarith [mul_le_mul_of_nonneg_right hd (show 0 ≤ ((n:ℝ)+1)*2 by positivity),
        mul_nonneg h0 hp.le]
    have hi : μ.real A ≤ μ.real B + 1/((n:ℝ)+1)/2 := (measureReal_mono
      (show A ⊆ B ∪ (A \ B) by tauto_set)).trans ((measureReal_union_le _ _).trans (add_le_add le_rfl half))
    have he : 1/((r (i,n):ℝ)+1) = 1/((n:ℝ)+1)/2 := by unfold r; push_cast; field_simp; ring
    have h : |val (a (L,r (i,n))) - μ.real B| ≤ 1/((n:ℝ)+1)/2 := (ea _ _).trans_eq he
    change |val (a (L,r (i,n))) - μ.real A| ≤ _
    exact abs_le.mpr ⟨by linarith [(abs_le.mp h).1],by linarith [(abs_le.mp h).2]⟩

theorem Joint.prepend (h : Joint μ β) (y : Word) {d : ℝ} (hp : 0 < d)
    (hc : ∀ z, μ.real (Weak.cyl z) * d ≤ ν.real (Weak.cyl (y++z)))
    (en : Relative.LowerOpens ν) (em : Relative.LowerOpens μ) : Joint ν (UniversalPrior.prepend y β) := by
  have hpull := fun A (_ : MeasurableSet A) => pull_le y hp hc A
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (1 / d) (show (1:ℝ) < 2 by norm_num)
  have hD : 1 ≤ ((2^k : ℕ):ℝ)*d := by push_cast; exact ((div_lt_iff₀ hp).mp hk).le
  have bd (U : ℕ → Set Path) (ho : ∀ i, MeasurableSet (U i)) (hb : ∀ i, ν.real (U i) ≤ 1/(2:ℝ)^i) (i : ℕ) :
      μ.real (UniversalPrior.prepend y ⁻¹' U (i+k)) ≤ 1/(2:ℝ)^i := by
    apply le_of_mul_le_mul_right _ hp
    apply ((hpull _ (ho _)).trans (hb _)).trans
    rw [pow_add,← one_div_mul_one_div]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀' (by positivity)).mpr (by exact_mod_cast hD)) (by positivity)
  refine ⟨?_,?_,?_⟩
  · intro A he hz
    have z : μ.real (⋂ i, opens (pull y (A i))) = 0 := by
      simp_rw [pull_eq,← Set.preimage_iInter]
      refine le_antisymm (le_of_mul_le_mul_right ?_ hp) measureReal_nonneg
      rw [zero_mul,← hz]
      exact hpull _ (MeasurableSet.iInter fun _ => (opens_open _).measurableSet)
    obtain ⟨i,hi⟩ := h.1 _ (re_pull_open y he) z
    rw [pull_eq] at hi; exact ⟨i,hi⟩
  · intro U ht
    obtain ⟨G,hg,rfl⟩ := ht.enumeration
    obtain ⟨i,hi⟩ := h.2.1 _ ⟨pull_graph y hg k,pull_measures y k hg ht.measures hp hD hpull en em,
      bd _ (fun _ => (opens_open _).measurableSet) ht.bound⟩
    exact ⟨i+k,hi⟩
  · intro U ht
    obtain ⟨A,f,he,hf,hu⟩ := ht.indices
    have hs : Computes (fun n => f (n+k)) := by
      obtain ⟨a,ha,ea⟩ := computes_iff.mp hf
      exact computes_iff.mpr ⟨_,ha.comp ((nat_add.comp fst (const k)).pair snd),fun n => ea (n+k)⟩
    have ho (i) : MeasurableSet (U i) := by rw [hu]; exact (opens_open _).measurableSet
    have ev := h.2.2 (fun n => UniversalPrior.prepend y ⁻¹' U (n+k))
      ⟨⟨fun i => pull y (A i),_,re_pull_open y he,hs,fun i => by rw [pull_eq,hu]⟩,bd U ho ht.bound⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp ev
    refine eventually_atTop.mpr ⟨N+k,fun n hn => ?_⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le' (show k ≤ n by omega)
    exact hN i (by omega)

#print axioms Joint.prepend
end UniversalPrior.Masked
