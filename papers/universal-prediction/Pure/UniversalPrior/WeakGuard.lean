import Pure.UniversalPrior.WeakMeasure

/-! Upper guards for intersections of effectively closed classes with finite
hole constraints. The rejected part inside the cylinder is effectively open.
Its exact mass is the supremum of finite prefix-free bills. -/
namespace UniversalPrior.Weak
open MeasureTheory Filter Primrec Finset Atomless
open scoped Classical

theorem sub_cyl {x y : Word} (h : x <+: y) : cyl y ⊆ cyl x := by
  intro α hα
  exact cyl_iff.mpr fun i hi => (cyl_iff.mp hα i (hi.trans_le h.length_le)).trans (h.getElem hi).symm

theorem common_cyl_prefix {α : Path} {x y : Word} (hx : α ∈ cyl x) (hy : α ∈ cyl y)
    (hl : x.length ≤ y.length) : x <+: y :=
  List.prefix_iff_getElem.mpr ⟨hl,fun i hi => (cyl_iff.mp hx i hi).symm.trans
    (cyl_iff.mp hy i (hi.trans_le hl))⟩

namespace CylinderLaw
variable {μ : Word → ℝ} {ν : Measure Path} [IsProbabilityMeasure ν]
  (hcyl : ∀ x, ν.real (cyl x) = μ x)
include hcyl
theorem mass_union {F : Finset Word} (ha : IsAntichain List.IsPrefix (F : Set Word)) :
    ν.real (⋃ x ∈ F, cyl x) = ∑ x ∈ F, μ x := by
  have dis : (F : Set Word).PairwiseDisjoint cyl := by
    intro x hx y hy ne
    apply Set.disjoint_left.mpr
    intro α hα hβ
    rcases le_total x.length y.length with h|h
    · exact ha hx hy ne (common_cyl_prefix hα hβ h)
    · exact ha hy hx ne.symm (common_cyl_prefix hβ hα h)
  rw [measureReal_biUnion_finset dis (fun x _ => (cyl_clopen x).isOpen.measurableSet)]
  exact sum_congr rfl fun x _ => hcyl x

private noncomputable def openCharge (μ : Word → ℝ) (A : Word → Prop) (x : Word) :=
  if A x then μ x else 0

private theorem budget (A : Word → Prop) : Demand.Budget (openCharge μ A) (ν.real (opens A)) := by
  intro F ha
  have hs : (⋃ x ∈ F.filter A, cyl x) ⊆ opens A := by
    intro α hα
    obtain ⟨x,hx,h⟩ := Set.mem_iUnion₂.mp hα
    exact ⟨x,(mem_filter.mp hx).2,h⟩
  have hf : IsAntichain List.IsPrefix (F.filter A : Set Word) := by
    intro x hx y hy
    exact ha (mem_filter.mp hx).1 (mem_filter.mp hy).1
  simp only [openCharge,← sum_filter,← mass_union hcyl hf]
  exact measureReal_mono hs

/-- The semantic equality uses a minimal antichain; the code enumerates
all finite bills, so it never decides minimality in an enumerable set. -/
private theorem opens_fund (A : Word → Prop) : Demand.fund (openCharge μ A) [] = ν.real (opens A) := by
  refine le_antisymm ((budget hcyl A).le []) ?_
  let first := fun x : Word => A x ∧ ∀ y, A y → y <+: x → x = y
  let stages := fun F : Finset Word => ⋃ x ∈ F.filter first, cyl x
  have mono : Monotone stages := by
    intro F G h α hα
    obtain ⟨x,hx,hy⟩ := Set.mem_iUnion₂.mp hα
    exact Set.mem_iUnion₂.mpr ⟨x,filter_subset_filter first h hx,hy⟩
  have union : opens A ⊆ ⋃ F, stages F := by
    rintro α ⟨x,hx,hα⟩
    have hex : ∃ n, A (pref α n) := ⟨x.length,by rwa [show pref α x.length = x from hα]⟩
    let w := pref α (Nat.find hex)
    have len : w.length = Nat.find hex := List.length_ofFn
    have hw : α ∈ cyl w := by change pref α w.length = w; rw [len]
    have hf : first w := by
      refine ⟨Nat.find_spec hex,fun y hy h => (h.eq_of_length_le ?_).symm⟩
      have e : pref α y.length = y := sub_cyl h hw
      rw [len]; exact Nat.find_min' hex (m := y.length) (by rwa [e])
    exact Set.mem_iUnion.mpr ⟨{w},Set.mem_iUnion₂.mpr ⟨w,mem_filter.mpr ⟨mem_singleton_self _,hf⟩,hw⟩⟩
  refine le_trans (measureReal_mono (μ := ν) union) ?_
  apply le_of_tendsto ((ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
    (tendsto_measure_iUnion_atTop (μ := ν) mono))
  refine Eventually.of_forall fun F => ?_
  have hf : IsAntichain List.IsPrefix (F.filter first : Set Word) := by
    intro x hx y hy ne hp
    exact ne ((mem_filter.mp hy).2.2 _ (mem_filter.mp hx).2.1 hp).symm
  change ν.real (⋃ x ∈ F.filter first, cyl x) ≤ _
  rw [mass_union hcyl hf]
  refine le_trans (sum_le_sum fun x hx => ?_) (antichain_sum_le (budget hcyl A).nn (budget hcyl A).step hf)
  simpa only [openCharge,if_pos (mem_filter.mp hx).2.1] using (budget hcyl A).meet x

/-- Uniform lower semicomputability of source masses of enumerable unions. -/
theorem lower_opens (hμ : Lower μ) {X : Type} [Primcodable X] {A : X → Word → Prop}
    (h : REPred (fun z : X × Word => A z.1 z.2)) : Lower (fun x => ν.real (opens (A x))) := by
  have hc : Lower (fun z : X × Word => openCharge μ (A z.1) z.2) := by
    have e : val (1,0) = 1 := by simp [val]
    simpa only [openCharge,e,one_mul] using lower_on h (const (1,0)) snd hμ
  obtain ⟨a,ha,hl,hu⟩ := Demand.lower hc (fun i => budget hcyl (A i))
  simp_rw [← opens_fund hcyl]
  exact ⟨_,ha.comp ((fst.pair (const [])).pair snd),fun x => hl (x,[]),fun x => hu (x,[])⟩

/-- A uniform lower quote on any family of cylinders bounds the mass of
its union. The finite prefix-free envelope absorbs all nested quotes. -/
theorem quote_union {A : Word → Prop} {M : Word → ℝ} (hm : Semimeasure M) {u : Word}
    {d : ℝ} (hd : 0 < d) (hq : ∀ y, A y → u <+: y ∧ d * μ y ≤ M y) :
    d * ν.real (opens A) ≤ M u := by
  rw [← opens_fund hcyl,← le_div_iff₀' hd]
  apply ((budget hcyl A).lub []).2
  rintro _ ⟨l,h,_,rfl⟩
  rw [← List.sum_toFinset _ h.nodup,le_div_iff₀' hd,mul_sum]
  refine (sum_le_sum fun y _ => ?_).trans (antichain_below hm.nonneg hm.step h.anti u)
  by_cases hy : A y
  · obtain ⟨hp,hh⟩ := hq y hy
    simpa only [openCharge,if_pos hy,if_pos hp] using hh
  · simp only [openCharge,if_neg hy,mul_zero]; split <;> [exact hm.nonneg _; exact le_rfl]

end CylinderLaw

theorem mass_union {F : Finset Word} (ha : IsAntichain List.IsPrefix (F : Set Word)) :
    mass (⋃ x ∈ F, cyl x) = ∑ x ∈ F, FairCoin.law x :=
  CylinderLaw.mass_union (μ := FairCoin.law) (ν := coin) cyl_mass ha

theorem lower_opens {X : Type} [Primcodable X] {A : X → Word → Prop}
    (h : REPred (fun z : X × Word => A z.1 z.2)) : Lower (fun x => mass (opens (A x))) :=
  CylinderLaw.lower_opens (μ := FairCoin.law) (ν := coin) cyl_mass FairCoin.source.lower h

theorem quote_union {A : Word → Prop} {M : Word → ℝ} (hm : Semimeasure M) {u : Word}
    {d : ℝ} (hd : 0 < d) (hq : ∀ y, A y → u <+: y ∧ d * FairCoin.law y ≤ M y) :
    d * mass (opens A) ≤ M u :=
  CylinderLaw.quote_union (μ := FairCoin.law) (ν := coin) cyl_mass hm hd hq

private abbrev Input := ℕ × List Hole × Word
private def Hit (h : Hole) (y : Word) : Prop := h.1 <+: y ∧ y[h.2]? = some false
private def reject (U : ℕ → Word → Prop) (z : Input) (y : Word) : Prop :=
  z.2.2 <+: y ∧ ((∃ w, U z.1 w ∧ w <+: y) ∨ ∃ h ∈ z.2.1, Hit h y)

private theorem re_reject {U : ℕ → Word → Prop}
    (he : REPred (fun z : ℕ × Word => U z.1 z.2)) :
    REPred (fun z : Input × Word => reject U z.1 z.2) := by
  have hh : PrimrecRel Hit := (prim_prefix.comp (fst.comp fst) snd).and
    (Primrec.eq.comp (list_getElem?.comp snd (snd.comp fst)) (const (some false)))
  have hw : REPred (fun z : Input × Word => ∃ w, U z.1.1 w ∧ w <+: z.2) :=
    re_ex (re_and (re_pull he ((fst.comp (fst.comp fst)).pair snd))
      (re_prim (prim_prefix.comp snd (snd.comp fst))))
  exact re_and (re_prim (prim_prefix.comp (snd.comp (snd.comp fst)) snd))
    (re_or hw (re_prim (hh.exists_mem_list.comp (fst.comp (snd.comp fst)) snd)))

theorem prefix_at {α : Path} {w : Word} (hw : α ∈ cyl w) {k : ℕ} (h : w.length ≤ k) :
    w <+: pref α k := by
  have hl : (pref α k).length = k := List.length_ofFn
  exact common_cyl_prefix hw (by change pref α (pref α k).length = pref α k; rw [hl]) (by rwa [hl])

private theorem rejected {U : ℕ → Word → Prop} (z : Input) :
    opens (reject U z) = cyl z.2.2 \ ((opens (U z.1))ᶜ ∩ allowed z.2.1) := by
  ext α
  constructor
  · rintro ⟨y,⟨hy,h⟩,hα⟩
    refine ⟨sub_cyl hy hα,fun ⟨ho,ha⟩ => ?_⟩
    rcases h with ⟨w,hw,hp⟩ | ⟨w,hw,hp,hb⟩
    · exact ho ⟨w,hw,sub_cyl hp hα⟩
    · obtain ⟨i,hi⟩ := List.getElem?_eq_some_iff.mp hb
      exact ha w hw ⟨sub_cyl hp hα,(cyl_iff.mp hα _ i).trans hi⟩
  · rintro ⟨hz,h⟩
    by_cases ho : α ∈ opens (U z.1)
    · obtain ⟨w,hw,hα⟩ := ho
      let k := max z.2.2.length w.length
      refine ⟨pref α k,⟨prefix_at hz (le_max_left ..),Or.inl ⟨w,hw,prefix_at hα (le_max_right ..)⟩⟩,?_⟩
      change pref α (pref α k).length = pref α k
      rw [show (pref α k).length = k from List.length_ofFn]
    · have bad : ¬ allowed z.2.1 α := fun ha => h ⟨ho,ha⟩
      change ¬ (∀ w ∈ z.2.1, α ∉ forbidden w) at bad
      push Not at bad
      obtain ⟨w,hw,hα,hb⟩ := bad
      let k := max z.2.2.length (max w.1.length (w.2+1))
      have hl : (pref α k).length = k := List.length_ofFn
      refine ⟨pref α k,⟨prefix_at hz (le_max_left ..),Or.inr ⟨w,hw,prefix_at hα
        ((le_max_left ..).trans (le_max_right ..)),?_⟩⟩,?_⟩
      · have hlt : w.2 < (pref α k).length := by rw [hl]; unfold k; omega
        have hy : α ∈ cyl (pref α k) := by change pref α (pref α k).length = pref α k; rw [hl]
        rw [List.getElem?_eq_getElem hlt,← cyl_iff.mp hy _ hlt]; exact congrArg some hb
      · change pref α (pref α k).length = pref α k; rw [hl]

/-- A strict deficit of more than a dyadic fraction of the cylinder is
semidecidable from an enumeration of its rejected subcylinders. -/
theorem re_thin {X : Type} [Primcodable X] {k : X → ℕ} {x : X → Word}
    {Q : X → Set Path} {A : X → Word → Prop} (hk : Primrec k) (hx : Primrec x)
    (he : REPred (fun z : X × Word => A z.1 z.2)) (ha : ∀ z, opens (A z) = cyl (x z) \ Q z) :
    REPred (fun z => mass (Q z ∩ cyl (x z)) < (1-1/(2:ℝ)^(k z)) * mass (cyl (x z))) := by
  let q (z : X) : ℕ × ℕ := (1,2^((x z).length+k z)-1)
  have hq : Primrec q := (const 1).pair (nat_sub.comp (prim_pow2.comp
    (nat_add.comp (list_length.comp hx) hk)) (const 1))
  refine (re_pull (lower_opens he).cut (Primrec.id.pair (hq.pair (const (0,0))))).of_eq fun z => ?_
  have valq : val (q z) - val (0,0) = 1/(2:ℝ)^(k z) * mass (cyl (x z)) := by
    norm_num [q,val,cyl_mass,pow_add]
  let R := opens (A z)
  have hs : R ⊆ cyl (x z) := by unfold R; rw [ha]; exact Set.sdiff_subset
  have eq : Q z ∩ cyl (x z) = cyl (x z) \ R := by unfold R; rw [ha]; tauto_set
  have hm : mass (cyl (x z) \ R) = mass (cyl (x z)) - mass R := measureReal_sdiff hs (opens_open _).measurableSet
  change val (q z) - val (0,0) < mass R ↔ _
  rw [valq,eq,hm]
  constructor <;> intro h <;> linarith

theorem ClosedCode.thin {P : Set Path} (h : ClosedCode P) (k : ℕ) :
    REPred (fun x => mass (P ∩ cyl x) < (1-1/(2:ℝ)^k) * mass (cyl x)) := by
  obtain ⟨U,hu,rfl⟩ := h
  have hU : REPred (fun z : ℕ × Word => U z.2) := re_pull hu snd
  have ht := re_thin (A := reject (fun _ => U)) (Q := fun z => (opens U)ᶜ ∩ allowed z.2.1)
    (const k) (snd.comp snd) (re_reject hU) (fun z => rejected z)
  exact (re_pull ht ((const 0).pair ((const []).pair .id))).of_eq fun _ => by simp [allowed]

/-- Finite positive certificates for the strict upper guard. Hole depths
may precede their base lengths; `rejected` makes every tested bit visible. -/
theorem re_guard {P : ℕ → Set Path} {U : ℕ → Word → Prop}
    (he : REPred (fun z : ℕ × Word => U z.1 z.2)) (hp : ∀ i, P i = (opens (U i))ᶜ) :
    REPred (fun z : ℕ × List Hole × Word =>
      mass ((P z.1 ∩ allowed z.2.1) ∩ cyl z.2.2) < 3/4 * mass (cyl z.2.2)) := by
  have h := re_thin (A := reject U) (Q := fun z => P z.1 ∩ allowed z.2.1)
    (const 2) (snd.comp snd) (re_reject he) (fun z => by rw [hp,rejected])
  exact h.of_eq fun z => by norm_num

end UniversalPrior.Weak
