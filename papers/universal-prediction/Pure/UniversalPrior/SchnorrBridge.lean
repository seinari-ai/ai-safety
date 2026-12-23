import Pure.UniversalPrior.WeakForcing
import Pure.UniversalPrior.WeakGuard
import Pure.UniversalPrior.JumpLimit

/-! Nies–Shafer, Definition 5.1, with the halting oracle. Enumeration and
measure computability are distinct hypotheses. A request returns a finite
list of cylinders to exclude, never a decider for the closed condition. -/
namespace UniversalPrior.Weak
open MeasureTheory Filter Primrec Atomless Oracle
open scoped Classical Topology

abbrev OpenGraph := (ℕ × Word) × Word × Unit → Prop

def oracleOpen (G : OpenGraph) (i : ℕ) : Set Path := opens (fun w => Answer G (i,w) ())

def closedList (L : List Word) := (opens (· ∈ L))ᶜ

theorem closedList_clopen (L : List Word) : IsClopen (closedList L) := by
  induction L with
  | nil => simpa [closedList,opens] using (isClopen_univ : IsClopen (Set.univ : Set Path))
  | cons w l ih =>
    have e : closedList (w :: l) = (cyl w)ᶜ ∩ closedList l := by
      ext α; simp [closedList,opens,or_and_right,exists_or]
    rw [e]; exact (cyl_clopen w).compl.inter ih

namespace Relative
variable (ν : Measure Path) [IsProbabilityMeasure ν]

/-- The sole computational hypothesis on the path measure used by fusion. -/
def LowerOpens := ∀ {X : Type} [Primcodable X] {A : X → Word → Prop},
  REPred (fun z : X × Word => A z.1 z.2) → Lower (fun i => ν.real (opens (A i)))

structure SchnorrTest (U : ℕ → Set Path) : Prop where
  enumeration : ∃ G : OpenGraph, REPred G ∧ U = oracleOpen G
  measures : ComputableReal (fun i => ν.real (U i))
  bound : ∀ n, ν.real (U n) ≤ 1/(2:ℝ)^n

def Schnorr (α : Path) := ∀ U, SchnorrTest ν U → ∃ n, α ∉ U n

omit [IsProbabilityMeasure ν] in
theorem schnorr_countable : Set.Countable {U | SchnorrTest ν U} := by
  obtain ⟨V,_,hall⟩ := enumerate ((ℕ × Word) × Word × Unit)
  apply (Set.countable_range (fun i => oracleOpen (V i))).mono
  intro U h
  obtain ⟨G,hg,rfl⟩ := SchnorrTest.enumeration h
  obtain ⟨i,_,e⟩ := hall G hg 0
  exact ⟨i,congrArg oracleOpen e⟩

structure KClosed (P : Set Path) : Prop where
  isClosed : IsClosed P
  request : ∃ Q : ℕ → List Word, Computes Q ∧ ∀ n,
    ν.real (P \ closedList (Q n)) + ν.real (closedList (Q n) \ P) ≤ 1/((n:ℝ)+1)

private theorem inter_err (P Q A B : Set Path) :
    ν.real ((P ∩ Q) \ (A ∩ B)) ≤ ν.real (P \ A) + ν.real (Q \ B) := by
  exact (measureReal_mono (show (P ∩ Q) \ (A ∩ B) ⊆ (P \ A) ∪ (Q \ B) by tauto_set)).trans
    (measureReal_union_le _ _)

theorem KClosed.inter {P Q} (hp : KClosed ν P) (hq : KClosed ν Q) : KClosed ν (P ∩ Q) := by
  obtain ⟨A,ha,ea⟩ := hp.request
  obtain ⟨B,hb,eb⟩ := hq.request
  let k := fun n : ℕ => 2*n+1
  refine ⟨hp.isClosed.inter hq.isClosed,fun n => A (k n) ++ B (k n),?_,fun n => ?_⟩
  · obtain ⟨a,hf,h⟩ := computes_iff.mp ha
    obtain ⟨b,hg,g⟩ := computes_iff.mp hb
    have hs : Primrec (fun z : ℕ × ℕ => (k z.1,z.2)) := (succ.comp (nat_mul.comp (const 2) fst)).pair snd
    refine computes_iff.mpr ⟨_,list_append.comp (hf.comp hs) (hg.comp hs),fun n => ?_⟩
    filter_upwards [h (k n),g (k n)] with s hs ht
    rw [hs,ht]
  · have eq : closedList (A (k n) ++ B (k n)) = closedList (A (k n)) ∩ closedList (B (k n)) := by
      ext; simp [closedList,opens,or_and_right,exists_or]
    rw [eq]
    have ar : 1/((k n:ℝ)+1) + 1/((k n:ℝ)+1) = 1/((n:ℝ)+1) := by
      unfold k; push_cast; field_simp; ring
    apply le_trans (add_le_add (inter_err ν _ _ _ _) (inter_err ν _ _ _ _))
    linarith [ea (k n),eb (k n)]

variable {X : Type} [Primcodable X]

/-- Dovetail the finite oracle transcripts. At each *fixed* finite cutoff
all of the attempted certificates eventually have their correct status. -/
private theorem exhaust {G : (X × Word) × Word × Unit → Prop} (hg : REPred G) :
    ∃ L : X × ℕ → List Word, Computes L ∧ ∀ i,
      Monotone (fun n => opens (· ∈ L (i,n))) ∧
      (⋃ n, opens (· ∈ L (i,n))) = opens (fun w => Answer G (i,w) ()) := by
  obtain ⟨b,hb,he⟩ := re_iff_prim_witness.mp hg
  let d (m : ℕ) := (@Encodable.decode (Word × Word × ℕ) _ m).getD default
  have hd : Primrec d := option_getD_default.comp Primrec.decode
  let valid (i : X) (m : ℕ) := pref jump (d m).2.1.length = (d m).2.1 ∧
    b (((i,(d m).1),(d m).2.1,()),(d m).2.2) = true
  let L (z : X × ℕ) := ((List.range z.2).filter (fun m => decide (valid z.1 m))).map (fun m => (d m).1)
  refine ⟨L,?_,fun i => ⟨?_,?_⟩⟩
  · let check (m : ℕ) (z : X × ℕ) := accepts (d m).2.1 z.2 ∧
      b (((z.1,(d m).1),(d m).2.1,()),(d m).2.2) = true
    have hc : PrimrecRel check := by
      have hm : Primrec (fun z : ℕ × X × ℕ => d z.1) := hd.comp fst
      exact (prim_accepts.comp (fst.comp (snd.comp hm)) (snd.comp snd)).and (Primrec.eq.comp
        (hb.comp ((((fst.comp snd).pair (fst.comp hm)).pair
          ((fst.comp (snd.comp hm)).pair (const ()))).pair (snd.comp (snd.comp hm)))) (const true))
    refine computes_iff.mpr ⟨_,list_map (g := fun (_ : (X × ℕ) × ℕ) m => (d m).1)
      (hc.listFilter.comp (list_range.comp (snd.comp fst)) ((fst.comp fst).pair snd))
      (fst.comp (hd.comp snd)),fun z => ?_⟩
    have hs : ∀ᶠ s in atTop, ∀ m ∈ List.range z.2, check m (z.1,s) ↔ valid z.1 m :=
      (eventually_all_finite (List.range z.2).finite_toSet).mpr fun m _ =>
        (accepts_eventually _).mono fun _ h => and_congr_left' h
    filter_upwards [hs] with s h
    apply congrArg (List.map (fun m => (d m).1))
    exact List.filter_congr fun m hm => by simp only [decide_eq_decide]; exact h m hm
  · rintro n k h α ⟨w,hw,hα⟩
    obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
    obtain ⟨hl,hc⟩ := List.mem_filter.mp hm
    exact ⟨_,List.mem_map.mpr ⟨m,List.mem_filter.mpr
      ⟨List.mem_range.mpr ((List.mem_range.mp hl).trans_le h),hc⟩,rfl⟩,hα⟩
  · ext α
    constructor
    · intro h
      obtain ⟨n,w,hw,hα⟩ := Set.mem_iUnion.mp h
      obtain ⟨m,hm,rfl⟩ := List.mem_map.mp hw
      have hv : valid i m := of_decide_eq_true (List.mem_filter.mp hm).2
      exact ⟨_,⟨_,hv.1,(he _).mpr ⟨_,hv.2⟩⟩,hα⟩
    · rintro ⟨w,⟨p,hp,hg⟩,hα⟩
      obtain ⟨k,hk⟩ := (he _).mp hg
      let m := Encodable.encode (w,p,k)
      exact Set.mem_iUnion.mpr ⟨m+1,w,List.mem_map.mpr ⟨m,List.mem_filter.mpr
        ⟨List.mem_range.mpr (Nat.lt_succ_self _),by simp [valid,d,m,hp,hk]⟩,by simp [d,m]⟩,hα⟩

/-- A total search over a jump-computable predicate. The least successful
index is determined by finitely many independently stabilizing answers. -/
private theorem first_success {P : X → ℕ → Prop} [∀ x, DecidablePred (P x)] (ex : ∀ x, ∃ k, P x k)
    {p : (X × ℕ) × ℕ → Prop} (hp : PrimrecPred p)
    (hs : ∀ x k, ∀ᶠ s in atTop, p ((x,k),s) ↔ P x k) :
    Computes (fun x => Nat.find (ex x)) := by
  let test (z : X × ℕ) (k : ℕ) := decide (p ((z.1,k),z.2))
  have ht : Primrec₂ test := (hp.comp (((fst.comp fst).pair snd).pair (snd.comp fst))).decide
  refine computes_iff.mpr ⟨_,list_findIdx (list_range.comp snd) ht,fun x => ?_⟩
  let k := Nat.find (ex x)
  have ha : ∀ᶠ s in atTop, ∀ j ∈ Finset.range k, p ((x,j),s) ↔ P x j :=
    (eventually_all_finset _).mpr fun j _ => hs x j
  filter_upwards [ha,hs x k,eventually_gt_atTop k] with s h hk lt
  change (List.range s).findIdx (test (x,s)) = k
  apply (List.findIdx_eq (by simpa using lt : k < (List.range s).length)).mpr
  simp only [List.getElem_range,test,decide_eq_true_eq,decide_eq_false_iff_not]
  exact ⟨hk.mpr (Nat.find_spec (ex x)),fun j hj hj' =>
    Nat.find_min (ex x) hj ((h j (Finset.mem_range.mpr hj)).mp hj')⟩

variable (eff : LowerOpens ν)
include eff

/-- A finite mass *lower* quote suffices. Stop once it is within half the
requested error of a quarter-error name for the whole open. Searching over
the quote and the finite-union cutoff avoids deciding equality of reals. -/
theorem oracle_requests {G : (X × Word) × Word × Unit → Prop} (hg : REPred G)
    {U : X → Set Path} (hu : ∀ i, U i = opens (fun w => Answer G (i,w) ()))
    (hm : ComputableReal (fun i => ν.real (U i))) :
    ∃ Q : X × ℕ → List Word, Computes Q ∧ ∀ i n, (U i)ᶜ ⊆ closedList (Q (i,n)) ∧
      ν.real (closedList (Q (i,n)) \ (U i)ᶜ) ≤ 1/((n:ℝ)+1) := by
  obtain ⟨L,hl,hex⟩ := exhaust hg
  let B (i : X) (t : ℕ) := opens (· ∈ L (i,t))
  have he (i) : (⋃ t, B i t) = U i := (hex i).2.trans (hu i).symm
  have hv (i) : Tendsto (fun t => ν.real (B i t)) atTop (𝓝 (ν.real (U i))) := by
    rw [← he i]
    exact (ENNReal.tendsto_toReal (measure_ne_top ν _)).comp
      (tendsto_measure_iUnion_atTop (μ := ν) (hex i).1)
  have hmem : PrimrecRel (fun l : List Word => fun w => w ∈ l) :=
    Primrec.eq.exists_mem_list.of_eq (by simp)
  obtain ⟨b,hb,ble,bgt⟩ := eff (A := fun l : List Word => (· ∈ l)) (re_prim hmem)
  obtain ⟨a,ha,err⟩ := hm
  let k (n : ℕ) := 4*n+3
  have hk : Primrec k := nat_add.comp (nat_mul.comp (const 4) .id) (const 3)
  have tol (n : ℕ) : 1/((k n:ℝ)+1) = (1/((n:ℝ)+1))/4 := by
    unfold k; push_cast; field_simp; ring
  have rad (n : ℕ) : val (2,k n) = (1/((n:ℝ)+1))/2 := by
    simp only [val]; unfold k; push_cast; field_simp; ring
  let ok (z : X × ℕ) (m : ℕ) := ¬ val (qadd (b (L (z.1,m.unpair.1),m.unpair.2)) (2,k z.2)) ≤
    val (a (z.1,k z.2))
  have ex (z) : ∃ m, ok z m := by
    have herr := (abs_le.mp (err z.1 (k z.2))).2
    rw [tol] at herr
    have hq : val (a (z.1,k z.2)) - val (2,k z.2) < ν.real (U z.1) := by
      rw [rad]; linarith [show 0 < 1/((z.2:ℝ)+1) by positivity]
    obtain ⟨t,ht⟩ := ((hv z.1).eventually_const_lt hq).exists
    obtain ⟨j,hj⟩ := bgt (L (z.1,t)) _ ht
    exact ⟨Nat.pair t j,by simpa [ok,val_qadd,sub_lt_iff_lt_add] using hj⟩
  let choose (z) := Nat.find (ex z)
  obtain ⟨l,pl,sl⟩ := computes_iff.mp hl
  obtain ⟨c,pc,sc⟩ := computes_iff.mp ha
  have hc : Computes choose := by
    let p (v : ((X × ℕ) × ℕ) × ℕ) := ¬ val (qadd
      (b (l ((v.1.1.1,v.1.2.unpair.1),v.2),v.1.2.unpair.2)) (2,k v.1.1.2)) ≤
      val (c ((v.1.1.1,k v.1.1.2),v.2))
    refine first_success ex (p := p) ?_ ?_
    · have hi : Primrec (fun v : ((X × ℕ) × ℕ) × ℕ => v.1.1.1) := fst.comp (fst.comp fst)
      have hn := hk.comp (snd.comp (fst.comp (fst (α := (X × ℕ) × ℕ) (β := ℕ))))
      have hm' : Primrec (fun v : ((X × ℕ) × ℕ) × ℕ => v.1.2.unpair) := unpair.comp (snd.comp fst)
      exact (prim_val_le.comp (prim_qadd.comp (hb.comp
        ((pl.comp ((hi.pair (fst.comp hm')).pair snd)).pair (snd.comp hm'))) ((const 2).pair hn))
        (pc.comp ((hi.pair hn).pair snd))).not
    · intro z m
      filter_upwards [sl (z.1,m.unpair.1),sc (z.1,k z.2)] with s hs ht
      simp only [p,ok,hs,ht]
  refine ⟨fun z => L (z.1,(choose z).unpair.1),?_,fun i n => ?_⟩
  · obtain ⟨f,pf,sf⟩ := computes_iff.mp hc
    refine computes_iff.mpr ⟨_,pl.comp (((fst.comp fst).pair (fst.comp (unpair.comp pf))).pair snd),fun z => ?_⟩
    filter_upwards [sf z,sl (z.1,(choose z).unpair.1)] with s hs ht
    rw [hs]; exact ht
  · let m := choose (i,n)
    have sub : B i m.unpair.1 ⊆ U i := (Set.subset_iUnion (B i) _).trans (he i).subset
    have meas : MeasurableSet (B i m.unpair.1) := by
      simpa [closedList,B] using (closedList_clopen (L (i,m.unpair.1))).isClosed.measurableSet.compl
    refine ⟨Set.compl_subset_compl.mpr sub,?_⟩
    change ν.real ((B i m.unpair.1)ᶜ \ (U i)ᶜ) ≤ _
    rw [show (B i m.unpair.1)ᶜ \ (U i)ᶜ = U i \ B i m.unpair.1 by tauto_set]
    have diff : ν.real (U i \ B i m.unpair.1) = ν.real (U i) - ν.real (B i m.unpair.1) :=
      measureReal_sdiff sub meas
    rw [diff]
    have good : ok (i,n) m := Nat.find_spec (ex _)
    simp only [ok,not_le,val_qadd,rad] at good
    have herr := (abs_le.mp (err i (k n))).1
    rw [tol] at herr
    have low : val (b (L (i,m.unpair.1),m.unpair.2)) ≤ ν.real (B i m.unpair.1) := ble _ _
    linarith [show 0 < 1/((n:ℝ)+1) by positivity]

/-- Ordinary effectively closed conditions are also available: the jump
computes the limit of the ordinary lower name of the open complement. -/
theorem closed_requests {A : X → Word → Prop} (h : REPred (fun z : X × Word => A z.1 z.2)) :
    ∃ Q : X × ℕ → List Word, Computes Q ∧ ∀ i n, (opens (A i))ᶜ ⊆ closedList (Q (i,n)) ∧
      ν.real (closedList (Q (i,n)) \ (opens (A i))ᶜ) ≤ 1/((n:ℝ)+1) := by
  let G (z : (X × Word) × Word × Unit) := A z.1.1 z.1.2
  have hg : REPred G := re_pull h fst
  refine oracle_requests ν eff hg (U := fun i => opens (A i)) ?_ (LimitReal.lower (eff h)).computable
  intro i
  congr 1
  ext w
  exact ⟨fun hw => ⟨[],rfl,hw⟩,fun ⟨_,_,hw⟩ => hw⟩

omit eff [IsProbabilityMeasure ν] in
private theorem from_requests {U : X → Set Path} (i : X) (ho : IsOpen (U i))
    (h : ∃ Q : X × ℕ → List Word, Computes Q ∧ ∀ j n, (U j)ᶜ ⊆ closedList (Q (j,n)) ∧
      ν.real (closedList (Q (j,n)) \ (U j)ᶜ) ≤ 1/((n:ℝ)+1)) : KClosed ν (U i)ᶜ := by
  obtain ⟨Q,hq,e⟩ := h
  obtain ⟨a,ha,hs⟩ := computes_iff.mp hq
  refine ⟨ho.isClosed_compl,fun n => Q (i,n),computes_iff.mpr ⟨_,ha.comp
    (((const i).pair fst).pair snd),fun n => hs (i,n)⟩,fun n => ?_⟩
  rw [Set.sdiff_eq_empty.mpr (e i n).1,show ν.real ∅ = 0 by simp [Measure.real],zero_add]
  exact (e i n).2

theorem kClosed {Q} (h : ClosedCode Q) : KClosed ν Q := by
  obtain ⟨A,ha,rfl⟩ := h
  exact from_requests ν (U := fun _ : Unit => opens A) () (opens_open A)
    (closed_requests ν eff (A := fun _ : Unit => A) (re_pull ha snd))

theorem KClosed.cyl (x : Word) : KClosed ν (Weak.cyl x) := kClosed ν eff (coded_cyl x)

theorem KClosed.univ : KClosed ν Set.univ := kClosed ν eff coded_univ

theorem SchnorrTest.compl {U} (h : SchnorrTest ν U) (n : ℕ) : KClosed ν (U n)ᶜ := by
  obtain ⟨G,hg,rfl⟩ := h.enumeration
  exact from_requests ν (U := oracleOpen G) n (opens_open _)
    (oracle_requests ν eff hg (fun _ => rfl) h.measures)

#print axioms SchnorrTest.compl
#print axioms kClosed
#print axioms KClosed.inter
#print axioms schnorr_countable
end Relative

abbrev SchnorrTest := Relative.SchnorrTest coin
abbrev Schnorr := Relative.Schnorr coin
abbrev KClosed := Relative.KClosed coin

theorem lowerOpens : Relative.LowerOpens coin := fun {_} _ {_} h => lower_opens h
end UniversalPrior.Weak
