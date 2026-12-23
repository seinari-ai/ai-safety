import Pure.UniversalPrior.JumpReal
import Pure.UniversalPrior.LimitArithmetic

/-! Equivalence of pointwise rational limits and uniform jump-computable
Cauchy names. The stabilizing index is local to each (input,precision). -/
namespace UniversalPrior.Oracle
open Filter Primrec
open scoped Topology Classical
variable {X : Type} [Primcodable X] {f : X → ℝ}

private def nearQ (a b r : ℕ × ℕ) := val a ≤ val (qadd b r) ∧ val b ≤ val (qadd a r)
private theorem near_iff (a b r) : nearQ a b r ↔ dist (val a) (val b) ≤ val r := by
  simp only [nearQ,val_qadd,Real.dist_eq,abs_le]; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

private theorem prim_near {Y : Type} [Primcodable Y] {a b r : Y → ℕ × ℕ}
    (ha : Primrec a) (hb : Primrec b) (hr : Primrec r) : PrimrecPred (fun y => nearQ (a y) (b y) (r y)) :=
  (prim_val_le.comp ha (prim_qadd.comp hb hr)).and (prim_val_le.comp hb (prim_qadd.comp ha hr))

private theorem jump_bit (p : Word) (h : pref jump p.length = p) (i : ℕ) (hi : i < p.length) :
    p[i]? = some (jump i) := by
  have e := congrArg (fun w : Word => w[i]?) h
  simpa [pref,hi] using e.symm

/-- Search with one halting question per candidate: is there a future
rational outside this candidate's tolerance? Find the first negative answer. -/
theorem LimitReal.computable (hf : LimitReal f) : ComputableReal f := by
  obtain ⟨a,ha,ht⟩ := hf
  let A (z : X × ℕ) (i : ℕ) := a (z.1,i)
  have hp : Primrec₂ A := ha.comp ((fst.comp fst).pair snd)
  let bad (z : (X × ℕ) × ℕ) := ∃ j : ℕ, ¬nearQ (A z.1 z.2) (A z.1 (z.2+j)) (1,z.1.2)
  have hb : REPred bad := Atomless.re_ex (Atomless.re_prim (prim_near (hp.comp (fst.comp fst) (snd.comp fst))
    (hp.comp (fst.comp fst) (nat_add.comp (snd.comp fst) snd)) ((const 1).pair (snd.comp (fst.comp fst)))).not)
  obtain ⟨q,hq,eq⟩ := query hb
  have ex (z : X × ℕ) : ∃ i, ¬bad (z,i) := by
    obtain ⟨i,hi⟩ := Metric.cauchySeq_iff'.mp (ht z.1).cauchySeq (val (1,z.2)) (by simp [val]; positivity)
    exact ⟨i,fun ⟨j,hj⟩ => hj ((near_iff ..).mpr (by rw [dist_comm]; exact (hi (i+j) (by omega)).le))⟩
  let first (z : X × ℕ) := Nat.find (ex z)
  refine ⟨fun z => A z (first z),?_,fun x n => ?_⟩
  · let good (z : X × ℕ) (p : Word) (i : ℕ) :=
      p[q (z,i)]? = some false ∧ ∀ j ∈ List.range i, p[q (z,j)]? = some true
    let G (z : (X × ℕ) × Word × (ℕ × ℕ)) := ∃ i, good z.1 z.2.1 i ∧ A z.1 i = z.2.2
    have htrue : PrimrecRel (fun j (z : (X × ℕ) × Word) => z.2[q (z.1,j)]? = some true) :=
      Primrec.eq.comp (list_getElem?.comp (snd.comp snd) (hq.comp ((fst.comp snd).pair fst))) (const (some true))
    have hg : REPred G := by
      have hx := (fst.comp (fst (α := (X × ℕ) × Word × (ℕ × ℕ)) (β := ℕ)))
      have hw := fst.comp (snd.comp (fst (α := (X × ℕ) × Word × (ℕ × ℕ)) (β := ℕ)))
      exact Atomless.re_ex (Atomless.re_prim (((Primrec.eq.comp (list_getElem?.comp hw
        (hq.comp (hx.pair snd))) (const (some false))).and
        (htrue.forall_mem_list.comp (list_range.comp snd) (hx.pair hw))).and
        (Primrec.eq.comp (hp.comp hx snd) (snd.comp (snd.comp fst)))))
    refine ⟨G,hg,fun z y => ?_⟩
    constructor
    · rintro ⟨p,ep,i,⟨hn,hy⟩,ey⟩
      have hi : ¬bad (z,i) := by
        intro h
        have e := jump_bit p ep _ (List.getElem?_eq_some_iff.mp hn).choose
        rw [(eq _).mpr h] at e; simp [e] at hn
      have he : first z = i := by
        refine le_antisymm (Nat.find_min' (ex z) hi) (le_of_not_gt fun h => ?_)
        have yy := hy _ (List.mem_range.mpr h)
        have e := jump_bit p ep _ (List.getElem?_eq_some_iff.mp yy).choose
        have hm := (eq _).mp (Option.some.inj (e.symm.trans yy))
        exact Nat.find_spec (ex z) hm
      exact (congrArg (A z) he).trans ey
    · rintro rfl
      let U := (Finset.range (first z+1)).sup (fun i => q (z,i)) + 1
      let p := pref jump U
      have lp : p.length = U := List.length_ofFn
      have ep : pref jump p.length = p := by rw [lp]
      have hit (j : ℕ) (hj : j ≤ first z) : p[q (z,j)]? = some (jump (q (z,j))) := by
        apply jump_bit p ep
        rw [lp]; exact Nat.lt_succ_of_le (Finset.le_sup (f := fun i => q (z,i)) (Finset.mem_range.mpr (by omega)))
      refine ⟨p,ep,first z,⟨(hit _ le_rfl).trans (congrArg some (Bool.eq_false_iff.mpr ?_)),?_⟩,rfl⟩
      · exact fun h => Nat.find_spec (ex z) ((eq _).mp h)
      · intro j hj
        have hj' := List.mem_range.mp hj
        exact (hit j hj'.le).trans (congrArg some ((eq _).mpr (not_not.mp (Nat.find_min (ex z) hj'))))
  · let i := first (x,n)
    have h : ∀ᶠ j in atTop, dist (val (A (x,n) i)) (val (a (x,j))) ≤ val (1,n) := by
      filter_upwards [eventually_ge_atTop i] with j hj
      obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hj
      exact (near_iff ..).mp (not_not.mp (fun h => Nat.find_spec (ex (x,n)) ⟨l,h⟩))
    simpa [Real.dist_eq,val] using le_of_tendsto (tendsto_const_nhds.dist (ht x)) h

/-- The reverse bridge cannot simply diagonalize along the stage number:
new high-precision guesses may still be wrong. Retain the greatest precision
consistent with every coarser guess at the same stage. -/
theorem ComputableReal.limit (hf : ComputableReal f) : LimitReal f := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨g,hg,stable⟩ := computes_iff.mp ha
  let B (z : X × ℕ) (j : ℕ) := g ((z.1,j),z.2)
  have hb : Primrec₂ B := hg.comp (((fst.comp fst).pair snd).pair (snd.comp fst))
  let ok (z : X × ℕ) (j : ℕ) := ∀ i ∈ List.range (j+1), nearQ (B z j) (B z i) (2,i)
  have hp : PrimrecRel (fun i (v : (X × ℕ) × ℕ) => nearQ (B v.1 v.2) (B v.1 i) (2,i)) :=
    prim_near (hb.comp (fst.comp snd) (snd.comp snd)) (hb.comp (fst.comp snd) fst) ((const 2).pair fst)
  have ho : PrimrecRel ok := hp.forall_mem_list.comp (list_range.comp (succ.comp snd)) .id
  let j (z : X × ℕ) := Nat.findGreatest (ok z) z.2
  refine ⟨_,hb.comp .id (nat_findGreatest snd ho),fun x => ?_⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨i,hi⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (show (0:ℝ) < ε/3 by positivity) |>.exists
  have hst : ∀ᶠ s in atTop, ∀ l ∈ Finset.range (i+1), g ((x,l),s) = a (x,l) :=
    (eventually_all_finset _).mpr fun l _ => stable (x,l)
  filter_upwards [hst,eventually_ge_atTop i] with s hs hsi
  have hk : ok (x,s) i := by
    intro l hl
    have hli : l ≤ i := Nat.le_of_lt_succ (List.mem_range.mp hl)
    unfold B; rw [near_iff,hs i (by simp),hs l (by simpa using hli),Real.dist_eq]
    have hd : 1/((i:ℝ)+1) ≤ 1/((l:ℝ)+1) := one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hli 1)
    have h1 := abs_le.mp (he x i)
    have h2 := abs_le.mp (he x l)
    rw [show val (2,l) = 2*(1/((l:ℝ)+1)) by simp [val,div_eq_mul_inv]]
    rw [abs_le]; constructor <;> linarith
  have hm : ok (x,s) (j (x,s)) := Nat.findGreatest_spec hsi hk
  have hij : i ≤ j (x,s) := Nat.le_findGreatest hsi hk
  have h := (near_iff ..).mp (hm i (List.mem_range.mpr (Nat.lt_succ_of_le hij)))
  have h' : B (x,s) i = a (x,i) := hs i (by simp)
  rw [h',Real.dist_eq] at h
  rw [show val (2,i) = 2*(1/((i:ℝ)+1)) by simp [val,div_eq_mul_inv]] at h
  change dist (val (B (x,s) (j (x,s)))) (f x) < ε
  rw [Real.dist_eq,abs_lt]
  have hu := abs_le.mp (he x i)
  have hv := abs_le.mp h
  constructor <;> linarith

theorem computableReal_iff : ComputableReal f ↔ LimitReal f :=
  ⟨ComputableReal.limit,LimitReal.computable⟩

#print axioms computableReal_iff
end UniversalPrior.Oracle
