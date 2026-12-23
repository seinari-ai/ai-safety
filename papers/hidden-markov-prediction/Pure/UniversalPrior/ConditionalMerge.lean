import Pure.UniversalPrior.Hellinger
import Pure.UniversalPrior.UniversalShift
import Pure.UniversalPrior.RawObstruction

/-! Forecast merging on a random component history. A rational cap on
likelihood is a semimeasure. Each strict crossing between its children
pays a fixed fraction of source mass into a savings account. -/
namespace UniversalPrior
open Primrec Atomless Filter Finset Hellinger
open scoped Classical Topology
variable {μ ν Q : Word → ℝ} {β : ℕ → Bool}

private theorem lower_min (h : Lower μ) (k : Lower ν) : Lower (fun x => min (μ x) (ν x)) := by
  have nn {f : Word → ℝ} (a : Lower f) (x) : 0 ≤ f x := by
    obtain ⟨_,_,hl,_⟩ := a; exact (val_nonneg _).trans (hl x 0)
  exact LowerCut.lower ((re_and h.cut k.cut).of_eq (fun _ => lt_min_iff.symm))
    (fun x => le_min (nn h x) (nn k x))

/-- A c.e. family charged to the local losses of a lower semicomputable
semimeasure occurs finitely often on each random history. -/
theorem MuRandom.finite_losses (hr : MuRandom ν β) (hν : Source ν)
    (hs : Semimeasure Q) (hl : Lower Q) {E : Word → Prop} (he : REPred E)
    {ε : ℚ} (hp : 0 < (ε:ℝ)) (cost : ∀ x, E x →
      Q (x++[false]) + Q (x++[true]) + ε * ν x ≤ Q x) :
    ∀ᶠ n in atTop, ¬ E (pref β n) := by
  let f := fun x => if E x then (ε:ℝ) else 0
  let S := fun x => Q x + past f x * ν x
  have nn (x) : 0 ≤ past f x := sum_nonneg fun _ _ => by unfold f; split <;> positivity
  have sem : Semimeasure S := by
    refine ⟨fun x => add_nonneg (hs.nonneg _) (mul_nonneg (nn _) (hν.nonneg _)),
      by simpa [S,past] using hs.root,fun x => ?_⟩
    simp only [S,past_step,add_add_add_comm (Q _) _ (Q _)]
    rw [← mul_add,hν.step,add_mul]
    by_cases h : E x
    · unfold f; rw [if_pos h]; unfold f at *; linarith only [cost x h]
    · simpa only [f,if_neg h,zero_mul,add_zero] using add_le_add_left (hs.step x) (past f x * ν x)
  have low : Lower S := by
    obtain ⟨a,ha⟩ := rat_offer ε (by exact_mod_cast hp.le)
    let g := fun (i : ℕ) (x : Word) => if i < x.length then f (x.take i) * ν x else 0
    have fin (x : Word) (i : ℕ) (hi : i ∉ range x.length) : g i x = 0 :=
      if_neg (by simpa using hi)
    have eg (x) : ∑' i, g i x = past f x * ν x := by
      rw [tsum_eq_sum (fin x),past,sum_mul]
      exact sum_congr rfl fun i hi => if_pos (mem_range.mp hi)
    have er : REPred (fun z : ℕ × Word => z.1 < z.2.length ∧ E (z.2.take z.1)) :=
      re_and (re_prim (nat_lt.comp fst (list_length.comp snd))) (he.comp (list_take.comp fst snd).to_comp)
    have lg : Lower (fun z : ℕ × Word => g z.1 z.2) := by
      simpa only [g,f,ite_mul,zero_mul,ite_and,ha] using lower_on er (const a) snd hν.lower
    have sum := Lower.tsum (f := g) lg fun x => summable_of_ne_finset_zero (fin x)
    simp_rw [eg] at sum
    exact hl.add sum
  obtain ⟨C,_,hb⟩ := hr _ sem low
  have conv : Summable (fun i => f (pref β i)) := by
    refine summable_of_sum_range_le (fun i => by unfold f; split <;> positivity) (c := C) fun n => ?_
    rw [← past_pref,← mul_le_mul_iff_left₀ (hr.support n)]
    exact (le_add_of_nonneg_left (hs.nonneg _)).trans (hb n)
  exact (conv.tendsto_atTop_zero.eventually_lt_const hp).mono fun n hn he => by
    simp [f,he] at hn

private theorem re_above (h : Lower μ) (q : ℚ) (hq : 0 ≤ q) : REPred (fun x => (q:ℝ) < μ x) := by
  obtain ⟨a,ha⟩ := rat_offer q hq
  obtain ⟨b,hb,bl,bg⟩ := h
  have e : PrimrecPred (fun z : Word × ℕ => ¬ val (b z) ≤ val a) := (prim_val_le.comp hb (const a)).not
  refine re_iff_prim_witness.mpr ⟨_,e.decide,fun x => ?_⟩
  simp only [decide_eq_true_eq,not_le,ha]
  exact ⟨bg _ _,fun ⟨i,hi⟩ => hi.trans_le (bl x i)⟩

private theorem rational_scale (h : Lower μ) {q : ℚ} (hq : 0 < (q:ℝ)) : Lower (fun x => (q:ℝ)*μ x) := by
  obtain ⟨a,ha⟩ := rat_offer q (by exact_mod_cast hq.le)
  simpa only [ha] using h.scale (const a) (by simpa only [ha] using fun _ : Word => hq)

private theorem crossings (hν : Source ν) (hr : MuRandom ν β) (hs : Semimeasure Q)
    (hl : Lower Q) (hu : Lower (fun x => 1-Q x)) (q ε : ℚ) (hq : 0 < (q:ℝ)) (he : 0 < (ε:ℝ)) (b : Bool) :
    ∀ᶠ n in atTop, let x := pref β n
      ¬ ((q:ℝ) * ν (x++[b]) + ε * ν x < Q (x++[b]) ∧
         Q (x++[!b]) + ε * ν x < (q:ℝ)*ν (x++[!b])) := by
  let cap := fun x => min (Q x) ((q:ℝ)*ν x)
  have sem : Semimeasure cap := by
    refine ⟨fun x => le_min (hs.nonneg _) (mul_nonneg hq.le (hν.nonneg _)),
      (min_le_left ..).trans hs.root,fun x => le_min ?_ ?_⟩
    · exact (add_le_add (min_le_left ..) (min_le_left ..)).trans (hs.step x)
    · exact (add_le_add (min_le_right ..) (min_le_right ..)).trans_eq
        (by rw [← mul_add,hν.step])
  have ch (c : Bool) : Primrec (fun x : Word => x++[c]) := list_concat.comp .id (const c)
  have l := rational_scale hν.upper he
  have a := re_above (((hl.pull (ch b)).add (rational_scale (hν.upper.pull (ch b)) hq)).add l)
    (q+ε) (by exact_mod_cast (add_pos hq he).le)
  have t := re_above (((hu.pull (ch (!b))).add (rational_scale (hν.lower.pull (ch (!b))) hq)).add l)
    (1+ε) (by exact_mod_cast (add_pos zero_lt_one he).le)
  let E := fun x => (q:ℝ) * ν (x++[b]) + ε * ν x < Q (x++[b]) ∧
         Q (x++[!b]) + ε * ν x < (q:ℝ)*ν (x++[!b])
  have re : REPred E := (re_and a t).of_eq fun x => by
    unfold E; push_cast; constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
  apply hr.finite_losses hν sem (lower_min hl (rational_scale hν.lower hq)) re he
  intro x hx
  have one : cap (x++[b]) + ε * ν x ≤ Q (x++[b]) :=
    (add_le_add_left (min_le_right ..) _).trans hx.1.le
  have two : cap (x++[!b]) + ε * ν x ≤ q * ν (x++[!b]) :=
    (add_le_add_left (min_le_left ..) _).trans hx.2.le
  have l (c : Bool) : cap (x++[c]) ≤ Q (x++[c]) := min_le_left ..
  have r (c : Bool) : cap (x++[c]) ≤ q * ν (x++[c]) := min_le_right ..
  have eq := congrArg ((q:ℝ) * ·) (hν.step x)
  cases b <;> simp only [Bool.not_true,Bool.not_false] at one two <;>
    apply le_min <;> linarith only [one,two,hs.step x,eq,l true,l false,r true,r false]

private theorem edge {A B a b a' b' q ε : ℝ} (hp : 0 < B) (ha : a+a' = A) (hb : b+b' = B)
    (hu : |A/B-q| < ε) (hs : 0 ≤ b/B) (ht : b/B ≤ 1)
    (h : ¬ (q*b + ε*B < a ∧ a'+ε*B < q*b'))
    (k : ¬ (q*b' + ε*B < a' ∧ a+ε*B < q*b)) :
    |a-b/B*A| ≤ 3*ε*B := by
  obtain ⟨l,r⟩ := abs_lt.mp hu
  have lo := (lt_div_iff₀ hp).mp (show q-ε < A/B by linarith)
  have hi := (div_lt_iff₀ hp).mp (show A/B < q+ε by linarith)
  have he := mul_pos (lt_of_le_of_lt (abs_nonneg _) hu) hp
  have x := congrArg (q * ·) hb
  have u : a ≤ q*b+2*ε*B := le_of_not_gt fun H => h ⟨by linarith,by linarith⟩
  have v : q*b ≤ a+2*ε*B := le_of_not_gt fun H => k ⟨by linarith,by linarith⟩
  have t := mul_le_of_le_one_left he.le ht
  have m : b/B*(q*B) = q*b := by field_simp
  rw [abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left lo.le hs,mul_le_mul_of_nonneg_left hi.le hs]

/-- A computable mixture and a positively weighted computable component
merge on every Martin-Löf random history for the component. -/
theorem Source.merge (hμ : Source μ) (hν : Source ν) (y : Word) {d : ℝ} (hd : 0 < d)
    (dom : ∀ z, d * ν z ≤ μ (y++z)) (hr : MuRandom ν β) :
    Tendsto (fun n => raw μ (prepend y β) (y.length+n) - raw ν β n) atTop (𝓝 0) := by
  let M := fun z => μ (y++z)
  have step (x : Word) : M (x++[false]) + M (x++[true]) = M x := by
    simp only [M,← List.append_assoc,hμ.step]
  have sem : Semimeasure M := by
    refine ⟨fun _ => hμ.nonneg _,?_,fun x => (step x).le⟩
    simpa [M] using (hμ.semi.kraft (F := {y}) (by simp : IsAntichain List.IsPrefix (↑({y} : Finset Word) : Set Word)))
  have hl : Lower M := hμ.lower.pull (list_append.comp (const y) .id)
  have hu : Lower (fun x => 1-M x) := hμ.upper.pull (list_append.comp (const y) .id)
  obtain ⟨C,_,bd⟩ := hr M sem hl
  let f := fun n => M (pref β n) / ν (pref β n)
  have box (n) : f n ∈ Set.Icc d C := ⟨(le_div_iff₀ (hr.support n)).mpr (dom _),
    (div_le_iff₀ (hr.support n)).mpr (bd n)⟩
  simp only [raw_shift,Metric.tendsto_nhds,Real.dist_eq,sub_zero]
  intro δ hδ
  by_contra bad
  obtain ⟨φ,hφ,low⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  obtain ⟨L,hL,ψ,hψ,lim⟩ := isCompact_Icc.tendsto_subseq (x := f ∘ φ) (fun n => box _)
  obtain ⟨ε,hε,hε'⟩ := exists_rat_btwn (show 0 < δ*d/3 by positivity)
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show L < L+ε by linarith)
  have p := (hd.trans_le hL.1).trans hq
  have ev := crossings hν hr sem hl hu q ε p hε
  have t := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  obtain ⟨i,hi,hj,l,u⟩ := ((t.eventually (ev true)).and ((t.eventually (ev false)).and
    ((lim.eventually_const_lt (show (q:ℝ)-ε < L by linarith)).and
      (lim.eventually_lt_const (show L < (q:ℝ)+ε by linarith))))).exists
  let n := φ (ψ i)
  let x := pref β n
  have near : |M x / ν x - q| < ε := by
    change (q:ℝ)-ε < M x / ν x at l
    change M x / ν x < (q:ℝ)+ε at u
    exact abs_lt.mpr ⟨by linarith,by linarith⟩
  apply low (ψ i)
  have hn : 0 < ν x := hr.support n
  have hm : 0 < M x := (mul_pos hd hn).trans_le (dom x)
  have cap := raw_le_one (α := β) hν.semi n
  have nn : 0 ≤ raw ν β n := div_nonneg (hν.nonneg _) hn.le
  change |M (pref β (n+1)) / M x - raw ν β n| < δ
  rw [div_sub' hm.ne',mul_comm (M x),abs_div,abs_of_pos hm,div_lt_iff₀ hm]
  refine lt_of_le_of_lt (b := 3*(ε:ℝ)*ν x) ?_ ((mul_lt_mul_of_pos_right
    (show 3*(ε:ℝ) < δ*d by linarith) hn).trans_le ((mul_assoc _ _ _).le.trans
      (mul_le_mul_of_nonneg_left (dom x) hδ.le)))
  simp only [raw,pref_succ] at nn cap ⊢
  cases e : β n
  · rw [e] at nn cap
    exact edge hn (step x) (hν.step x) near nn cap hj hi
  · rw [e] at nn cap
    exact edge hn ((add_comm ..).trans (step x)) ((add_comm ..).trans (hν.step x)) near nn cap hi hj

#print axioms MuRandom.finite_losses
#print axioms Source.merge
end UniversalPrior
