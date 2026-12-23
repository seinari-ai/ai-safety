import Mathlib.Data.List.Infix
import Pure.UniversalPrior.Demand
import Pure.UniversalPrior.Rare

/-! Uniformly enumerable open tests for a computable source. The bound on
finite antichains permits overlap in an enumeration of the open set. -/
namespace UniversalPrior

def MuTests (μ : Word → ℝ) (α : ℕ → Bool) : Prop :=
  ∀ U : ℕ → Word → Prop, REPred (fun z : ℕ × Word => U z.1 z.2) →
    (∀ j (F : Finset Word), IsAntichain List.IsPrefix (F : Set Word) →
      (∀ x ∈ F, U j x) → ∑ x ∈ F, μ x ≤ 1/(2:ℝ)^j) →
    ∃ j, ∀ n, ¬ U j (pref α n)

open Primrec Finset
open scoped Classical
variable {μ M : Word → ℝ} {α : ℕ → Bool}

/-- Prefix-free accounting inside an arbitrary root, including zero-mass roots. -/
theorem antichain_below {Q : Word → ℝ} (hn : ∀ x, 0 ≤ Q x)
    (hs : ∀ x, Q (x ++ [false]) + Q (x ++ [true]) ≤ Q x)
    {F : Finset Word} (hF : IsAntichain List.IsPrefix (F : Set Word)) (x : Word) :
    (∑ w ∈ F, if x <+: w then Q w else 0) ≤ Q x := by
  let G := F.filter fun w => x <+: w
  let g := fun w : Word => w.drop x.length
  have eq (w : Word) (hw : w ∈ G) : x ++ g w = w := by
    have hp := (mem_filter.mp hw).2
    exact (congrArg (· ++ g w) (List.prefix_iff_eq_take.mp hp)).trans (List.take_append_drop _ _)
  have inj : Set.InjOn g (G : Set Word) := by
    intro a ha b hb h
    exact (eq a ha).symm.trans ((congrArg (x ++ ·) h).trans (eq b hb))
  have anti : IsAntichain List.IsPrefix (G.image g : Set Word) := by
    intro a ha b hb ne hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
    apply hF (mem_filter.mp hu).1 (mem_filter.mp hv).1 (fun e => ne (congrArg g e))
    simpa only [eq u hu, eq v hv] using (List.prefix_append_right_inj x).mpr hp
  have h := antichain_sum_le (Q := fun w => Q (x ++ w)) (fun _ => hn _)
    (fun w => by simpa only [List.append_assoc] using hs (x++w)) anti
  rw [sum_image inj, List.append_nil] at h
  rw [← sum_filter]
  exact le_trans (le_of_eq (sum_congr (show G = G from rfl) (fun w hw => (congrArg Q (eq w hw)).symm))) h

/-- The minimal U-prefixes of a finite family cover every U-prefix in it. -/
theorem first_cover (F : Finset Word) (U : Word → Prop) :
    ∃ G : Finset Word, IsAntichain List.IsPrefix (G : Set Word) ∧ (∀ y ∈ G, U y) ∧
      ∀ w ∈ F, ∀ x, U x → x <+: w → ∃ y ∈ G, y <+: x := by
  let P := fun x : Word => U x ∧ ∀ y, U y → y <+: x → x = y
  let G := (F.biUnion fun x => x.inits.toFinset).filter P
  have anti : IsAntichain List.IsPrefix (G : Set Word) := by
    intro x hx y hy ne hp
    exact ne ((mem_filter.mp hy).2.2 _ (mem_filter.mp hx).2.1 hp).symm
  refine ⟨G,anti,fun _ hy => (mem_filter.mp hy).2.1,?_⟩
  intro w hw x hux hx
  have he : (x.inits.toFinset.filter U).Nonempty := by
    exact ⟨x,mem_filter.mpr ⟨List.mem_toFinset.mpr ((List.mem_inits _ _).mpr (List.prefix_refl x)),hux⟩⟩
  obtain ⟨y,hy,hm⟩ := exists_min_image _ List.length he
  obtain ⟨hY,hu⟩ := mem_filter.mp hy
  have hp := (List.mem_inits _ _).mp (List.mem_toFinset.mp hY)
  refine ⟨y,mem_filter.mpr ⟨mem_biUnion.mpr ⟨w,hw,List.mem_toFinset.mpr ((List.mem_inits _ _).mpr (hp.trans hx))⟩,hu,?_⟩,hp⟩
  intro z hz hzy
  exact (hzy.eq_of_length_le (hm z (mem_filter.mpr
    ⟨List.mem_toFinset.mpr ((List.mem_inits _ _).mpr (hzy.trans hp)),hz⟩))).symm

/-- Closing the enumeration under extension preserves its antichain bound. -/
theorem extension_budget (hμ : Source μ) {U : Word → Prop} {b : ℝ}
    (hb : ∀ F : Finset Word, IsAntichain List.IsPrefix (F : Set Word) →
      (∀ x ∈ F, U x) → ∑ x ∈ F, μ x ≤ b) :
    Demand.Budget (fun x => if ∃ y, U y ∧ y <+: x then μ x else 0) b := by
  intro F hF
  obtain ⟨G,anti,good,cover⟩ := first_cover F U
  refine le_trans (b := ∑ y ∈ G, ∑ x ∈ F, if y <+: x then μ x else 0) ?_
    ((sum_le_sum fun y _ => antichain_below hμ.nonneg hμ.semi.step hF y).trans
      (hb _ anti good))
  rw [sum_comm]
  refine sum_le_sum fun x hx => ?_
  have nn (y : Word) (_ : y ∈ G) : 0 ≤ if y <+: x then μ x else 0 := by
    split <;> [exact hμ.nonneg _; exact le_rfl]
  split
  · rename_i h
    obtain ⟨z,hz,hzx⟩ := h
    obtain ⟨y,hy,hp⟩ := cover x hx z hz hzx
    simpa only [if_pos (hp.trans hzx)] using single_le_sum nn hy
  · exact sum_nonneg nn

/-- Uniform lower approximation after restricting the source to open events. -/
theorem open_lower (hμ : Source μ) {U : ℕ → Word → Prop}
    (he : REPred (fun z : ℕ × Word => U z.1 z.2)) :
    Lower (fun z : ℕ × Word => if ∃ y, U z.1 y ∧ y <+: z.2 then μ z.2 else 0) := by
  obtain ⟨A,hA,hle,hgt⟩ := hμ.lower
  obtain ⟨b,hb,hs⟩ := re_iff_prim_witness.mp he
  let t := fun z : (ℕ × Word) × ℕ => (@Encodable.decode (Word × ℕ × ℕ) _ z.2).getD default
  let P := fun z => b ((z.1.1,(t z).1),(t z).2.1) = true ∧ (t z).1 <+: z.1.2
  have ht : Primrec t := option_getD_default.comp (Primrec.decode.comp snd)
  have hp : PrimrecPred P := (Primrec.eq.comp (hb.comp (((fst.comp fst).pair
    (fst.comp ht)).pair (fst.comp (snd.comp ht)))) (const true)).and
    (prim_prefix.comp (fst.comp ht) (snd.comp fst))
  refine ⟨fun z => if P z then A (z.1.2,(t z).2.2) else (0,0),
    Primrec.ite hp (hA.comp ((snd.comp fst).pair (snd.comp (snd.comp ht)))) (const (0,0)),?_,?_⟩
  · rintro ⟨j,x⟩ n
    dsimp only
    split
    · rename_i hp'
      rw [if_pos (show ∃ y, U j y ∧ y <+: x from ⟨_,(hs _).mpr ⟨_,hp'.1⟩,hp'.2⟩)]
      exact hle _ _
    · split <;> simp [val,hμ.nonneg]
  · rintro ⟨j,x⟩ q hq
    dsimp only at hq
    split at hq
    · rename_i h
      obtain ⟨y,hy,hyx⟩ := h
      obtain ⟨k,hk⟩ := (hs (j,y)).mp hy
      obtain ⟨m,hm⟩ := hgt _ _ hq
      exact ⟨Encodable.encode (y,k,m), by simpa [P,t,hk,hyx] using hm⟩
    · exact ⟨0,hq.trans_le (val_nonneg _)⟩

/-- Countable addition in mass units; every subtree costs at most the root. -/
theorem sum_semi (f : ℕ → Word → ℝ) (hn : ∀ i x, 0 ≤ f i x)
    (ha : ∀ i x, f i (x++[false]) + f i (x++[true]) ≤ f i x)
    (hb : ∀ n, ∑ i ∈ range n, f i [] ≤ 1) :
    (∀ x, Summable fun i => f i x) ∧ Semimeasure (fun x => ∑' i, f i x) := by
  have H := sum_super f hn (fun i x => (ha i x).trans (by linarith [hn i x])) hb
  refine ⟨H.1,H.2.nonneg,H.2.root,fun x => ?_⟩
  rw [← (H.1 _).tsum_add (H.1 _)]
  exact ((H.1 _).add (H.1 _)).tsum_le_tsum (fun i => ha i x) (H.1 _)

/-- A single lower semicomputable semimeasure covers a uniform family with
explicit weights. The construction never uses an existing universal prior. -/
theorem geometric_series (V : ℕ → Word → ℝ)
    (hl : Lower (fun z : ℕ × Word => V z.1 z.2)) (hs : ∀ i, Semimeasure (V i)) :
    (∀ x, Summable (fun i => 1 / (2:ℝ)^(i+1) * V i x)) ∧
    Semimeasure (fun x => ∑' i, 1 / (2:ℝ)^(i+1) * V i x) ∧
    Lower (fun x => ∑' i, 1 / (2:ℝ)^(i+1) * V i x) := by
  let w : ℕ → ℕ × ℕ := fun i => (1,2^(i+1)-1)
  have hw : Primrec w := (const 1).pair (nat_sub.comp (prim_pow2.comp succ) (const 1))
  have hw' (i) : val (w i) = 1 / (2:ℝ)^(i+1) := by simp [w,val,Nat.cast_sub (Nat.two_pow_pos _)]
  have hp (i) : 0 < val (w i) := by rw [hw']; positivity
  let f (i : ℕ) (x : Word) := val (w i) * V i x
  have hn (i x) : 0 ≤ f i x := mul_nonneg (hp i).le ((hs i).nonneg x)
  have hadd (i x) : f i (x++[false]) + f i (x++[true]) ≤ f i x := by
    unfold f; rw [← mul_add]; exact mul_le_mul_of_nonneg_left ((hs i).step x) (hp i).le
  have hbudget (n) : ∑ i ∈ range n, f i [] ≤ 1 := by
    refine le_trans (b := ∑ i ∈ range n, 1/2/(2:ℝ)^i) (sum_le_sum fun i _ => ?_) ?_
    · exact (mul_le_of_le_one_right (hp i).le (hs i).root).trans_eq
        (by rw [hw',div_div,← pow_succ'])
    · exact ((summable_geometric_two' 1).sum_le_tsum _ fun _ _ => by positivity).trans_eq
        (tsum_geometric_two' 1)
  obtain ⟨hsm,hse⟩ := sum_semi f hn hadd hbudget
  simpa only [f,hw'] using And.intro hsm (And.intro hse
    ((hl.scale (hw.comp fst) (fun z => hp z.1)).tsum (f := f) hsm))

theorem geometric_mix (V : ℕ → Word → ℝ)
    (hl : Lower (fun z : ℕ × Word => V z.1 z.2)) (hs : ∀ i, Semimeasure (V i)) :
    ∃ U, Semimeasure U ∧ Lower U ∧ ∀ i x, 1 / (2:ℝ)^(i+1) * V i x ≤ U x := by
  obtain ⟨hsm,hse,he⟩ := geometric_series V hl hs
  exact ⟨_,hse,he,fun i x => (hsm x).le_tsum i fun j _ => mul_nonneg (by positivity) ((hs j).nonneg x)⟩

/-- Bounded capital along any cofinal positive subsequence suffices. -/
theorem tests_of_cofinal (hμ : Source μ) (pos : ∀ n, 0 < μ (pref α n))
    (h : ∀ S, Semimeasure S → Lower S → ∃ C : ℝ, ∀ N, ∃ n ≥ N, S (pref α n) ≤ C * μ (pref α n)) :
    MuTests μ α := by
  intro U he hb
  let D := fun (i : ℕ) (x : Word) => if ∃ y, U (i+1) y ∧ y <+: x then μ x else 0
  have budget (i) : Demand.Budget (D i) (1 / (2:ℝ)^(i+1)) := extension_budget hμ (hb (i+1))
  have hd : Lower (fun z : ℕ × Word => D z.1 z.2) := by
    obtain ⟨a,ha,hle,hgt⟩ := open_lower hμ he
    exact ⟨fun z => a ((z.1.1+1,z.1.2),z.2), ha.comp (((succ.comp (fst.comp fst)).pair
      (snd.comp fst)).pair snd), fun z => hle (z.1+1,z.2), fun z => hgt (z.1+1,z.2)⟩
  let f := fun i => Demand.fund (D i)
  have hn (i x) : 0 ≤ f i x := (budget i).nn x
  have hs (n) : ∑ i ∈ range n, f i [] ≤ 1 := by
    refine le_trans (b := ∑ i ∈ range n, 1/2/(2:ℝ)^i)
      (sum_le_sum fun i _ => by simpa only [div_div, ← pow_succ'] using (budget i).le []) ?_
    exact ((summable_geometric_two' 1).sum_le_tsum _ fun _ _ => by positivity).trans_eq
      (tsum_geometric_two' 1)
  obtain ⟨summ,semi⟩ := sum_semi f hn (fun i => (budget i).step) hs
  obtain ⟨C,hC⟩ := h _ semi ((Demand.lower hd budget).tsum summ)
  by_contra! bad
  choose n hit using fun i => bad (i+1)
  obtain ⟨m,hm⟩ := exists_nat_gt C
  obtain ⟨N,hN,cap⟩ := hC (∑ i ∈ range m, n i)
  have gain (i) (hi : i ∈ range m) : μ (pref α N) ≤ f i (pref α N) := by
    have le := (single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi).trans hN
    have hx : pref α (n i) <+: pref α N := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
      rw [hd]; unfold pref; rw [List.ofFn_add]; exact List.prefix_append _ _
    have hh : ∃ y, U (i+1) y ∧ y <+: pref α N := ⟨_,hit i,hx⟩
    simpa only [D,if_pos hh] using (budget i).meet (pref α N)
  have hle := (sum_le_sum gain).trans ((summ (pref α N)).sum_le_tsum _ fun i _ => hn _ _)
  exact (mul_lt_mul_of_pos_right hm (pos N)).not_ge (by simpa using hle.trans cap)

namespace FairCoin
noncomputable def law (x : Word) : ℝ := 1 / 2^x.length

theorem source : Source law := by
  let d := fun x : Word => 2^x.length-1
  have hd : Primrec d := nat_sub.comp (prim_pow2.comp list_length) (const 1)
  have h (x : Word) : (d x : ℝ) + 1 = 2^x.length := by
    simp [d,Nat.cast_sub (Nat.two_pow_pos x.length)]
  have e (x : Word) : val (1,d x) = law x := by simp [val,law,h]
  have e' (x : Word) : val (d x,d x) = 1 - law x := by
    unfold val law; dsimp; rw [h]; field_simp; linarith [h x]
  refine ⟨fun x => by unfold law; positivity, by simp [law], fun x => ?_,
    ⟨_,((const 1).pair hd).comp fst,fun x _ => (e x).le,fun x _ h => ⟨0,h.trans_eq (e x).symm⟩⟩,
    ⟨_,(hd.pair hd).comp fst,fun x _ => (e' x).le,fun x _ h => ⟨0,h.trans_eq (e' x).symm⟩⟩⟩
  simp only [law,List.length_append,List.length_singleton,pow_succ]
  field_simp; ring

theorem atomless : Atomless law := by
  intro α
  simpa [law,pref,one_div,inv_pow] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 2⁻¹) (by norm_num))

theorem raw_eq (α : ℕ → Bool) (n : ℕ) : raw law α n = 1/2 := by
  simp only [raw,law,pref,List.length_ofFn,pow_succ]; field_simp
end FairCoin

theorem MuRandom.support (h : MuRandom μ α) (n : ℕ) : 0 < μ (pref α n) := by
  obtain ⟨C,hC,hb⟩ := h _ FairCoin.source.semi FairCoin.source.lower
  exact pos_of_mul_pos_right ((show 0 < FairCoin.law (pref α n) by
    unfold FairCoin.law; positivity).trans_le (hb n)) hC.le

theorem MuRandom.passesTests (hμ : Source μ) (hr : MuRandom μ α) : MuTests μ α := by
  apply tests_of_cofinal hμ hr.support
  intro S hs hl
  obtain ⟨C,_,h⟩ := hr S hs hl
  exact ⟨C,fun N => ⟨N,le_rfl,h N⟩⟩

end UniversalPrior
