import Pure.UniversalPrior.LowerCut
import Pure.UniversalPrior.Mixture

/-! The effective-test presentation of randomness. A test gives a single r.e.
relation on levels and words, with a Kraft bound on every finite subset at
level j. This covers uniformly r.e. prefix-free tests; nesting is unnecessary. -/
namespace UniversalPrior
open Primrec Finset

def PassesTests (α : ℕ → Bool) : Prop :=
  ∀ U : ℕ → Word → Prop, REPred (fun z : ℕ × Word => U z.1 z.2) →
    (∀ j D, List.Nodup D → (∀ x ∈ D, U j x) → paid D [] ≤ 1/(2:ℝ)^j) →
    ∃ j, ∀ n, ¬ U j (pref α n)

/-- Enumerate each member once, at its least accepting witness. Repetitions
in the r.e. presentation must not be charged to the test's budget. -/
private theorem stages {U : ℕ → Word → Prop} (h : REPred (fun z : ℕ × Word => U z.1 z.2)) :
    ∃ D : ℕ → ℕ → List Word, Primrec₂ D ∧ (∀ j s, (D j s).Nodup) ∧
      (∀ j s t, s ≤ t → (D j s).Sublist (D j t)) ∧
      (∀ j x, U j x ↔ ∃ s, x ∈ D j s) := by
  obtain ⟨b,hb,he⟩ := re_iff_prim_witness.mp h
  let a := fun n => (@Encodable.decode (Word × ℕ) _ n).getD default
  have ha : Primrec a := option_getD_default.comp Primrec.decode
  let P := fun (n j : ℕ) => Encodable.encode (a n) = n ∧ b ((j,(a n).1),(a n).2) = true ∧
    ∀ t < (a n).2, ¬ b ((j,(a n).1),t) = true
  have hp : PrimrecRel P := by
    have hx := fst.comp ha
    have ht := snd.comp ha
    have hr : PrimrecRel (fun (t : ℕ) (z : ℕ × ℕ) => ¬ b ((z.2,(a z.1).1),t) = true) :=
      (Primrec.eq.comp (hb.comp (((snd.comp snd).pair (hx.comp (fst.comp snd))).pair fst))
        (const true)).not
    refine (Primrec.eq.comp (Primrec.encode.comp (ha.comp fst)) fst).and <|
      (Primrec.eq.comp (hb.comp ((snd.pair (hx.comp fst)).pair (ht.comp fst))) (const true)).and ?_
    exact (hr.forall_mem_list.comp (list_range.comp (ht.comp fst)) .id).of_eq (by simp)
  classical
  let D := fun j s => ((List.range s).filter (fun n => decide (P n j))).map (fun n => (a n).1)
  refine ⟨D, list_map (hp.listFilter.comp (list_range.comp snd) fst)
    (fst.comp (ha.comp snd)), ?_, ?_, ?_⟩
  · intro j s
    apply List.Nodup.map_on _ (List.nodup_range.filter _)
    intro n hn m hm heq
    obtain ⟨en, bn, tn⟩ := of_decide_eq_true (List.mem_filter.mp hn).2
    obtain ⟨em, bm, tm⟩ := of_decide_eq_true (List.mem_filter.mp hm).2
    have et : (a n).2 = (a m).2 := by
      apply le_antisymm <;> apply le_of_not_gt
      · exact fun lt => tn _ lt (by rwa [heq])
      · exact fun lt => tm _ lt (by rwa [← heq])
    exact en.symm.trans ((congrArg Encodable.encode (Prod.ext heq et)).trans em)
  · exact fun _ _ _ hst => ((List.range_sublist.mpr hst).filter _).map _
  · intro j x
    rw [show U j x ↔ _ from he (j,x)]
    constructor
    · intro hx
      let n := Encodable.encode (x, Nat.find hx)
      have ea : a n = (x, Nat.find hx) := by simp [a,n]
      have hp' : P n j := by
        unfold P
        rw [ea]
        exact ⟨rfl, Nat.find_spec hx, fun _ lt => Nat.find_min hx lt⟩
      exact ⟨n+1, List.mem_map.mpr ⟨n,List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),
        decide_eq_true hp'⟩, congrArg Prod.fst ea⟩⟩
    · rintro ⟨s,hs⟩
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp hs
      exact ⟨_, (of_decide_eq_true (List.mem_filter.mp hn).2).2.1⟩

private theorem paid_mono {D E : List Word} (h : D.Sublist E) (x : Word) : paid D x ≤ paid E x := by
  apply (h.map (cyl x)).sum_le_sum
  intro v hv
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hv
  exact cyl_nn _ _

/-- Failure of all test levels would make the sum of the level capitals
unbounded on the history. Level `i+1` contributes at most `2^(-i-1)` at the root. -/
theorem Random.passesTests {α : ℕ → Bool} (h : Random α) : PassesTests α := by
  intro U he hb
  obtain ⟨D,hD,nd,sub,mem⟩ := stages he
  have budget (i s) : paid (D (i+1) s) [] ≤ 1/(2:ℝ)^(i+1) :=
    hb _ _ (nd _ _) fun x hx => (mem _ x).mpr ⟨_,hx⟩
  obtain ⟨p,hp,hn,ha,hr,hl⟩ := paid_limit (fun i => D (i+1)) (hD.comp (succ.comp fst) snd)
    (fun _ x _ _ le => paid_mono (sub _ _ _ le) x) budget
  have hs (n) : ∑ i ∈ range n, p i [] ≤ 1 := by
    refine le_trans (b := ∑ i ∈ range n, 1/2/(2:ℝ)^i)
      (sum_le_sum fun i _ => by simpa only [div_div, ← pow_succ'] using hr i) ?_
    exact ((summable_geometric_two' 1).sum_le_tsum _ fun _ _ => by positivity).trans_eq
      (tsum_geometric_two' 1)
  obtain ⟨summ,super⟩ := sum_super p hn (fun i x => (ha i x).le) hs
  obtain ⟨C,hC⟩ := h _ super (hp.tsum summ)
  by_contra! bad
  choose n hit using fun i => bad (i+1)
  obtain ⟨m,hm⟩ := exists_nat_gt C
  let N := ∑ i ∈ range m, n i
  have gain (i) (hi : i ∈ range m) : 1 ≤ p i (pref α N) := by
    obtain ⟨s,hx⟩ := (mem _ _).mp (hit i)
    have le : n i ≤ N := single_le_sum (f := n) (fun _ _ => Nat.zero_le _) hi
    have hx' : pref α (n i) <+: pref α N := by
      obtain ⟨d,hd⟩ := Nat.exists_eq_add_of_le le
      rw [hd]; unfold pref; rw [List.ofFn_add]; exact List.prefix_append _ _
    refine le_trans ?_ ((hl i (pref α N)).1 ⟨s,rfl⟩)
    have sub' : [pref α (n i)].Sublist (D (i+1) s) := List.singleton_sublist.mpr hx
    simpa [paid, cyl, hx'] using paid_mono sub' (pref α N)
  have hle := (sum_le_sum gain).trans ((summ (pref α N)).sum_le_tsum _ fun i _ => hn _ _)
  exact hm.not_ge (by simpa using hle.trans (hC N))

end UniversalPrior
