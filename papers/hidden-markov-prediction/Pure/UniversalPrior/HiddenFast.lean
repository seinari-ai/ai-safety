import Pure.UniversalPrior.HiddenLaw
import Pure.UniversalPrior.HiddenLevels
import Pure.UniversalPrior.LowerCut

/-! For normalized finite rows, uniform lower names and total computable
fast Cauchy names give identical families. No modulus on the offers is needed. -/
namespace UniversalPrior.Hidden
open Primrec Filter Finset Atomless
open scoped Classical Topology
variable {X S : Type} [Primcodable X] [Primcodable S] [Fintype S]

def Fast (f : X → ℝ) : Prop := ∃ a : X × ℕ → Q, Computable a ∧
  ∀ x k, |val (a (x,k)) - f x| ≤ 1 / (2:ℝ)^k

private def tol (k : ℕ) : Q := (1,2^k-1)
private theorem prim_tol : Primrec tol := (const 1).pair (nat_sub.comp prim_pow2 (const 1))
private theorem tol_eq (k : ℕ) : val (tol k) = 1 / (2:ℝ)^k := by
  have h : 1 ≤ (2:ℕ)^k := Nat.one_le_pow k 2 (by decide)
  simp [val,tol,Nat.cast_sub h]

private theorem pull {Y : Type} [Primcodable Y] {p : X → Prop} (hp : PrimrecPred p)
    {a : Y → X} (ha : Computable a) : ComputablePred (fun z => p (a z)) := by
  obtain ⟨d,c⟩ := hp.computablePred
  exact ⟨fun z => d (a z),c.comp ha⟩

private theorem cut_test (a : ℕ → ℝ) (x u v : ℝ) (err : ∀ k, |a k - x| ≤ 1 / (2:ℝ)^k) :
    (∃ k, u + 1 / (2:ℝ)^k < a k + v) ↔ u - v < x := by
  constructor
  · rintro ⟨k,hk⟩; linarith [(abs_le.mp (err k)).2]
  · intro he
    have ht : Tendsto (fun k : ℕ => 1 / (2:ℝ)^k) atTop (𝓝 0) := by
      simp_rw [one_div,← inv_pow]; exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    obtain ⟨k,hk⟩ := (ht.eventually_lt_const (show 0 < (x-(u-v))/2 by linarith)).exists
    exact ⟨k,by linarith [(abs_le.mp (err k)).1]⟩

/-- Computable signed-cut tests from two-sided approximations. -/
theorem Fast.lower {f : X → ℝ} (h : Fast f) (hn : ∀ x, 0 ≤ f x) : Lower f := by
  obtain ⟨a,ha,err⟩ := h
  apply (lower_iff_cut hn).mpr
  let T := (X × Q × Q) × ℕ
  let f (z : T) := (a (z.1.1,z.2),z.1.2,z.2)
  have hf : Computable f := (ha.comp ((fst.comp fst).pair snd).to_comp).pair
    (((snd.comp fst).pair snd).to_comp)
  have test : PrimrecPred (fun z : Q × (Q × Q) × ℕ =>
      ¬ val (qadd z.1 z.2.1.2) ≤ val (qadd z.2.1.1 (tol z.2.2))) :=
    (prim_val_le.comp (prim_qadd.comp fst (snd.comp (fst.comp snd)))
      (prim_qadd.comp (fst.comp (fst.comp snd)) (prim_tol.comp (snd.comp snd)))).not
  refine (re_ex (pull test hf).to_re).of_eq fun z => ?_
  simp only [not_le,f,val_qadd,tol_eq]
  exact cut_test (fun k => val (a (z.1,k))) _ _ _ (err z.1)

/-- Search for a lower row whose missing mass is below the requested
precision. The row sum gives one simultaneous certificate for every entry. -/
theorem fast_iff_lower (f : X × S → ℝ) (hn : ∀ z, 0 ≤ f z) (row : ∀ x, ∑ s, f (x,s) = 1) :
    Fast f ↔ Lower f := by
  refine ⟨fun h => h.lower hn,?_⟩
  intro h
  obtain ⟨a,ha,conv⟩ := Oracle.lower_sequence h
  have hq (s : S) : Primrec (fun z : X × ℕ => a ((z.1,s),z.2)) :=
    ha.comp ((fst.pair (const s)).pair snd)
  obtain ⟨q,hq,eq⟩ := plus hq univ
  let P (z : X × ℕ) (n : ℕ) := ¬ val (qadd (q (z.1,n)) (tol z.2)) ≤ val (1,0)
  have hp : PrimrecPred (fun z : (X × ℕ) × ℕ => P z.1 z.2) :=
    (prim_val_le.comp (prim_qadd.comp (hq.comp ((fst.comp fst).pair snd)) (prim_tol.comp (snd.comp fst)))
      (const (1,0))).not
  have one : val (1,0) = 1 := by simp [val]
  have ex (z : X × ℕ) : ∃ n, P z n := by
    have ht : Tendsto (fun n => val (q (z.1,n))) atTop (𝓝 1) := by
      simp_rw [eq,← row z.1]; exact tendsto_finsetSum _ fun s _ => (conv (z.1,s)).2
    obtain ⟨n,e⟩ := (ht.eventually_const_lt (show 1 - val (tol z.2) < 1 by rw [tol_eq]; exact sub_lt_self _ (by positivity))).exists
    exact ⟨n,by unfold P; rw [val_qadd,one]; linarith⟩
  have choose := Computable.find (P := P) hp.computablePred ex
  refine ⟨_,ha.to_comp.comp (fst.to_comp.pair (choose.comp ((fst.comp fst).pair snd).to_comp)),?_⟩
  rintro ⟨x,s⟩ k
  let n := Nat.find (ex (x,k))
  have e : P (x,k) n := Nat.find_spec _
  simp only [P,not_le,val_qadd,one,eq,tol_eq] at e
  have le := single_le_sum (f := fun t => f (x,t) - val (a ((x,t),n)))
    (fun t _ => sub_nonneg.mpr ((conv (x,t)).1 n)) (mem_univ s)
  rw [sum_sub_distrib,row] at le
  change |val (a ((x,s),n)) - f (x,s)| ≤ _
  rw [abs_of_nonpos (sub_nonpos.mpr ((conv (x,s)).1 n))]
  linarith

/-- Total Cauchy names in the indexing convention used for the support
and threshold theorems. Reassociate indices to sum a single transition row. -/
theorem fast_family (c : X → Chain S) :
    (Fast (fun z : X × S => (c z.1).initial z.2) ∧
    Fast (fun z : X × S × Bool × S => (c z.1).step z.2.1 z.2.2.1 z.2.2.2)) ↔
    (Lower (fun z : X × S => (c z.1).initial z.2) ∧
    Lower (fun z : X × S × Bool × S => (c z.1).step z.2.1 z.2.2.1 z.2.2.2)) := by
  rw [fast_iff_lower _ (fun z => init_nonneg (c z.1) z.2) (fun x => (c x).init_sum)]
  apply and_congr_right'; refine ⟨fun h => h.lower (fun z => step_nonneg _ _ _ _),?_⟩
  intro h
  let T := (X × S) × Bool × S
  let f (z : T) := (c z.1.1).step z.1.2 z.2.1 z.2.2
  have l : Lower f := h.pull ((fst.comp fst).pair ((snd.comp fst).pair snd))
  have r (x : X × S) : ∑ s, f (x,s) = 1 := by rw [Fintype.sum_prod_type]; exact (c x.1).sum x.2
  obtain ⟨a,ha,e⟩ := (fast_iff_lower f (fun _ => step_nonneg _ _ _ _) r).mpr l
  refine ⟨_,ha.comp ((((fst.comp fst).pair (fst.comp (snd.comp fst))).pair
      (snd.comp (snd.comp fst))).pair snd).to_comp,fun z k => ?_⟩
  exact e ((z.1,z.2.1),z.2.2) k

#print axioms fast_iff_lower
#print axioms fast_family
end UniversalPrior.Hidden
