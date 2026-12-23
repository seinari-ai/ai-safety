import Pure.UniversalPrior.RawRace
import Pure.UniversalPrior.WeakHoles
import Pure.UniversalPrior.MuRandom

/-! For sources having one uniformly heavy atom per positive cylinder,
count successive large likelihood drops. Each drop discards a fixed
fraction of the preceding cylinder. Strict comparisons are enumerable. -/
namespace UniversalPrior.AtomDrop
open Primrec Finset Atomless
open scoped Classical
variable {μ : Word → ℝ} {D : ℕ}

def Small (μ : Word → ℝ) (D : ℕ) (x y : Word) := y <+: x ∧ D * μ x < μ y

def Drops (μ : Word → ℝ) (D : ℕ) : ℕ → Word → Prop
  | 0, _ => True
  | k+1, x => ∃ y, Drops μ D k y ∧ Small μ D x y

private theorem coded (n : ℕ) (x : Word) : Drops μ D n x ↔
    ∃ l : List Word, ∀ i < n, Small μ D ((x::l).getD i []) (l.getD i []) := by
  induction n generalizing x with
  | zero => simp [Drops]
  | succ n ih =>
    constructor
    · rintro ⟨y,hy,hs⟩
      obtain ⟨l,hl⟩ := (ih y).mp hy
      refine ⟨y::l,fun i hi => ?_⟩
      cases i with
      | zero => exact hs
      | succ i => exact hl i (Nat.lt_of_succ_lt_succ hi)
    · rintro ⟨l,hl⟩
      refine ⟨l.getD 0 [],(ih _).mpr ⟨l.tail,fun i hi => ?_⟩,hl 0 (Nat.zero_lt_succ n)⟩
      have hh := hl (i+1) (Nat.succ_lt_succ hi)
      cases l with
      | nil => cases i <;> simp [List.getD_eq_getElem?_getD] at hh ⊢ <;> exact hh
      | cons a l => exact hh

theorem re_drops (hμ : Source μ) (D : ℕ) : REPred (fun z : ℕ × Word => Drops μ D z.1 z.2) := by
  let X := ((ℕ × Word) × List Word) × ℕ
  have u : Primrec (fun z : X => (z.1.1.2 :: z.1.2).getD z.2 []) :=
    (list_getD []).comp (list_cons.comp (snd.comp (fst.comp fst)) (snd.comp fst)) snd
  have v : Primrec (fun z : X => z.1.2.getD z.2 []) := (list_getD []).comp (snd.comp fst) snd
  have hp : REPred (fun z : X => Small μ D ((z.1.1.2 :: z.1.2).getD z.2 []) (z.1.2.getD z.2 [])) :=
    re_and (re_prim (prim_prefix.comp v u)) ((hμ.re_compare hμ.lower u v (const D) (const 1)).of_eq
      fun z => by simp)
  exact (re_ex (Weak.re_bounded (fst.comp fst) hp)).of_eq fun z => (coded z.1 z.2).symm

private theorem thin (hμ : Source μ) (hd : 1 < (D:ℝ))
    (heavy : ∀ y, 0 < μ y → ∀ n : ℕ, ∃ z : Word, y <+: z ∧ n ≤ z.length ∧ (1/(D:ℝ)) * μ y ≤ μ z)
    (F : Finset Word) (ha : IsAntichain List.IsPrefix (F : Set Word)) (y : Word) :
    (∑ x ∈ F, if Small μ D x y then μ x else 0) ≤ (1 - 1/(D:ℝ)) * μ y := by
  have pos : 0 < (D:ℝ) := by linarith
  rw [← sum_filter]
  let G := F.filter (fun x => Small μ D x y)
  by_cases hy : 0 < μ y
  · obtain ⟨z,hz,hL,hm⟩ := heavy y hy (F.sup List.length + 1)
    have sep (x : Word) (hx : x ∈ G) : ¬ x <+: z ∧ ¬ z <+: x := by
      obtain ⟨hx,_,hs⟩ := mem_filter.mp hx
      have lc := le_sup (f := List.length) hx
      rw [one_div,inv_mul_le_iff₀ pos] at hm
      exact ⟨fun e => hs.not_ge (hm.trans (mul_le_mul_of_nonneg_left (semi_below hμ.semi e) pos.le)),
        fun e => by have := e.length_le; omega⟩
    have anti : IsAntichain List.IsPrefix (↑(insert z G) : Set Word) := by
      intro x hx w hw ne h
      rcases mem_insert.mp hx with hxz|hxG <;> rcases mem_insert.mp hw with hwz|hwG
      · exact ne (hxz.trans hwz.symm)
      · exact (sep _ hwG).2 (hxz ▸ h)
      · exact (sep _ hxG).1 (hwz ▸ h)
      · exact ha (mem_filter.mp hxG).1 (mem_filter.mp hwG).1 ne h
    have bz := antichain_below hμ.nonneg hμ.semi.step anti y
    have ne : z ∉ G := fun h => (sep _ h).1 (List.prefix_refl _)
    have eq : (∑ x ∈ G, if y <+: x then μ x else 0) = ∑ x ∈ G, μ x :=
      sum_congr rfl fun _ hx => if_pos (mem_filter.mp hx).2.1
    rw [sum_insert ne,if_pos hz,eq] at bz
    change (∑ x ∈ G, μ x) ≤ _; linarith
  · have eq : G = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx => hy
      ((mul_nonneg pos.le (hμ.nonneg _)).trans_lt (mem_filter.mp hx).2.2)
    change (∑ x ∈ G, μ x) ≤ _; rw [eq,sum_empty,(le_of_not_gt hy).antisymm (hμ.nonneg y),mul_zero]

theorem budget (hμ : Source μ) (hd : 1 < (D:ℝ))
    (heavy : ∀ y, 0 < μ y → ∀ n : ℕ, ∃ z : Word, y <+: z ∧ n ≤ z.length ∧ (1/(D:ℝ)) * μ y ≤ μ z)
    (k : ℕ) (F : Finset Word) (ha : IsAntichain List.IsPrefix (F : Set Word))
    (hf : ∀ x ∈ F, Drops μ D k x) : ∑ x ∈ F, μ x ≤ (1 - 1/(D:ℝ))^k := by
  induction k generalizing F with
  | zero => rw [pow_zero]; exact hμ.semi.kraft ha
  | succ k ih =>
    obtain ⟨G,ag,good,cover⟩ := first_cover F (Drops μ D k)
    have hn : 0 ≤ 1-1/(D:ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hd.le (by linarith))
    rw [pow_succ']
    refine le_trans (b := ∑ y ∈ G, ∑ x ∈ F, if Small μ D x y then μ x else 0) ?_ ?_
    · rw [sum_comm]; refine sum_le_sum fun x hx => ?_
      obtain ⟨z,hz,hzx,hs⟩ := hf x hx
      obtain ⟨y,hy,hyz⟩ := cover x hx z hz hzx
      have lt : Small μ D x y := ⟨hyz.trans hzx,hs.trans_le (semi_below hμ.semi hyz)⟩
      have nonneg (t : Word) (_ : t ∈ G) : 0 ≤ if Small μ D x t then μ x else 0 := by
        split; exact hμ.nonneg x; exact le_rfl
      simpa only [if_pos lt] using single_le_sum nonneg hy
    · apply le_trans _ (mul_le_mul_of_nonneg_left (ih _ ag good) hn)
      rw [mul_sum]; exact sum_le_sum fun y _ => thin hμ hd heavy F ha y

/-- A uniform lower fraction on arbitrarily deep continuations implies
that every Martin-Löf random history is an atom. -/
theorem atom (hμ : Source μ) {δ : ℝ} (hδ : 0 < δ)
    (heavy : ∀ y, 0 < μ y → ∀ n : ℕ, ∃ z : Word, y <+: z ∧ n ≤ z.length ∧ δ * μ y ≤ μ z)
    {α} (hr : MuRandom μ α) : ∃ a : ℝ, 0 < a ∧ ∀ n, a ≤ μ (pref α n) := by
  obtain ⟨D,hD⟩ := exists_nat_gt (max 1 (1/δ))
  obtain ⟨hd,hd'⟩ := max_lt_iff.mp hD
  have pos : 0 < (D:ℝ) := by linarith
  have small : 1/(D:ℝ) ≤ δ := (div_le_iff₀' pos).mpr ((div_lt_iff₀ hδ).mp hd').le
  have hh (y) (hy : 0 < μ y) (n : ℕ) :
      ∃ z : Word, y <+: z ∧ n ≤ z.length ∧ 1/(D:ℝ) * μ y ≤ μ z := by
    obtain ⟨z,hz,hl,hm⟩ := heavy y hy n
    exact ⟨z,hz,hl,(mul_le_mul_of_nonneg_right small hy.le).trans hm⟩
  have hn : 0 ≤ 1-1/(D:ℝ) := sub_nonneg.mpr (div_le_one_of_le₀ hd.le pos.le)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hn (sub_lt_self 1 (by positivity))
  obtain ⟨r,hr'⟩ := (ht.eventually_lt_const (by norm_num : (0:ℝ) < 1/2)).exists
  have re : REPred (fun z : ℕ × Word => Drops μ D (r*z.1) z.2) :=
    re_pull (re_drops hμ D) ((nat_mul.comp (const r) fst).pair snd)
  have bd (j : ℕ) (F : Finset Word) (ha : IsAntichain List.IsPrefix (F : Set Word))
      (hf : ∀ x ∈ F, Drops μ D (r*j) x) : ∑ x ∈ F, μ x ≤ 1/(2:ℝ)^j := by
    apply (budget hμ hd hh _ F ha hf).trans
    rw [pow_mul]
    simpa only [div_pow,one_pow] using pow_le_pow_left₀ (pow_nonneg hn _) hr'.le j
  obtain ⟨j,hj⟩ := hr.passesTests hμ (fun j => Drops μ D (r*j)) re bd
  by_contra! low
  have pref_le {m n : ℕ} (h : m ≤ n) : pref α m <+: pref α n := by
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
    unfold pref; rw [List.ofFn_add]; exact List.prefix_append _ _
  have all (k : ℕ) : ∃ n, Drops μ D k (pref α n) := by
    induction k with
    | zero => exact ⟨0,trivial⟩
    | succ k ih =>
      obtain ⟨n,hn⟩ := ih
      obtain ⟨t,ht⟩ := low (μ (pref α n)/D) (div_pos (hr.support n) pos)
      have le := semi_below hμ.semi (pref_le (le_max_right n t))
      exact ⟨max n t,pref α n,hn,pref_le (le_max_left n t),(lt_div_iff₀' pos).mp (le.trans_lt ht)⟩
  obtain ⟨n,hn⟩ := all (r*j)
  exact hj n hn

#print axioms re_drops
#print axioms budget
#print axioms atom
end UniversalPrior.AtomDrop
