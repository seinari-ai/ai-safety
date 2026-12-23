import ConvexReports.Moments

/-!
# Recovering average precision and discounted cumulative gain

Discrete summation by parts converts a score of increments into a score of
prefixes up to an outcome offset. We verify the formula on the usual gain
at each rank: a hit contributes the current precision divided by the total
number of hits. The all-zero relevance vector is allowed.
-/

noncomputable section
open Finset Module
open scoped Classical
namespace ConvexReports.Chain

variable {X Y I : Type*} [DecidableEq X]

/-- Discounted gain on adding one item at a time. -/
def run (g : Finset X → X → ℝ) (s : Finset X) : List X → ℝ
  | [] => 0
  | i :: l => g s i + run g (insert i s) l

def drop (d : ℕ → ℝ) (k : ℕ) := d k - d (k+1)

theorem drop_ne {d : ℕ → ℝ} (hd : ∀ k, d (k+1) < d k) (k : ℕ) : drop d k ≠ 0 :=
  (sub_pos.mpr (hd k)).ne'

theorem by_parts {s : Finset X} {l : List X} (h : l.Nodup) (hs : ∀ i ∈ l, i ∉ s)
    (d : ℕ → ℝ) (V : Finset X → ℝ) (g : Finset X → X → ℝ)
    (hg : ∀ t i, i ∉ t → g t i = d (#t+1) * (V (insert i t) - V t)) :
    run g s l = walk (fun t => drop d #t * V t) s l +
      d (#(s ∪ l.toFinset)+1) * V (s ∪ l.toFinset) - d (#s+1) * V s := by
  induction l generalizing s with
  | nil => simp [run,walk]
  | cons i l ih =>
    obtain ⟨hi,h⟩ := List.nodup_cons.mp h
    have hni := hs i (by simp)
    have hs' : ∀ j ∈ l, j ∉ insert i s := fun j hj h' => (mem_insert.mp h').elim
      (fun he => hi (he ▸ hj)) (hs j (List.mem_cons_of_mem _ hj))
    rw [run,walk,hg s i hni,ih h hs']
    simp only [drop,card_insert_of_notMem hni,List.toFinset_cons,insert_union,union_insert]
    ring

variable [Fintype X] [Fintype Y] {P : I → Vector Y} {R : Order X → Vector Y →ₗ[ℝ] ℝ}
    {G : Y → Finset X → X → ℝ}

/-- Standard decision property for an atomwise ranking gain. -/
def best (G : Y → Finset X → X → ℝ) (p : Vector Y) : Set (Order X) :=
  winners fun a => ∑ y, p y * run (G y) ∅ a.val

/-- An offset depending on the outcome but independent of the decision
cancels from all action comparisons. -/
theorem best_eq [DecidableEq Y] (d : ℕ → ℝ) (V : Y → Finset X → ℝ)
    (hR : ∀ (a : Order X) (y : Y), R a (Pi.single y 1) =
      walk (fun s => drop d #s * V y s) ∅ a.val)
    (hG : ∀ y s i, i ∉ s → G y s i = d (#s+1) * (V y (insert i s) - V y s))
    (p : Vector Y) : best G p = Rewards.optimal R p := by
  let C (y : Y) := d (Fintype.card X + 1) * V y univ - d 1 * V y ∅
  have e (a : Order X) (y : Y) : run (G y) ∅ a.val = R a (Pi.single y 1) + C y := by
    have ha := valid.mp a.property
    have hs : a.val.toFinset = univ := by ext i; simp [ha.mem_iff]
    rw [by_parts (ha.nodup_iff.mpr (nodup_toList _)) (by simp) d (V y) _ (hG y),hR]
    simp only [hs,empty_union,card_univ,card_empty,C,zero_add,add_sub_assoc]
  have he (a : Order X) : ∑ y, p y * run (G y) ∅ a.val = R a p + ∑ y, p y * C y := by
    simp_rw [e,mul_add,sum_add_distrib,sum_basis]
  ext a
  simp only [best,Rewards.optimal,winners,Set.mem_ofPred_eq,he,add_le_add_iff_right]

/-- Rank starts at one. Its auxiliary value at zero is chosen for strict
decrease; that value is never evaluated in the gain. -/
def reciprocal (k : ℕ) : ℝ := if k = 0 then 2 else 1 / (k : ℝ)

theorem reciprocal_dec (k : ℕ) : reciprocal (k+1) < reciprocal k := by
  cases k with
  | zero => norm_num [reciprocal]
  | succ k =>
    simp only [reciprocal,Nat.succ_ne_zero,if_false,Nat.cast_add,Nat.cast_one]
    exact one_div_lt_one_div_of_lt (by positivity) (by linarith)

/-- The multiplicative factor on the empty outcome is irrelevant: every
nonempty-order feature of that outcome is zero. -/
def per_hit (n : ℕ) : ℝ := if n = 0 then 1 else (n : ℝ)⁻¹

theorem per_hit_ne (n : ℕ) : per_hit n ≠ 0 := by
  by_cases h : n = 0
  · simp [per_hit,h]
  simp [per_hit,h]

def AP (y s : Finset X) (i : X) : ℝ :=
  if i ∈ y then (#(insert i s ∩ y) : ℝ) / ((#s : ℝ)+1) / (#y : ℝ) else 0

omit [Fintype X] in
theorem AP_increments (y s : Finset X) (i : X) (hi : i ∉ s) :
    AP y s i = reciprocal (#s+1) *
      (polynomial {1,2} per_hit y (insert i s) - polynomial {1,2} per_hit y s) := by
  unfold AP polynomial
  by_cases hy : i ∈ y
  · have hn : #y ≠ 0 := (card_pos.mpr (show y.Nonempty from ⟨i,hy⟩)).ne'
    have hn' : i ∉ s ∩ y := fun e => hi (mem_inter.mp e).1
    rw [if_pos hy,insert_inter_of_mem hy,card_insert_of_notMem hn',
      sum_pair (by decide : 1 ≠ (2:ℕ)),sum_pair (by decide : 1 ≠ (2:ℕ)),
      show (#(s ∩ y)+1).choose 2 = #(s ∩ y) + (#(s ∩ y)).choose 2 by
        simpa only [Nat.choose_one_right] using Nat.choose_succ_succ #(s ∩ y) 1]
    simp only [Nat.choose_one_right,Nat.cast_add,Nat.cast_one,per_hit,if_neg hn,
      reciprocal,Nat.succ_ne_zero,if_false,div_eq_mul_inv]
    ring
  rw [if_neg hy,insert_inter_of_notMem hy,sub_self,mul_zero]

def mapScore (X : Type*) [DecidableEq X] [Fintype X] :=
  binary (X := X) {1,2} per_hit (drop reciprocal)

variable {Q : I → Vector (Finset X)}

theorem map_decision (p : Vector (Finset X)) : best AP p = Rewards.optimal (mapScore X) p :=
  best_eq reciprocal (polynomial {1,2} per_hit) binary_atom AP_increments p

/-- Mean average precision: n + (n choose 2) − 2 coordinates, including
on positive laws with the entire all-orders tie locus removed. -/
theorem map_exact (hn : 2 ≤ Fintype.card X) (hQ : Rewards.Rich Q (mapScore X)) :
    Exact Q (fun i => best AP (Q i)) (Fintype.card X + (Fintype.card X).choose 2 - 2) := by
  have hJ : ∀ j ∈ ({1,2} : Finset ℕ), j ≤ Fintype.card X := by simp; omega
  have h := binary_sharp (drop_ne reciprocal_dec) hJ per_hit_ne hQ
  simp_rw [map_decision]
  simpa only [count,sum_pair (by decide : 1 ≠ (2:ℕ)),Nat.choose_one_right,
    card_pair (by decide : 1 ≠ (2:ℕ)),mapScore] using h

/-- Discounted cumulative gain with an arbitrary nonzero per-size
normalizer, including normalization by the ideal gain. -/
def DCG (u d : ℕ → ℝ) (y s : Finset X) (i : X) : ℝ := if i ∈ y then d (#s+1) * u #y else 0

theorem dcg_decision {u d : ℕ → ℝ} (p : Vector (Finset X)) :
    best (DCG u d) p = Rewards.optimal (binary {1} u (drop d)) p := by
  refine best_eq d (polynomial {1} u) binary_atom (fun y s i hi => ?_) p
  by_cases hy : i ∈ y
  · have hn' : i ∉ s ∩ y := fun e => hi (mem_inter.mp e).1
    simp [DCG,hy,polynomial,insert_inter_of_mem hy,card_insert_of_notMem hn',add_mul]
  simp [DCG,hy,polynomial,insert_inter_of_notMem hy]

theorem dcg_exact (hn : 1 ≤ Fintype.card X) {u d : ℕ → ℝ}
    (hd : ∀ k, d (k+1) < d k) (hu : ∀ k, u k ≠ 0)
    (hQ : Rewards.Rich Q (binary {1} u (drop d))) :
    Exact Q (fun i => best (DCG u d) (Q i)) (Fintype.card X - 1) := by
  simp_rw [dcg_decision]
  simpa only [count,sum_singleton,card_singleton,Nat.choose_one_right] using
    binary_sharp (drop_ne hd) (show ∀ j ∈ ({1} : Finset ℕ), j ≤ Fintype.card X by simpa) hu hQ

end ConvexReports.Chain
