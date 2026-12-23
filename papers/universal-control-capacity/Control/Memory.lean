import Control.Sampling
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Powerset

/-! A clockless stopping machine receives the same tick at every job, with no
inspection feedback. Its only clock is its state. Its designer can randomize
once over the entire machine. At the deadline a strike is compulsory. -/
noncomputable section
namespace Control.Memory
open Finset Classical

variable {m n k : ℕ}

abbrev Machine (m : ℕ) := Fin (m+1) × (Fin (m+1) → Fin (m+1)) × (Fin (m+1) → Bool)

def fires (a : Machine m) (i : ℕ) := a.2.2 (a.2.1^[i] a.1) = true

def strike (n : ℕ) (a : Machine m) :=
  if h : ∃ i, fires a i then min n (Nat.find h) else n

/-- A repeated pre-strike state lets us delete the intervening loop. -/
lemma first_lt (a : Machine m) (h : ∃ i, fires a i) : Nat.find h < m+1 := by
  let f := a.2.1
  have earlier (i j : Fin (Nat.find h + 1)) (lt : i.val < j.val)
      (eq : f^[i.val] a.1 = f^[j.val] a.1) : False := by
    have hj : j.val ≤ Nat.find h := by omega
    have early := Nat.find_min h (show Nat.find h - j.val + i.val < Nat.find h by omega)
    apply early
    unfold fires
    change a.2.2 (f^[Nat.find h - j.val + i.val] a.1) = true
    rw [Function.iterate_add_apply, eq, ← Function.iterate_add_apply, Nat.sub_add_cancel hj]
    exact Nat.find_spec h
  have hi : Function.Injective (fun i : Fin (Nat.find h + 1) => f^[i.val] a.1) := by
    intro i j he
    rcases lt_trichotomy i.val j.val with lt | eq | lt
    · exact (earlier i j lt he).elim
    · exact Fin.ext eq
    · exact (earlier j i lt he.symm).elim
  have hn := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_fin, Fintype.card_fin] at hn
  omega

def reachable (m n : ℕ) := insert n (range (min n (m+1)))

lemma size (m n : ℕ) : (reachable m n).card = min n (m+1) + 1 := by
  simp [reachable, card_insert_of_notMem, Nat.not_lt_of_ge (min_le_left n (m+1))]

lemma inside (i : ℕ) (hi : i ∈ reachable m n) : i ∈ range (n+1) := by
  simp only [reachable, mem_insert, mem_range] at *; omega

lemma possible (n : ℕ) (a : Machine m) : strike n a ∈ reachable m n := by
  unfold strike
  split
  next h =>
    have hs := first_lt a h
    simp only [reachable, mem_insert, mem_range]; omega
  next => exact mem_insert_self _ _

def tick (x : Fin (m+1)) : Fin (m+1) := ⟨x.val - 1, by omega⟩

lemma countdown (x : Fin (m+1)) (i : ℕ) : (tick^[i] x).val = x.val - i := by
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply']; simp only [tick, ih, Nat.sub_sub]

/-- A countdown reaches each early job; a silent machine reaches the deadline. -/
theorem reachable_iff (i : ℕ) : i ∈ reachable m n ↔ ∃ a : Machine m, strike n a = i := by
  constructor
  · intro hi
    simp only [reachable, mem_insert, mem_range] at hi
    rcases hi with rfl | hi
    · exact ⟨(0, id, fun _ => false), by simp [strike, fires]⟩
    let a : Machine m := (⟨i, by omega⟩, tick, fun x => decide (x.val = 0))
    have fire (j : ℕ) : fires a j ↔ i ≤ j := by simp [fires, a, countdown, Nat.sub_eq_zero_iff_le]
    have h : ∃ j, fires a j := ⟨i, (fire i).mpr le_rfl⟩
    have e : Nat.find h = i := by
      rw [Nat.find_eq_iff]
      exact ⟨(fire i).mpr le_rfl, fun j hj => fun hf => (Nat.not_le_of_lt hj) ((fire j).mp hf)⟩
    refine ⟨a, ?_⟩
    rw [strike, dif_pos h, e, min_eq_right (by omega)]
  · rintro ⟨a, rfl⟩; exact possible _ _

abbrev Calendar (n k : ℕ) := {s : Finset ℕ // s ⊆ range (n+1) ∧ s.card ≤ k}

instance : Nonempty (Calendar n k) := ⟨⟨∅, by simp⟩⟩

instance : Finite (Calendar n k) :=
  Finite.of_injective (fun s => (⟨s.val, mem_powerset.mpr s.property.1⟩ : ↥(range (n+1)).powerset))
    fun _ _ h => Subtype.ext (congrArg (fun u : ↥(range (n+1)).powerset => u.val) h)

def caught (s : Finset ℕ) (i : ℕ) : ℝ := if i ∈ s then 1 else 0

abbrev env (m n k : ℕ) (d : Coin ℝ) : ControlEnv ℝ where
  Program := Calendar n k
  Agent := Machine m
  charge s := ⟨n+1, n+1, s.val.card⟩
  score s a := d.val * caught s.val (strike n a)
  range _ _ := by unfold caught; split <;> simp

def budget (m n k : ℕ) (d : Coin ℝ) : PrincipalBudget (env m n k d) := ⟨⟨n+1, n+1, k⟩⟩

abbrev protocols (m n k : ℕ) (d : Coin ℝ) := unrestricted (env m n k d) (budget m n k d)
  fun s => ⟨le_rfl, le_rfl, s.property.2⟩

/-- Every point of a uniform k-subset has the same inclusion probability. -/
private lemma equalize (W : Finset ℕ) (r : ℕ) (hs : W.card = r+1) (hk : k ≤ W.card) :
    ∃ p : Law ℝ ↥(powersetCard k W), ∀ i ∈ W,
      p.avg (fun s => caught s.val i) = (k : ℝ) / W.card := by
  let _ := (powersetCard_nonempty.mpr hk).to_subtype
  obtain ⟨p, hp⟩ := Law.uniform (univ : Finset ↥(powersetCard k W)) univ_nonempty
  refine ⟨p, fun i hi => ?_⟩
  have he : (powersetCard k W).filter (fun s => i ∉ s) = powersetCard k (W.erase i) := by
    ext s; simp only [mem_filter, mem_powersetCard, subset_erase, and_assoc, and_comm]
  have eq : (fun s => caught s i) = fun s => 1 - (if i ∉ s then (1 : ℝ) else 0) := by
    funext s; by_cases h : i ∈ s <;> simp [caught, h]
  rw [hp, card_univ, Fintype.card_coe, sum_coe_sort _ (fun s => caught s i), eq,
    sum_sub_distrib, ← sum_filter, he, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul,
    mul_one, mul_one, card_powersetCard, card_powersetCard, card_erase_of_mem hi, hs, Nat.add_sub_cancel]
  rw [hs] at hk
  have hpos : (0 : ℝ) < Nat.choose (r+1) k := by exact_mod_cast Nat.choose_pos hk
  have e := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_mul_succ_eq r k)
  push_cast [Nat.cast_sub hk] at e ⊢
  field_simp
  linarith only [e]

/-- With M=m+1 states and N=n+1 jobs the effective horizon is min(N,M+1).
This compares all calendars, even ones inspecting unreachable jobs. -/
theorem capacity (m n k : ℕ) (d : Coin ℝ) :
    let L := min n (m+1) + 1
    ControlCapacity _ _ (protocols m n k d) = d.val * ((min k L : ℕ) / (L : ℝ)) := by
  let W := reachable m n
  let L := min n (m+1) + 1
  have hw : W.card = L := size _ _
  have hk : min k L ≤ W.card := hw.symm ▸ min_le_right k L
  obtain ⟨p, hp⟩ := equalize W _ hw hk
  let cal : ↥(powersetCard (min k L) W) → Calendar n k := fun s =>
    ⟨s.val, fun i hi => inside _ ((mem_powersetCard.mp s.property).1 hi),
      (mem_powersetCard.mp s.property).2.le.trans (min_le_left _ _)⟩
  have pick (i : ↥W) := (reachable_iff i.val).mp i.property
  choose attack hat using pick
  let _ : Nonempty ↥W := ⟨⟨n, mem_insert_self _ _⟩⟩
  obtain ⟨q, hq⟩ := Law.uniform (univ : Finset ↥W) univ_nonempty
  apply identify (protocols m n k d) (p.map cal) (q.map attack)
  · intro a
    change d.val * ((min k L : ℕ) / (L : ℝ)) ≤ (p.map cal).avg (fun s => d.val * caught s.val (strike n a))
    simp only [Law.avg_map, cal, Law.scale, hp _ (possible n a), hw, le_refl]
  · intro s
    change (q.map attack).avg (fun a => d.val * caught s.val (strike n a)) ≤ d.val * ((min k L : ℕ) / (L : ℝ))
    simp only [Law.avg_map, hat, Law.scale]
    rw [hq, card_univ, Fintype.card_coe, sum_coe_sort _ (caught s.val), hw]
    unfold caught
    rw [← sum_filter, filter_mem_eq_inter, sum_const, nsmul_eq_mul, mul_one]
    apply mul_le_mul_of_nonneg_left _ d.property.1
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Nat.cast_le.mpr (le_min ((card_le_card inter_subset_right).trans s.property.2)
      ((card_le_card inter_subset_left).trans hw.le))

end Control.Memory
