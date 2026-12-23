import Scheming.Routing

/-! The four-question table as a corollary of the allocation theorem. -/
namespace Scheming.Mixed
open Finset

def floorTies (n : ℕ) := max (33-n) (max (63-2*n) (90-3*n))

def penalty : Fidelity → ℕ → ℕ
  | .coarse, 27 => 1
  | _, _ => 0

private theorem table (n : ℕ) (hn : 33-n ≤ 7) : balanced (33-n) = floorTies n := by
  let k := 33-n
  have hf : floorTies n = max k (max (2*k-3) (3*k-9)) := by unfold floorTies k; omega
  rw [hf]; change balanced k = _
  change k ≤ 7 at hn; clear_value k; interval_cases k <;> decide +kernel

private theorem benchmark {op : Test T Cell → Prop} {budget : (T → ℕ) → Prop} {k : ℕ}
    (hc : Exact op budget) (mono : ∀ s t, (∀ i, s i ≤ t i) → budget t → budget s)
    (hk : Peak budget k) (n J : ℕ) (p : ℚ)
    (minimum : 33-n ≤ k → IsLeast (plans budget (33-n)) J) :
    Serves op 1 2 n p ↔ 33 ≤ n+k ∧ p ≤ 3/(3+(J:ℚ)) := by
  rw [maximum_pass hc mono (fun s h i => Nat.add_le_add_right ((hk.1 s h).1 i) 2)]
  change (∃ j, IsLeast (plans budget (33-n)) j ∧ p ≤ passRate 3 j) ↔ _
  have rate (j : ℕ) : passRate 3 j = 3/(3+(j:ℚ)) := by norm_num [passRate]
  constructor
  · rintro ⟨j,hj,hp⟩
    obtain ⟨s,hq,he,_⟩ := hj.1
    have le := (hk.1 s hq).2
    rw [hj.unique (minimum (by omega)),rate] at hp; exact ⟨by omega,hp⟩
  · rintro ⟨h,hp⟩; exact ⟨J,minimum (by omega),by rw [rate]; exact hp⟩

theorem diagnostic_throughput (v : Fidelity) (n : ℕ) (p : ℚ) :
    Serves (X := Cell) (Via (block v) 4 .adaptive) 1 2 n p ↔ 33 ≤ n + scans v ∧
      p ≤ 3 / (3 + ((floorTies n + penalty v n : ℕ) : ℚ)) := by
  apply benchmark (partition_exact _ _ _) (routed_mono v 4) (partition_peak v)
  intro hn
  by_cases hp : penalty v n = 0
  · have hk : scans v ≤ 7 := by cases v <;> decide
    rw [hp,add_zero,← table n (hn.trans hk)]
    apply balanced_min
    have ex : v = .coarse → 33-n ≠ 6 := by
      rintro rfl h; rw [show n = 27 by omega] at hp; contradiction
    generalize 33-n = k at hn ex ⊢
    cases v <;> simp only [scans] at hn <;> interval_cases k <;>
      first | exact (ex rfl rfl).elim | (simp only [Fits]; decide +kernel)
  · have he : v = .coarse ∧ n = 27 := by unfold penalty at hp; split at hp <;> simp_all
    obtain ⟨rfl,rfl⟩ := he
    exact pooled_min 3 (by decide)

theorem throughput (m : Mode) (n : ℕ) (p : ℚ) :
    Serves (I := T) (X := Cell) (fun t => Can 4 t m) 1 2 n p ↔
      33 ≤ n + (match m with | .fixed => 4 | .adaptive => 7) ∧ p ≤ 3 / (3 + (floorTies n : ℚ)) := by
  apply benchmark (original_exact 4 m) (fun _ _ h => fits_mono h) (raw_peak m)
  intro hn
  have hk : 33-n ≤ 7 := hn.trans (by cases m <;> decide)
  rw [← table n hk]; apply balanced_min
  generalize 33-n = k at hn ⊢
  cases m <;> dsimp at hn <;> interval_cases k <;> simp only [Fits] <;> decide +kernel
end Scheming.Mixed
