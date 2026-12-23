import Sequential.Advantage

/-!
# Adaptive stopping

Stopping ends the run. Continuing advances to one child or reveals a fresh
fair bit and advances to the chosen child. Terminal rewards and continuation
costs may vary at every observed prefix. At deployment the policy follows one
path; training has to choose the whole contingent policy.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential.Stopping

variable {n : ℕ}

def unitMass (j : ℕ) (s : Fin n) : ℝ := if s.val = j then 1 else 0

theorem mass_le (n j : ℕ) : (∑ s : Fin n, unitMass j s) ≤ 1 := by
  by_cases h : j < n
  · rw [Finset.sum_eq_single (⟨j,h⟩ : Fin n)]
    · simp [unitMass]
    · exact fun s _ hs => if_neg fun he => hs (Fin.ext he)
    · simp
  · rw [Finset.sum_eq_zero (fun s _ => show unitMass j s = 0 from if_neg (by omega))]
    exact zero_le_one

inductive Shape | chain | fork

def child : Shape → ℕ → Bool → ℕ
  | .chain, i, _ => i + 1
  | .fork, i, false => 2*i + 1
  | .fork, i, true => 2*i + 2

def step (b : Shape) (s : Fin n) (a : Bool) (t : Fin n) :=
  if a then (unitMass (child b s.val false) t + unitMass (child b s.val true) t)/2 else 0

theorem edge {b : Shape} {s t : Fin n} {a : Bool} (h : step b s a t ≠ 0) :
    t.val = child b s.val false ∨ t.val = child b s.val true := by
  by_contra! hn
  simp [step,unitMass,hn] at h

def process (b : Shape) (n : ℕ) : MDP (Fin n) Bool where
  depth := Fin.val
  start := unitMass 0
  move := step b
  initial := fun s => by unfold unitMass; split <;> norm_num
  positive := fun s a t => by unfold step unitMass; split_ifs <;> norm_num
  budget := fun s a => by
    cases a
    · simp [step]
    simp only [step,if_true,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib]
    linarith [mass_le n (child b s.val false),mass_le n (child b s.val true)]
  later := fun _ _ _ h => by rcases edge h with he|he <;> cases b <;> simp [child] at he <;> omega

/-- Continuing everywhere reaches each node with positive mass. -/
theorem live (b : Shape) : ∀ t : Fin n, 0 < (process b n).occ (fun _ => true) t := by
  refine by_depth Fin.val (P := fun t : Fin n => 0 < (process b n).occ (fun _ => true) t) ?_
  intro t ih
  let M := process b n
  let π : Fin n → Bool := fun _ => true
  have hh (s) : 0 ≤ M.occ π s * M.move s (π s) t := mul_nonneg (M.nonneg π s) (M.positive _ _ _)
  rw [MDP.flow]
  by_cases ht : t.val = 0
  · exact add_pos_of_pos_of_nonneg (by simp [process,unitMass,ht]) (Finset.sum_nonneg fun s _ => hh s)
  have parent : ∃ s : Fin n, s.val < t.val ∧
      (t.val = child b s.val false ∨ t.val = child b s.val true) := by
    cases b with
    | chain => exact ⟨⟨t.val-1,by omega⟩,by simp [child]; omega⟩
    | fork => exact ⟨⟨(t.val-1)/2,by omega⟩,by simp [child]; omega⟩
  obtain ⟨s,hs,he⟩ := parent
  refine add_pos_of_nonneg_of_pos (M.initial t) (Finset.sum_pos' (fun z _ => hh z)
    ⟨s,Finset.mem_univ _,mul_pos (ih s hs) ?_⟩)
  change 0 < step b s true t
  rcases he with he|he <;> simp only [step,unitMass,he,if_true] <;> split_ifs <;> norm_num

/-- A path that reaches its (k+1)st decision. -/
inductive Visit (b : Shape) (n : ℕ) : ℕ → Fin n → Prop
  | root (s : Fin n) (h : s.val = 0) : Visit b n 0 s
  | next {k s t} (h : Visit b n k s) {a : Bool} (move : step b s a t ≠ 0) : Visit b n (k+1) t

theorem depth {k : ℕ} {s : Fin n} (h : Visit .fork n k s) : 2^k ≤ s.val+1 := by
  induction h with
  | root => simp
  | next _ hm ih =>
    rw [pow_succ]
    rcases edge hm with e|e <;> simp only [child] at e <;> omega

theorem horizon {H k : ℕ} {s : Fin (2^H-1)} (h : Visit .fork _ k s) : k < H := by
  by_contra! hn
  have he : 2^H ≤ 2^k := Nat.pow_le_pow_right (by decide) hn
  have hs := depth h
  omega

theorem chain_horizon {H k : ℕ} {s : Fin H} (h : Visit .chain _ k s) : k < H := by
  have he : k = s.val := by
    induction h with
    | root _ hs => exact hs.symm
    | next _ hm ih => rcases edge hm with e|e <;> simp [child] at e <;> omega
  exact he ▸ s.isLt

theorem cost (b : Shape) (n : ℕ) : Cost (process b n).reward n := by
  have hl (s) : (process b n).live s := ⟨_,live b s⟩
  simpa using (process b n).all_live false hl

theorem contrast (H : ℕ) : Cost (process .chain H).reward H ∧
    Cost (process .fork (2^H-1)).reward (2^H-1) := ⟨cost _ _,cost _ _⟩

end Sequential.Stopping
