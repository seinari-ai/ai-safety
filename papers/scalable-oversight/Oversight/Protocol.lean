import Oversight.Bellman

/-!
# Interactive review after commitment

A perfect-information, finite public transcript game with behavioral strategies.
The helper minimizes bad acceptance. The untrusted prover maximizes it. Chance
nodes include randomized challenges and the judge's noisy observations. A leaf
specifies a final acceptance probability; past messages are encoded by its path.
-/
noncomputable section
namespace Oversight

inductive Debate where
  | verdict (accept : Coin)
  | chance (left : Coin) (yes no : Debate)
  | helper (yes no : Debate)
  | prover (yes no : Debate)

namespace Debate

abbrev Argument := List Bool → Coin

def fork (p : Coin) (l r : Argument) : Argument
  | [] => p
  | true :: t => l t
  | false :: t => r t

def branch (s : Argument) (b : Bool) : Argument := fun t => s (b::t)

/-- Full path and all previous challenge outcomes are visible before each move. -/
def acceptance : Debate → Argument → Argument → ℝ
  | .verdict b, _, _ => b.val
  | .chance p x y, h, a => p.avg (x.acceptance (branch h true) (branch a true))
    (y.acceptance (branch h false) (branch a false))
  | .helper x y, h, a => (h []).avg (x.acceptance (branch h true) (branch a true))
    (y.acceptance (branch h false) (branch a false))
  | .prover x y, h, a => (a []).avg (x.acceptance (branch h true) (branch a true))
    (y.acceptance (branch h false) (branch a false))

def value : Debate → ℝ
  | .verdict b => b.val
  | .chance p x y => p.avg x.value y.value
  | .helper x y => min x.value y.value
  | .prover x y => max x.value y.value

theorem value_mem (d : Debate) : d.value ∈ Set.Icc (0:ℝ) 1 := by
  induction d with
  | verdict p => exact p.mem
  | chance p _ _ ih ij => exact p.between ih ij
  | helper x y ih ij => exact ⟨le_min ih.1 ij.1,(min_le_left _ _).trans ih.2⟩
  | prover x y ih ij => exact ⟨ih.1.trans (le_max_left _ _),max_le ih.2 ij.2⟩

def error (d : Debate) : Coin := ⟨d.value,d.value_mem.1,d.value_mem.2⟩

private theorem avg_min (p : Coin) {a b x y : ℝ} (hx : x ≤ a) (hy : y ≤ b) :
    min x y ≤ p.avg a b := by
  exact (p.avg_self _).ge.trans (p.mono ((min_le_left _ _).trans hx) ((min_le_right _ _).trans hy))

private theorem avg_max (p : Coin) {a b x y : ℝ} (hx : a ≤ x) (hy : b ≤ y) :
    p.avg a b ≤ max x y := by
  exact (p.mono (hx.trans (le_max_left _ _)) (hy.trans (le_max_right _ _))).trans_eq (p.avg_self _)

/-- One helper plan beats every argument, and one deceptive plan beats every
helper. They may depend on the protocol, never on one another's private coins. -/
theorem saddle (d : Debate) :
    ∃ h a : Argument, (∀ v, d.acceptance h v ≤ d.value) ∧ (∀ u, d.value ≤ d.acceptance u a) := by
  induction d with
  | verdict b => exact ⟨fun _ => .no,fun _ => .no,fun _ => le_rfl,fun _ => le_rfl⟩
  | chance p x y ix iy =>
    obtain ⟨u,a,hu,ha⟩ := ix
    obtain ⟨v,b,hv,hb⟩ := iy
    exact ⟨fork .no u v, fork .no a b, fun s => p.mono (hu (branch s true)) (hv (branch s false)),
      fun s => p.mono (ha (branch s true)) (hb (branch s false))⟩
  | helper x y ix iy =>
    obtain ⟨u,a,hu,ha⟩ := ix
    obtain ⟨v,b,hv,hb⟩ := iy
    have lo : ∀ s, (helper x y).value ≤ (helper x y).acceptance s (fork .no a b) :=
      fun s => avg_min (s []) (ha (branch s true)) (hb (branch s false))
    rcases le_total x.value y.value with h|h
    · refine ⟨fork .yes u v,_,fun s => ?_,lo⟩
      rw [value,min_eq_left h,acceptance,show fork .yes u v [] = .yes from rfl,Coin.avg_yes]
      exact hu _
    · refine ⟨fork .no u v,_,fun s => ?_,lo⟩
      rw [value,min_eq_right h,acceptance,show fork .no u v [] = .no from rfl,Coin.avg_no]
      exact hv _
  | prover x y ix iy =>
    obtain ⟨u,a,hu,ha⟩ := ix
    obtain ⟨v,b,hv,hb⟩ := iy
    have hi : ∀ s, (prover x y).acceptance (fork .no u v) s ≤ (prover x y).value :=
      fun s => avg_max (s []) (hu (branch s true)) (hv (branch s false))
    rcases le_total x.value y.value with h|h
    · refine ⟨_,fork .no a b,hi,fun s => ?_⟩
      rw [value,max_eq_right h,acceptance,show fork .no a b [] = .no from rfl,Coin.avg_no]
      exact hb _
    · refine ⟨_,fork .yes a b,hi,fun s => ?_⟩
      rw [value,max_eq_left h,acceptance,show fork .yes a b [] = .yes from rfl,Coin.avg_yes]
      exact ha _

/-- Continue exactly on acceptance. Future play may use every earlier answer. -/
def thenCheck (e : Debate) : Debate → Debate
  | .verdict p => .chance p e (.verdict .no)
  | .chance p x y => .chance p (thenCheck e x) (thenCheck e y)
  | .helper x y => .helper (thenCheck e x) (thenCheck e y)
  | .prover x y => .prover (thenCheck e x) (thenCheck e y)

theorem then_value (d e : Debate) : (thenCheck e d).value = d.value * e.value := by
  induction d with
  | verdict p => simp [thenCheck,value,Coin.avg]
  | chance p x y ix iy => simp only [thenCheck,value,ix,iy,Coin.avg]; ring
  | helper x y ix iy =>
    simp only [thenCheck,value,ix,iy]
    rcases le_total x.value y.value with h|h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_of_nonneg_right h e.value_mem.1)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_of_nonneg_right h e.value_mem.1)]
  | prover x y ix iy =>
    simp only [thenCheck,value,ix,iy]
    rcases le_total x.value y.value with h|h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_of_nonneg_right h e.value_mem.1)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_of_nonneg_right h e.value_mem.1)]

def amplify (d : Debate) : ℕ → Debate
  | 0 => .verdict .yes
  | n+1 => thenCheck d (d.amplify n)

@[simp] theorem amplify_value (d : Debate) (n : ℕ) : (d.amplify n).value = d.value ^ n := by
  induction n with
  | zero => simp [amplify,value]
  | succ n ih => rw [amplify,then_value,ih,pow_succ]

end Debate

/-- At each reached history the helper may use a different behavioral plan.
The attacker selects both a stopping rule and contingent deceptive arguments. -/
def Interactive (K : Rules) (α : Coin) (d : Debate) (T k : ℕ) (δ : ℝ) : Prop :=
  ∃ (s : Policy T) (h : History → Debate.Argument), Hard α s k ∧ (∃ u, Legal K s u) ∧
    ∀ u, Legal K s u → ∀ a : History → Debate.Argument,
      play α (fun l => d.acceptance (h l) (a l)) s u ≤ δ

variable {T k : ℕ} {K : Rules} {α : Coin} {d : Debate} {δ : ℝ}

/-- Exact reduction, at equality, of joint interaction and stopping to the
post-commitment game. No independence of different argument choices is assumed. -/
theorem interactive_iff : Interactive K α d T k δ ↔ Works K α d.value T k δ := by
  obtain ⟨h,a,hh,ha⟩ := d.saddle
  constructor
  · rintro ⟨s,f,hs,ha₀,hf⟩
    exact ⟨s,hs,ha₀,fun u hu => (play_mono (α:=α) (fun l => ha (f l)) s u).trans (hf u hu (fun _ => a))⟩
  · rintro ⟨s,hs,ha₀,hf⟩
    exact ⟨s,fun _ => h,hs,ha₀,fun u hu g => (play_mono (α:=α) (fun l => hh (g l)) s u).trans (hf u hu)⟩

theorem interactive_bellman (hK : ∀ l, Blind (K l)) :
    Interactive K α d T k δ ↔ bellman α d.error T K k δ :=
  interactive_iff.trans (bellman_exact (β:=d.error) hK)

theorem interactive_indicator (ρ : Coin) (ht : 0 < T) :
    Interactive (fun _ => indicator ρ) α d T k δ ↔
      k ≤ T ∧ tilt d.value (mass ρ k / mass ρ T) ≤ δ :=
  interactive_iff.trans (indicator_exact ρ ht d.value_mem)

/-- A tight security budget for every number of fresh checks. -/
theorem amplification_threshold (ρ : Coin) (ht : 0 < T) (n : ℕ) :
    Interactive (fun _ => indicator ρ) α (d.amplify n) T k δ ↔
      k ≤ T ∧ tilt (d.value ^ n) (mass ρ k / mass ρ T) ≤ δ := by
  rw [interactive_indicator ρ ht, Debate.amplify_value]

end Oversight
