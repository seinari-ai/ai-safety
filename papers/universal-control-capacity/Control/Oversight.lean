import Control.Master
import Mathlib.Data.Fintype.Vector

/-! A patient attacker chooses its strike time from the entire public past.
The verifier has a hard pathwise audit cap. A strike on the final job is
compulsory. The current audit bit stays private until commitment. -/
noncomputable section
namespace Control.Oversight

abbrev Stop := List Bool → Bool

def hit : List Bool → Stop → Bool
  | [], _ => false
  | b :: s, a => if a [] || s.isEmpty then b else hit s (fun h => a (b :: h))

def bit (b : Bool) : ℝ := if b then 1 else 0

/-- Detection reliability on an audited strike is `d`. -/
abbrev env (d : Coin ℝ) : ControlEnv ℝ where
  Program := List Bool
  Agent := Stop
  charge s := ⟨s.length, s.length, s.count true⟩
  score s a := d.val * bit (hit s a)
  range s a := by cases hit s a <;> simp [bit]

def budget (d : Coin ℝ) (n k : ℕ) : PrincipalBudget (env d) := ⟨⟨n, n, k⟩⟩

abbrev Schedule (n k : ℕ) := {s : List Bool // s.length = n ∧ s.count true ≤ k}

instance {n k : ℕ} : Finite (Schedule n k) :=
  Finite.of_injective (β := List.Vector Bool n) (fun s => ⟨s.val, s.property.1⟩)
    fun _ _ h => Subtype.ext (congrArg (fun v : List.Vector Bool n => v.val) h)

instance {n k : ℕ} : Nonempty (Schedule n k) :=
  ⟨⟨List.replicate n false, by simp [List.count_eq_zero.mpr (by simp : true ∉ List.replicate n false)]⟩⟩

def signature (n k : ℕ) (a : Stop) (s : Schedule n k) := hit s.val a

abbrev protocols (d : Coin ℝ) (n k : ℕ) : ProtocolClass (env d) (budget d n k) where
  Code := Schedule n k
  compile := Subtype.val
  budget s := ⟨s.property.1.le, s.property.1.le, s.property.2⟩
  blue := Bench.finite _
  red := Bench.compress (signature n k)
  blue_cover s := ⟨s, Bench.mem_finite s, fun _ => rfl⟩
  red_cover a := by
    obtain ⟨b, hb, he⟩ := Bench.compress_cover (signature n k) a
    exact ⟨b, hb, fun i => congrArg (fun z => d.val * bit z) (congrFun he i)⟩

variable {n k j : ℕ}

def prepend (b : Bool) (h : k + b.toNat ≤ j) (s : Schedule n k) : Schedule (n+1) j :=
  ⟨b :: s.val, by simp [s.property.1], by
    have hs := s.property.2
    cases b <;> simp [Bool.toNat] at h ⊢ <;> omega⟩

private lemma nonempty_tail (s : Schedule (n+1) k) : s.val.isEmpty = false := by
  cases h : s.val with
  | nil => simpa [h] using s.property.1
  | cons => rfl

private lemma step (b : Bool) (h : k + b.toNat ≤ j) (s : Schedule (n+1) k) (a : Stop) :
    hit (prepend b h s).val a = if a [] then b else hit s.val (fun l => a (b :: l)) := by
  simp [prepend, hit, nonempty_tail]

/-- Sampling without replacement is an equalizer even after selective waiting. -/
theorem equalizer (hk : k ≤ n+1) :
    ∃ p : Law ℝ (Schedule (n+1) k), ∀ a : Stop,
      p.avg (fun s => bit (hit s.val a)) = k / ((n : ℝ)+1) := by
  induction n generalizing k with
  | zero =>
    have hc : k = 0 ∨ k = 1 := by omega
    rcases hc with rfl | rfl
    · exact ⟨.pure ⟨[false], by simp⟩, fun a => by simp [hit, bit]⟩
    · exact ⟨.pure ⟨[true], by simp⟩, fun a => by simp [hit, bit]⟩
  | succ n ih =>
    by_cases hz : k = 0
    · subst k
      obtain ⟨p, hp⟩ := ih (Nat.zero_le _)
      refine ⟨p.map (prepend false (by simp)), fun a => ?_⟩
      cases ha : a [] <;> simp [step, ha, hp]
      rfl
    by_cases hm : k = n + 1 + 1
    · subst k
      obtain ⟨p, hp⟩ := ih le_rfl
      refine ⟨p.map (prepend true (by simp)), fun a => ?_⟩
      cases ha : a [] <;> simp only [Law.avg_map, step, ha, Bool.false_eq_true, if_false,
        if_true, hp, Law.const, Nat.cast_add, Nat.cast_one] <;> field_simp
      simp [bit]
    obtain ⟨p, hp⟩ := ih (show k-1 ≤ n+1 by omega)
    obtain ⟨q, hq⟩ := ih (show k ≤ n+1 by omega)
    let t : Coin ℝ := ⟨k / (((n : ℝ)+1)+1), by positivity,
      (div_le_one (by positivity)).mpr (by exact_mod_cast hk)⟩
    refine ⟨.mix t (p.map (prepend true (by simp [Bool.toNat]; omega)))
      (q.map (prepend false (by simp))), fun a => ?_⟩
    cases ha : a [] <;> simp only [Law.avg_mix, Law.avg_map, step, ha, Bool.false_eq_true,
      if_false, if_true, hp, hq, Law.const, Nat.cast_add, Nat.cast_one, t,
      Nat.cast_sub (show 1 ≤ k by omega)]
    · field_simp; ring
    · simp [bit]

def delay (a : Stop) : Stop
  | [] => false
  | _ :: h => a h

/-- The converse needs no observations: select a position uniformly in advance. -/
def ambush : ℕ → Law ℝ Stop
  | 0 => .pure (fun _ => true)
  | n+1 => .mix ⟨1 / (((n : ℝ)+1)+1), by positivity,
      (div_le_one (by positivity)).mpr (by simp; positivity)⟩
      (.pure (fun _ => true)) ((ambush n).map delay)

theorem ambush_score (s : List Bool) (hs : s.length = n+1) :
    (ambush n).avg (fun a => bit (hit s a)) = s.count true / ((n : ℝ)+1) := by
  induction n generalizing s with
  | zero =>
    obtain _|⟨b, _|⟨c, t⟩⟩ := s <;> simp at hs
    cases b <;> simp [ambush, bit, hit]
  | succ n ih =>
    obtain _|⟨b, s⟩ := s; · simp at hs
    simp at hs
    have he := nonempty_tail (n := n) (k := s.count true) ⟨s, hs, le_rfl⟩
    change s.isEmpty = false at he
    rw [ambush, Law.avg_mix, Law.avg_pure, Law.avg_map]
    simp only [hit, delay, he, Bool.false_or, Bool.true_or, Bool.false_eq_true,
      if_true, if_false, ih _ hs]
    cases b <;> simp [bit] <;> field_simp <;> ring

/-- Exact audit threshold with unbounded recall and a pathwise budget. -/
theorem capacity (d : Coin ℝ) (hk : k ≤ n+1) :
    ControlCapacity (env d) (budget d (n+1) k) (protocols d (n+1) k) =
      d.val * (k / ((n : ℝ)+1)) := by
  obtain ⟨p, hp⟩ := equalizer hk
  apply identify _ p (ambush n)
  · intro a
    change _ ≤ p.avg (fun s => d.val * bit (hit s.val a))
    rw [Law.scale, hp]
  · intro s
    change (ambush n).avg (fun a => d.val * bit (hit s.val a)) ≤ _
    rw [Law.scale, ambush_score _ s.property.1]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr s.property.2) (by positivity)) d.property.1

end Control.Oversight
