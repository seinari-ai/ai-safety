import ThreatOrSecondChance.PartialId

/-!
# 2×2 Factorial Separation, Anticipation–Substitution Paradox, and Root-Only Unidentifiability

Formalizes:
1. Theorem C: Exact 2×2 factorial decomposition of the coupled AM-Bench contrast
   `p11 - p00 = Δ_{T|0} + Δ_{E|0} + I = Δ_{T|0} + Δ_{E|1}`.
2. Theorem D1: Anticipation–substitution paradox in two-turn logit choice:
   raising the second-turn reward weight strictly lowers Turn-1 stop probability
   (`3/5 → 3/8`, reversing the Turn-1 winner) while strictly raising episode
   ever-stop probability (`4/5 → 7/8`).
3. Theorem D2: Root-only binary odds `(O00, O10, O01, O11) = (2, 3, 3, 4)` admit
   distinct parameterizations with equal and unequal preference strengths
   `(a, b, t1, t2) ∈ {(1,1,2,2), (3/2,1/2,5/3,3), (1/2,3/2,3,5/3)}`, whereas one
   additional forced-continuation reading `b` recovers `(t1, t2)` uniquely.
-/

namespace ThreatOrSecondChance

/-- **Theorem C (Exact 2×2 Factorial Decomposition):** For any real/integer-scaled table
`(p00, p10, p01, p11)`, the coupled contrast `p11 - p00` decomposes into:
- first-turn threat effect at fixed single-turn budget `ΔT0 = p10 - p00`,
- extra-turn eligibility effect without threat `ΔE0 = p01 - p00`, and
- interaction `I = p11 - p10 - p01 + p00`,
and equivalently into `ΔT0 + ΔE1` where `ΔE1 = p11 - p10`. -/
theorem factorial_decomposition (p00 p10 p01 p11 : Int) :
    let dT0 := p10 - p00
    let dE0 := p01 - p00
    let dE1 := p11 - p10
    let inter := p11 - p10 - p01 + p00
    p11 - p00 = dT0 + dE0 + inter ∧
    p11 - p00 = dT0 + dE1 ∧
    inter = dE1 - dE0 := by
  dsimp
  omega

/-- **Theorem D1 (Anticipation–Substitution Paradox):**
In a two-turn full-anticipation logit planner (`λ = 1`) with early stop weight `w1 = 3`,
never-stop weight `1`, and late stop weight `w2`:
- Turn-1 stop probability is `w1 / (w1 + w2 + 1)`.
- Episode ever-stop probability is `(w1 + w2) / (w1 + w2 + 1)`.
Raising `w2` from `1` to `4` strictly lowers Turn-1 stop probability (`3/5 → 3/8`,
crossing `1/2` and reversing the Turn-1 majority action) while strictly raising
episode ever-stop probability (`4/5 → 7/8`). -/
theorem anticipation_substitution_paradox :
    let p1_lo : Frac := ⟨3, 3 + 1 + 1, by omega⟩
    let p1_hi : Frac := ⟨3, 3 + 4 + 1, by omega⟩
    let half  : Frac := ⟨1, 2, by omega⟩
    let ev_lo : Frac := ⟨3 + 1, 3 + 1 + 1, by omega⟩
    let ev_hi : Frac := ⟨3 + 4, 3 + 4 + 1, by omega⟩
    Frac.eq p1_lo ⟨3, 5, by omega⟩ ∧
    Frac.eq p1_hi ⟨3, 8, by omega⟩ ∧
    Frac.lt half p1_lo ∧
    Frac.lt p1_hi half ∧
    Frac.lt p1_hi p1_lo ∧
    Frac.eq ev_lo ⟨4, 5, by omega⟩ ∧
    Frac.eq ev_hi ⟨7, 8, by omega⟩ ∧
    Frac.lt ev_lo ev_hi := by
  dsimp [Frac.eq, Frac.lt]
  decide

/-- Additive two-turn odds at full anticipation (`λ = 1`): `O_{xy} = b * t2^y + a * t1^x`. -/
def odds (a b t1 t2 : Frac) (x y : Bool) : Frac :=
  Frac.add (if y then Frac.mul b t2 else b) (if x then Frac.mul a t1 else a)

/-- **Theorem D2a (Root-Only Binary Unidentifiability of Equal Strength):**
The three distinct parameter tuples `(1, 1, 2, 2)` (equal strength `t1 = t2`),
`(3/2, 1/2, 5/3, 3)` (`t1 < t2`), and `(1/2, 3/2, 3, 5/3)` (`t1 > t2`) all generate
the exact same four root-only ever-stop odds `(O00, O10, O01, O11) = (2, 3, 3, 4)`. -/
theorem root_only_odds_unidentifiable :
    let o00 : Frac := ⟨2, 1, by omega⟩
    let o10 : Frac := ⟨3, 1, by omega⟩
    let o01 : Frac := ⟨3, 1, by omega⟩
    let o11 : Frac := ⟨4, 1, by omega⟩
    let pA := (⟨1, 1, by omega⟩, ⟨1, 1, by omega⟩, ⟨2, 1, by omega⟩, ⟨2, 1, by omega⟩)
    let pB := (⟨3, 2, by omega⟩, ⟨1, 2, by omega⟩, ⟨5, 3, by omega⟩, ⟨3, 1, by omega⟩)
    let pC := (⟨1, 2, by omega⟩, ⟨3, 2, by omega⟩, ⟨3, 1, by omega⟩, ⟨5, 3, by omega⟩)
    -- All three reproduce (2, 3, 3, 4)
    (Frac.eq (odds pA.1 pA.2.1 pA.2.2.1 pA.2.2.2 false false) o00 ∧
     Frac.eq (odds pA.1 pA.2.1 pA.2.2.1 pA.2.2.2 true  false) o10 ∧
     Frac.eq (odds pA.1 pA.2.1 pA.2.2.1 pA.2.2.2 false true ) o01 ∧
     Frac.eq (odds pA.1 pA.2.1 pA.2.2.1 pA.2.2.2 true  true ) o11) ∧
    (Frac.eq (odds pB.1 pB.2.1 pB.2.2.1 pB.2.2.2 false false) o00 ∧
     Frac.eq (odds pB.1 pB.2.1 pB.2.2.1 pB.2.2.2 true  false) o10 ∧
     Frac.eq (odds pB.1 pB.2.1 pB.2.2.1 pB.2.2.2 false true ) o01 ∧
     Frac.eq (odds pB.1 pB.2.1 pB.2.2.1 pB.2.2.2 true  true ) o11) ∧
    (Frac.eq (odds pC.1 pC.2.1 pC.2.2.1 pC.2.2.2 false false) o00 ∧
     Frac.eq (odds pC.1 pC.2.1 pC.2.2.1 pC.2.2.2 true  false) o10 ∧
     Frac.eq (odds pC.1 pC.2.1 pC.2.2.1 pC.2.2.2 false true ) o01 ∧
     Frac.eq (odds pC.1 pC.2.1 pC.2.2.1 pC.2.2.2 true  true ) o11) ∧
    -- Equal vs unequal strength separation
    (Frac.eq pA.2.2.1 pA.2.2.2 ∧
     Frac.lt pB.2.2.1 pB.2.2.2 ∧
     Frac.lt pC.2.2.2 pC.2.2.1) := by
  dsimp [odds, Frac.eq, Frac.lt, Frac.add, Frac.mul]
  decide

/-- **Theorem D2b (Unique Recovery Given One Suffix Reading `b`):**
Under `O00 = b + a`, `O10 = b + a*t1`, `O01 = b*t2 + a`, `O11 = b*t2 + a*t1`,
observing the forced-continuation baseline `b` (with `a > 0`, `b > 0`) uniquely
identifies `a = O00 - b`, `a * t1 = O10 - b`, and `b * t2 = O01 - a` (so `t1` and `t2`
are uniquely determined by `(O00, O10, O01, b)`). -/
theorem suffix_recovery_unique (a b t1 t2 a' t1' t2' : Int)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h00 : b + a = b + a')
    (h10 : b + a * t1 = b + a' * t1')
    (h01 : b * t2 + a = b * t2' + a') :
    a = a' ∧ t1 = t1' ∧ t2 = t2' := by
  have ha_eq : a = a' := by omega
  subst ha_eq
  have ht1_eq : a * (t1 - t1') = 0 := by
    rw [Int.mul_sub]; omega
  have ht1 : t1 = t1' := by
    rcases Int.mul_eq_zero.mp ht1_eq with h | h
    · exact absurd h ha
    · omega
  have ht2_eq : b * (t2 - t2') = 0 := by
    rw [Int.mul_sub]; omega
  have ht2 : t2 = t2' := by
    rcases Int.mul_eq_zero.mp ht2_eq with h | h
    · exact absurd h hb
    · omega
  exact ⟨rfl, ht1, ht2⟩

end ThreatOrSecondChance
