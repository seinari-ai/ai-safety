import Debate.Value
import Mathlib.Analysis.Real.Sqrt

/-!
# A local two-world game for an arbitrary interactive experiment

Continuation values weight the two Hellinger terms. Replacing them by a
single mean would let an adversary route the debate away from useful checks.
-/
noncomputable section
namespace Debate
open Set Real Arena

/-- Affinity of the reply laws, with different continuation prices. -/
def cross (p q a b : ℝ) := √p * √q * a + √(1-p) * √(1-q) * b

theorem cs₂ {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    √a * √b + √c * √d ≤ √(a+c) * √(b+d) := by
  have e : (√a * √b + √c * √d)^2 + (√a * √d - √c * √b)^2 =
      (√(a+c) * √(b+d))^2 := by
    rw [mul_pow, sq_sqrt (add_nonneg ha hc), sq_sqrt (add_nonneg hb hd)]
    calc
      _ = ((√a)^2+(√c)^2) * ((√b)^2+(√d)^2) := by ring
      _ = _ := by rw [sq_sqrt ha,sq_sqrt hb,sq_sqrt hc,sq_sqrt hd]
  exact (sq_le_sq₀ (by positivity) (by positivity)).mp (e ▸ le_add_of_nonneg_right (sq_nonneg _))

lemma cross_same (p a b : ℝ) (h : p ∈ Icc (0:ℝ) 1) : cross p p a b = avg p a b := by
  unfold cross avg
  rw [← sq, ← sq (√(1-p)),sq_sqrt h.1,sq_sqrt (sub_nonneg.mpr h.2)]

lemma cross_one {p q : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1) :
    cross p q 1 1 ≤ 1 := by
  simpa [cross] using cs₂ hp.1 hq.1 (sub_nonneg.mpr hp.2) (sub_nonneg.mpr hq.2)

lemma cross_mono (p q : ℝ) {a b c d : ℝ} (h : a ≤ c) (k : b ≤ d) :
    cross p q a b ≤ cross p q c d := by
  unfold cross; gcongr

namespace Band
private theorem best (I J : Band) (a b : ℝ) :
    ∃ z ∈ I.allows ×ˢ J.allows, IsMaxOn (fun z : ℝ × ℝ => cross z.1 z.2 a b)
      (I.allows ×ˢ J.allows) z :=
  (show IsCompact (I.allows ×ˢ J.allows) from isCompact_Icc.prod isCompact_Icc).exists_isMaxOn
    ⟨(I.lo,J.lo),I.low,J.low⟩ (by unfold cross; fun_prop)

/-- Exact local price. `I` and `J` are the intervals in the two worlds. -/
def overlap (I J : Band) (a b : ℝ) :=
  cross (best I J a b).choose.1 (best I J a b).choose.2 a b

lemma le_overlap {I J : Band} {p q : ℝ} (hp : p ∈ I.allows) (hq : q ∈ J.allows) (a b : ℝ) :
    cross p q a b ≤ I.overlap J a b :=
  (best I J a b).choose_spec.2 (show (p,q) ∈ I.allows ×ˢ J.allows from ⟨hp,hq⟩)

lemma overlap_witness (I J : Band) (a b : ℝ) :
    ∃ p ∈ I.allows, ∃ q ∈ J.allows, I.overlap J a b = cross p q a b :=
  let h := (best I J a b).choose_spec.1
  ⟨_,h.1,_,h.2,rfl⟩

lemma overlap_bounds (I J : Band) {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) :
    I.overlap J a b ∈ Icc (0:ℝ) 1 := by
  obtain ⟨p,hp,q,hq,h⟩ := I.overlap_witness J a b
  rw [h]
  exact ⟨by unfold cross; have := ha.1; have := hb.1; positivity,
    (cross_mono p q ha.2 hb.2).trans (cross_one (I.bounds hp) (J.bounds hq))⟩

lemma fixed_overlap (p q : Coin) (a b : ℝ) :
    (fixed p).overlap (fixed q) a b = cross p q a b := by
  obtain ⟨u,hu,v,hv,e⟩ := (fixed p).overlap_witness (fixed q) a b
  rw [e,le_antisymm hu.2 hu.1,le_antisymm hv.2 hv.1]; rfl

lemma overlap_common {I J : Band} {p : ℝ} (hp : p ∈ I.allows) (hq : p ∈ J.allows) :
    I.overlap J 1 1 = 1 := by
  have h := le_overlap hp hq 1 1
  rw [cross_same p 1 1 (I.bounds hp),avg_same] at h
  exact le_antisymm (I.overlap_bounds J ⟨zero_le_one,le_rfl⟩ ⟨zero_le_one,le_rfl⟩).2 h

end Band

/-- A reusable finite public interaction before continuing. All bit queries,
prover turns, random spot checks and optional stopping can nest arbitrarily. -/
inductive Block (W : Type) where
  | exit
  | choose (l r : Block W)
  | read (law : W → Band) (yes no : Block W)

namespace Block
variable {W : Type}

def thenPlay : Block W → Arena W → Arena W
  | .exit, g => g
  | .choose l r, g => .pick (l.thenPlay g) (r.thenPlay g)
  | .read I l r, g => .hear I (l.thenPlay g) (r.thenPlay g)

def query (I : W → Band) : Block W := .read I .exit .exit

def turns : Block W → ℕ
  | .exit => 0
  | .choose l r => max l.turns r.turns
  | .read _ l r => max l.turns r.turns + 1

/-- A *derived* price for two opposing explanations. The controller chooses
the next action and the adversary chooses the two reply laws. -/
def fog : Block W → W → W → ℝ
  | .exit, _, _ => 1
  | .choose l r, x, y => min (l.fog x y) (r.fog x y)
  | .read I l r, x, y => (I x).overlap (I y) (l.fog x y) (r.fog x y)

theorem fog_bounds (T : Block W) (x y : W) : T.fog x y ∈ Icc (0:ℝ) 1 := by
  induction T with
  | exit => exact ⟨zero_le_one,le_rfl⟩
  | choose _ _ h k => exact ⟨le_min h.1 k.1,(min_le_left _ _).trans h.2⟩
  | read I _ _ h k => exact Band.overlap_bounds _ _ h k

/-- The true side follows its transcript-dependent prescribed strategy;
the opposing side can send either bit, including arbitrary mixtures. -/
def speak (truth : W → Bool) (side : Bool) (honest : W → Bool) (l r : Block W) : Block W :=
  .read (fun w => if truth w = side then Band.fixed (if honest w then one else zero)
                  else Band.free) l r

lemma speak_eq (truth : W → Bool) (side : Bool) (honest : W → Bool) (l r : Block W) (g : Arena W) :
    (speak truth side honest l r).thenPlay g =
      statement truth side honest (l.thenPlay g) (r.thenPlay g) := rfl

private lemma weighted {p q a b : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : cross p q (√a) (√b) ≤ √(avg p a b) := by
  have h := cs₂ (mul_nonneg hp.1 ha) hq.1 (mul_nonneg (sub_nonneg.mpr hp.2) hb)
    (sub_nonneg.mpr hq.2)
  rw [add_sub_cancel, sqrt_one, mul_one, sqrt_mul hp.1, sqrt_mul (sub_nonneg.mpr hp.2)] at h
  exact le_trans (le_of_eq (by unfold cross; ring)) h

private lemma two_risks {p q a b c d : ℝ} (hp : p ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    cross p q (√a+√c) (√b+√d) ≤ √(avg p a b) + √(avg q c d) := by
  refine le_trans (le_of_eq ?_) (add_le_add (weighted hp hq ha hb) (weighted hq hp hc hd))
  unfold cross; ring

/-- A lower bound valid for *every* verifier plan, including randomized
adaptive picks and plays with different stopping depths. -/
theorem propagate (T : Block W) {x y : W} {g : Arena W} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ s : Plan g, c ≤ √(risk s x) + √(risk s y)) (s : Plan (T.thenPlay g)) :
    T.fog x y * c ≤ √(risk s x) + √(risk s y) := by
  induction T with
  | exit => rw [fog, one_mul]; exact h s
  | choose l r ih jh =>
    simp only [thenPlay] at s
    cases s with
    | mix p u v =>
      have h₁ := (mul_le_mul_of_nonneg_right (min_le_left (l.fog x y) (r.fog x y)) hc).trans (ih u)
      have h₂ := (mul_le_mul_of_nonneg_right (min_le_right (l.fog x y) (r.fog x y)) hc).trans (jh v)
      have he := two_risks p.2 p.2 (risk_bounds u x).1 (risk_bounds v x).1
        (risk_bounds u y).1 (risk_bounds v y).1
      rw [cross_same _ _ _ p.2] at he
      have ht := (avg_mono p.2 h₁ h₂).trans he
      rw [avg_same] at ht
      exact ht
  | read I l r ih jh =>
    simp only [thenPlay] at s
    cases s with
    | follow u v =>
      obtain ⟨p,hp,q,hq,he⟩ := (I x).overlap_witness (I y) (l.fog x y) (r.fog x y)
      rw [fog,he]
      change _ ≤ √((I x).worst (risk u x) (risk v x)) + √((I y).worst (risk u y) (risk v y))
      calc
        _ = cross p q (l.fog x y * c) (r.fog x y * c) := by unfold cross; ring
        _ ≤ _ := cross_mono _ _ (ih u) (jh v)
        _ ≤ _ := two_risks ((I x).bounds hp) ((I y).bounds hq) (risk_bounds u x).1
          (risk_bounds v x).1 (risk_bounds u y).1 (risk_bounds v y).1
        _ ≤ _ := add_le_add (sqrt_le_sqrt ((I x).le_worst hp _ _))
          (sqrt_le_sqrt ((I y).le_worst hq _ _))

lemma verdict_pair {truth : W → Bool} {x y : W} (hx : truth x = true) (hy : truth y = false)
    (s : Plan (Arena.decide truth)) : 1 ≤ √(risk s x) + √(risk s y) := by
  unfold Arena.decide at s
  cases s with
  | mix p u v =>
    cases u; cases v
    change 1 ≤ √(avg p (if truth x then zero else one : Coin) (if truth x then one else zero : Coin)) +
      √(avg p (if truth y then zero else one : Coin) (if truth y then one else zero : Coin))
    simp [hx,hy,zero,one,avg]
    have h₁ : 0 ≤ 1-(p : ℝ) := sub_nonneg.mpr p.2.2
    apply (sq_le_sq₀ (by norm_num) (by positivity)).mp
    rw [add_sq,sq_sqrt h₁,sq_sqrt p.2.1]
    nlinarith [mul_nonneg (sqrt_nonneg (1-(p:ℝ))) (sqrt_nonneg (p:ℝ))]

end Block
end Debate
