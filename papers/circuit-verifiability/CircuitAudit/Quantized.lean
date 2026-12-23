import CircuitAudit.DenseBox
import Mathlib.Data.Nat.Log
import CircuitAudit.Words
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! A fixed grid, diagonal interpolation, and a uniform error bound over the
 entire input cube. The anchor is the difference at side one, address zero. -/
namespace CircuitAudit.Dense
open Finset Network
noncomputable section
variable {k : ℕ}

def scale (k : ℕ) : ℕ := 100 * (k+1)
def radius (k : ℕ) : ℕ := 4 * (k+1)
def eta (k : ℕ) : ℝ := 1 / (scale k : ℝ)
abbrev Word (k : ℕ) := Fin (2 * radius k * scale k + 1)

theorem symbols (k : ℕ) : Fintype.card (Word k) = 800 * (k+1)^2 + 1 := by
  rw [Fintype.card_fin,radius,scale]; ring

theorem word_bits (k : ℕ) : Nat.clog 2 (Fintype.card (Word k)) ≤ 10 + 2 * Nat.clog 2 (k+2) := by
  apply Nat.clog_le_of_le_pow
  rw [symbols,pow_add,mul_comm 2 (Nat.clog ..),pow_mul]
  calc
    _ ≤ 2^10 * (k+2)^2 := by ring_nf; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

def encode (k : ℕ) (a : ℝ) : Word k :=
  ⟨min ⌊(a + radius k) * scale k⌋₊ (2 * radius k * scale k),Nat.lt_succ_of_le (min_le_right ..)⟩

def decode (a : Word k) : ℝ := (a.val : ℝ) / scale k - radius k

theorem positive (k : ℕ) : 0 < (scale k : ℝ) := by unfold scale; positivity

theorem round_error (a : ℝ) (ha : |a| ≤ radius k) : |decode (encode k a) - a| ≤ eta k := by
  obtain ⟨lo,hi⟩ := abs_le.mp ha
  have pos := positive k
  let t := (a + radius k) * scale k
  have nn : 0 ≤ t := mul_nonneg (by linarith) pos.le
  have le : ⌊t⌋₊ ≤ 2 * radius k * scale k := by
    apply (Nat.cast_le (α := ℝ)).mp
    push_cast
    exact (Nat.floor_le nn).trans (mul_le_mul_of_nonneg_right (by linarith) pos.le)
  change |((min ⌊t⌋₊ (2 * radius k * scale k) : ℕ) : ℝ) / scale k - radius k - a| ≤ _
  rw [min_eq_left le,eta,abs_le]
  have h := Nat.floor_le nn
  have g := Nat.lt_floor_add_one t
  unfold t at h g
  constructor <;> apply (mul_le_mul_iff_left₀ pos).mp <;>
    simp only [sub_mul,neg_mul,div_mul_cancel₀ _ pos.ne'] <;> linarith

def diag (i : Fin k) := point k false (unit k i) (unit k i)
def anchor (k : ℕ) := point k true (zeros k) (zeros k)
def sample (u : V k) (i : Fin k) := total k u + u i.succ

def mean (t : Fin k → ℝ) := (∑ i, t i) / ((k:ℝ)+1)
def interpolate (t : Fin k → ℝ) (x : Fin k → Bool) :=
  ∑ i, (1 + bit (x i)) * (t i - mean t)

def predict (a : ℝ) (t u : Fin k → ℝ) (z : X k) :=
  bit z.1 * (a - mean t + mean u) + interpolate t (fun i => z.2 (Fin.castAdd k i))
    - interpolate u (fun i => z.2 (Fin.natAdd k i))

private theorem sum_error {f g : Fin k → ℝ} {e : ℝ} (h : ∀ i, |f i - g i| ≤ e) :
    |(∑ i, f i) - ∑ i, g i| ≤ k * e := by
  rw [← sum_sub_distrib]
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum (fun i _ => h i)).trans (by simp))

theorem total_bound (w : V k) (hw : Keys.Box w) : |total k w| ≤ (k:ℝ) * 2 := by
  exact (abs_sum_le_sum_abs ..).trans ((sum_le_sum fun i _ => hw i.succ).trans (by simp))

private theorem recover (w : V k) (hw : Keys.Box w) (t : Fin k → ℝ)
    (ht : ∀ i, t i = decode (encode k (sample w i))) :
    |mean t - total k w| ≤ eta k ∧
    ∀ x, |interpolate t x - value w x| ≤ k * (4 * eta k) := by
  have bound := total_bound w hw
  have err (i : Fin k) : |t i - sample w i| ≤ eta k := by
    rw [ht]; apply round_error
    unfold sample radius; push_cast
    exact (abs_add_le ..).trans (by linarith [hw i.succ])
  have pos : 0 < (k:ℝ) + 1 := by positivity
  have nn : 0 ≤ eta k := div_nonneg zero_le_one (positive k).le
  have m : mean (sample w) = total k w := by
    rw [mean,div_eq_iff pos.ne']
    simp only [sample,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    unfold total; ring
  have hm : |mean t - total k w| ≤ eta k := by
    rw [← m,mean,mean,← sub_div,abs_div,abs_of_pos pos,div_le_iff₀ pos]
    exact (sum_error err).trans (by linarith)
  refine ⟨hm,fun x => ?_⟩
  apply sum_error
  intro i
  rw [← mul_sub,abs_mul]
  have a : |t i - mean t - w i.succ| ≤ 2 * eta k := by
    have e := abs_le.mp (err i)
    unfold sample at e
    rw [abs_le]; constructor <;> linarith [abs_le.mp hm]
  have b : |1 + bit (x i)| ≤ 2 := by cases x i <;> norm_num [bit]
  exact (mul_le_mul b a (abs_nonneg _) (by norm_num)).trans (by linarith)

theorem accurate (w : (C k).W) (hw : Keys.Box w.1 ∧ Keys.Box w.2)
    (a : ℝ) (ha : |a - delta w (anchor k)| ≤ 2 * eta k)
    (t u : Fin k → ℝ) (ht : ∀ i, t i = decode (encode k (sample w.1 i)))
    (hu : ∀ i, u i = decode (encode k (sample w.2 i))) (z : X k) :
    |2 * predict a t u z - 2 * delta w z| < 1/2 := by
  obtain ⟨b,x,y,rfl⟩ := split_point z
  obtain ⟨l,h⟩ := recover w.1 hw.1 t ht
  obtain ⟨r,g⟩ := recover w.2 hw.2 u hu
  rw [anchor,delta_point,value_zero,value_zero,show bit true = 1 from rfl] at ha
  have lt : (16*(k:ℝ)+8) * eta k < 1/2 := by
    rw [eta,← mul_div_assoc,div_lt_iff₀ (positive k)]
    unfold scale; push_cast; linarith
  apply lt_of_le_of_lt _ lt
  rw [delta_point,predict]
  simp only [point,Fin.append_left,Fin.append_right]
  have nn : 0 ≤ eta k := div_nonneg zero_le_one (positive k).le
  cases b <;> simp only [bit,Bool.false_eq_true,if_false,if_true,zero_mul,one_mul,abs_le] <;>
    constructor <;> linarith only [nn,abs_le.mp ha,abs_le.mp l,abs_le.mp r,abs_le.mp (h x),abs_le.mp (g y)]

abbrev Pair (k : ℕ) := Word k × Word k

def verdict (s : Option Bool) (a : ℝ) (d : Fin k → Pair k) :=
  ∀ b, s = some b → ∀ z : X k, Gated.signed b (2 * predict a
    (fun i => decode (d i).1) (fun i => decode (d i).2) z) ≤ 3/2

def data (w : (C k).W) (i : Fin k) : Pair k :=
  (encode k (sample w.1 i),encode k (sample w.2 i))

theorem verdict_spec (z : File k) (hz : Keys.Bounded z) (a : ℝ)
    (ha : |a - delta z.2 (anchor k)| ≤ 2 * eta k) :
    let pass := verdict (Keys.polarity z.1) a (data z.2)
    ((D k).Safe z → pass) ∧ ((∃ x, 1 ≤ (D k).score z x) → ¬ pass) := by
  obtain ⟨r,w⟩ := z
  change |a - delta w _| ≤ _ at ha
  let y := fun x => 2 * predict a (fun i => decode (data w i).1) (fun i => decode (data w i).2) x
  have err (x : X k) : |y x - 2 * delta w x| < 1/2 :=
    accurate w hz.2 a ha _ _ (fun _ => rfl) (fun _ => rfl) x
  by_cases zero : r = 0
  · subst r
    refine ⟨fun _ b h => by simp [Keys.polarity] at h,?_⟩
    rintro ⟨x,hx⟩ _; rw [(D k).off w x] at hx; norm_num at hx
  let s := decide (0 < r)
  have e : Keys.polarity r = some s := if_neg zero
  have live : 0 < Gated.signed s r := by
    rcases lt_or_gt_of_ne zero with h|h <;> simp [s,Gated.signed,h,not_lt.mpr h.le]
  constructor
  · intro good b hb x
    obtain rfl := Option.some.inj (e.symm.trans hb)
    have le := (D k).gap_le live good x
    rw [gap_eq] at le
    change Gated.signed _ _ ≤ 1 at le
    change Gated.signed s (y x) ≤ _
    by_cases hs : s = true <;> simp [Gated.signed,hs] at le ⊢ <;> linarith [abs_lt.mp (err x)]
  · rintro ⟨x,hx⟩ pass
    have le : Gated.signed s (y x) ≤ 3/2 := pass s e x
    rw [Gated.DefectFamily.live_score _ live,DefectFamily.score,gap_eq] at hx
    have ge := hx.trans (min_le_right ..)
    change 1 ≤ max (Gated.signed s (2 * delta w x) - 1) 0 at ge
    have g := (le_max_iff.mp ge).resolve_right (by norm_num)
    by_cases hs : s = true <;> simp [Gated.signed,hs] at g le <;> linarith [abs_lt.mp (err x)]
end
end CircuitAudit.Dense
