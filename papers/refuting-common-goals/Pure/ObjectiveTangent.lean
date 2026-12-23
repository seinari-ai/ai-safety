import Pure.ObjectiveWindow
import Pure.ObjectiveWave

/-! Integration by parts along the tangent to p differentiates the cutoff
and integrates the wave at q. Reversing the roles gives twice the decay. -/
namespace ObjectiveTransport.Triple.CPZProof.HL
open MeasureTheory Set Real Finset
open scoped ContDiff
noncomputable section
variable {m : ℕ} [NeZero m] {p q : Flag m} {w : ℝ}

structure Source where
  val : ℝ → ℝ
  smooth : ContDiff ℝ ∞ val
  out : ∀ t, 1 ≤ |t| → val t = 0

def Source.wave (F : Source) (n : ℕ) : Pulse where
  val := iteratedDeriv n F.val
  cont := F.smooth.continuous_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)).le
  out := iterated_out F.out n

def tangent (p : Flag m) (i : Fin m) : Space m := (basis i,p.c i / m)

omit [NeZero m] in
theorem input_move (p q : Flag m) (w : ℝ) (z : Space m) (i : Fin m) (t : ℝ) :
    input q w (z + t • tangent p i) = input q w z + t * ((p.c i - q.c i)/m/w) := by
  have e : pairing q.c (z.1 + t • basis i - q.x) = pairing q.c (z.1 - q.x) + t*q.c i/m := by
    rw [show z.1 + t • basis i - q.x = (z.1 - q.x) + t • basis i by abel]
    simp only [pairing,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,sum_add_distrib,add_div]
    congr 1
    rw [sum_eq_single i]
    · simp [basis,mul_comm]
    · intro j _ ne; simp [basis,ne]
    · simp
  simp only [input,line,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,tangent,e,smul_eq_mul]
  ring

theorem move (χ : Window m) (f : Pulse) (F : Source) (n : ℕ) (i : Fin m)
    (hw : 0 < w) (hw1 : w ≤ 1) (hp : p.unit) (q : Flag m) :
    (∫ z, product χ w p q f (F.wave (n+1)) z) * ((p.c i - q.c i)/m/w) =
    -(∫ z, product (χ.step i) w p q f (F.wave n) z) := by
  let A := fun z : Space m => χ.val z.1 * f.val (input p w z)
  let B := fun z : Space m => (F.wave n).val (input q w z)
  let A' := fun z : Space m => (χ.step i).val z.1 * f.val (input p w z)
  let u := ((p.c i - q.c i)/m/w)
  let B' := fun z : Space m => (F.wave (n+1)).val (input q w z) * u
  have a (z : Space m) : HasLineDerivAt ℝ A (A' z) z (tangent p i) := by
    have h := ((χ.smooth.differentiable (by simp) z.1).hasFDerivAt.hasLineDerivAt (basis i))
    unfold HasLineDerivAt at *
    simp only [A,A',input_move,sub_self,zero_div,mul_zero,add_zero,Prod.fst_add,Prod.smul_fst]
    exact h.mul_const _
  have b (z : Space m) : HasLineDerivAt ℝ B (B' z) z (tangent p i) := by
    unfold HasLineDerivAt
    simp only [B,B',input_move,Source.wave,iteratedDeriv_succ]
    have hl := (((hasDerivAt_id' (0:ℝ)).mul_const u).const_add (input q w z))
    have h := ((F.smooth.differentiable_iteratedDeriv n (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top n)) _).hasDerivAt.comp 0 hl)
    simpa [Function.comp_def,u] using h
  have h' : Integrable (fun z => A z * B' z) := by
    simp only [A,B',← mul_assoc]; exact (product_int χ hw hw1 hp q f (F.wave (n+1))).mul_const u
  let _ : (volume : Measure (Space m)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure (volume : Measure (Chart m)) (volume : Measure ℝ)
  have e := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (f:=A) (g:=B) (f':=A') (g':=B') (v:=tangent p i)
    (product_int (χ.step i) hw hw1 hp q f (F.wave n)) h' (product_int χ hw hw1 hp q f (F.wave n))
    (fun z _ => a z) (fun z _ => b z)
  simp only [ContinuousLinearMap.mul_apply',A,B,A',B',← mul_assoc,integral_mul_const] at e
  exact e

theorem repeat_move (χ : Window m) (f : Pulse) (F : Source) (n : ℕ) (i : Fin m)
    (hw : 0 < w) (hw1 : w ≤ 1) (hp : p.unit) (q : Flag m) :
    |∫ z, product χ w p q f (F.wave n) z| * (|p.c i - q.c i|/m/w)^n =
    |∫ z, product (χ.steps i n) w p q f (F.wave 0) z| := by
  induction n generalizing χ with
  | zero => simp [Window.steps]
  | succ n ih =>
    have h := congrArg abs (move χ f F n i hw hw1 hp q)
    rw [abs_mul,abs_div,abs_div,abs_of_pos hw,abs_of_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m),abs_neg] at h
    rw [pow_succ',← mul_assoc,h,ih]; rfl

omit [NeZero m] in
theorem swap (χ : Window m) (w : ℝ) (p q : Flag m) (f g : Pulse) :
    product χ w p q f g = product χ w q p g f := by
  ext z; unfold product; ring

theorem double_move (χ : Window m) (F : Source) (n : ℕ) (i : Fin m)
    (hw : 0 < w) (hw1 : w ≤ 1) (hp : p.unit) (hq : q.unit) :
    |∫ z, product χ w p q (F.wave n) (F.wave n) z| * (|p.c i - q.c i|/m/w)^(n+n) =
    |∫ z, product ((χ.steps i n).steps i n) w p q (F.wave 0) (F.wave 0) z| := by
  rw [pow_add,← mul_assoc,repeat_move χ _ F n i hw hw1 hp q,swap,abs_sub_comm,
    repeat_move _ _ F n i hw hw1 hq p,swap]

#print axioms double_move
end
end ObjectiveTransport.Triple.CPZProof.HL
