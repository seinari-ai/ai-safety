import Pure.ObjectiveUniform
import Mathlib.Data.Int.Interval

/-! Quantize position, slope and the intercept at the quantized slope.
For admissible radii, a label fiber fits in one box at each member.
An enlarged box meets at most a constant times its volume ratio labels. -/
namespace ObjectiveTransport.Triple.CPZProof
open Finset
noncomputable section
variable {k : ℕ}
variable {u v w U V W : ℝ} {p q o : Flag k}

structure Radius (u v w : ℝ) : Prop where
  x : 0 < u
  y : 0 < v
  c : 0 < w
  adm : u*w ≤ v

def cell (a x : ℝ) := ⌊4*x/a⌋
def snap (w x : ℝ) := cell w x * w / 4
def intercept (m : Fin k → ℝ) (p : Flag k) := p.y-pairing m p.x
abbrev Code (k : ℕ) := (Fin k → ℤ) × (Fin k → ℤ) × ℤ

def label (u v w : ℝ) (p : Flag k) : Code k :=
  (cell u ∘ p.x,cell w ∘ p.c,cell v (intercept (snap w ∘ p.c) p))

theorem quant {a : ℝ} (ha : 0 < a) (x : ℝ) : snap a x ≤ x ∧ x ≤ snap a x + a/4 := by
  unfold snap cell
  exact ⟨by linarith [(le_div_iff₀ ha).mp (Int.floor_le (4*x/a))],
    by linarith [(div_lt_iff₀ ha).mp (Int.lt_floor_add_one (4*x/a))]⟩

theorem cell_close {a x y : ℝ} (ha : 0 < a) (eq : cell a x = cell a y) : |y-x| ≤ a/4 := by
  have t := quant ha x; have s := quant ha y; unfold snap at t s; rw [eq] at t
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem offset_id (p q : Flag k) (m : Fin k → ℝ) : offset p q =
    intercept m q-intercept m p+pairing (m-p.c) (q.x-p.x) := by
  simp only [offset,intercept,pairing_sub_left,pairing_sub_right]; ring

theorem one_cell [NeZero k] (r : Radius u v w) (eq : label u v w p = label u v w q) : box u v w p q := by
  simp only [label,Prod.mk.injEq] at eq
  obtain ⟨x,c,y⟩ := eq
  have s : snap w ∘ p.c = snap w ∘ q.c := by
    funext i; simp only [Function.comp_apply,snap,show cell w (p.c i) = cell w (q.c i) from congrFun c i]
  rw [← s] at y
  have dx (i) : |q.x i-p.x i| ≤ u/4 := cell_close r.x (congrFun x i)
  have dc (i) : |q.c i-p.c i| ≤ w/4 := cell_close r.c (congrFun c i)
  have a (i) : |(snap w ∘ p.c-p.c) i| ≤ w/4 := by
    obtain ⟨l,h⟩ := quant r.c (p.c i); simp only [Pi.sub_apply,Function.comp_apply]; exact abs_le.mpr ⟨by linarith,by linarith⟩
  refine ⟨fun i => by linarith [dx i,r.x],?_,fun i => by linarith [dc i,r.c]⟩
  rw [offset_id _ _ (snap w ∘ p.c)]
  apply (abs_add_le _ _).trans
  linarith [cell_close r.y y,pairing_le (c := q.x-p.x) a dx,r.adm,r.y]

def bins (A a : ℝ) : Finset ℤ := Icc (-⌈12*A/a⌉-1) (⌈12*A/a⌉+1)

theorem bins_mem {A a x y : ℝ} (ha : 0 < a) (h : |x-y| ≤ 3*A) :
    cell a x - cell a y ∈ bins A a := by
  have l : ((cell a x:ℝ) - cell a y) ≤ (⌈12*A/a⌉:ℤ)+1 := by
    unfold cell; linarith [Int.floor_le (4*x/a),Int.lt_floor_add_one (4*y/a),Int.le_ceil (12*A/a),
      div_le_div_of_nonneg_right (show 4*x-4*y ≤ 12*A by linarith [(abs_le.mp h).2]) ha.le,
      sub_div (4*x) (4*y) a]
  have u : -(⌈12*A/a⌉:ℤ)-(1:ℝ) ≤ (cell a x:ℝ) - cell a y := by
    unfold cell; linarith [Int.lt_floor_add_one (4*x/a),Int.floor_le (4*y/a),Int.le_ceil (12*A/a),
      div_le_div_of_nonneg_right (show 4*y-4*x ≤ 12*A by linarith [(abs_le.mp h).1]) ha.le,
      sub_div (4*y) (4*x) a]
  exact mem_Icc.mpr ⟨by exact_mod_cast u,by exact_mod_cast l⟩

theorem bins_size {A a : ℝ} (ha : 0 < a) (h : a ≤ A) : ((bins A a).card:ℝ) ≤ 30*(A/a) := by
  have y : 1 ≤ A/a := (one_le_div ha).mpr h
  have l := Int.le_ceil (12*A/a); have t := Int.ceil_lt_add_one (12*A/a)
  have b : 0 ≤ (⌈12*A/a⌉:ℤ) := by exact_mod_cast (show (0:ℝ) ≤ (⌈12*A/a⌉:ℤ) by
    linarith [show 12*A/a = 12*(A/a) by ring])
  rw [bins,Int.card_Icc,← Int.cast_natCast,Int.toNat_of_nonneg (by omega)]
  push_cast; linarith [show 12*A/a = 12*(A/a) by ring]

def shiftCode (u v w : ℝ) (o : Flag k) (a : Code k) : Code k :=
  (a.1-cell u ∘ o.x,a.2.1-cell w ∘ o.c,a.2.2-cell v (intercept (fun i => a.2.1 i*w/4) o))

theorem shift_inj : Function.Injective (shiftCode u v w o) := by
  rintro ⟨x,c,y⟩ ⟨x',c',y'⟩ h
  simp only [shiftCode,Prod.mk.injEq,sub_left_inj] at h
  obtain ⟨rfl,rfl,l⟩ := h; simp_all

def binsVec (k : ℕ) (A a : ℝ) := Fintype.piFinset (fun _ : Fin k => bins A a)

theorem shifted [NeZero k] (r : Radius u v w) (R : Radius U V W) (h : w ≤ W) (b : box U V W o p) :
    shiftCode u v w o (label u v w p) ∈ binsVec k U u ×ˢ binsVec k W w ×ˢ bins V v := by
  obtain ⟨x,y,c⟩ := b
  refine mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => bins_mem (x := p.x i) (y := o.x i) r.x (by linarith [R.x,x i])),
    mem_product.mpr ⟨Fintype.mem_piFinset.mpr (fun i => bins_mem (x := p.c i) (y := o.c i) r.c (by linarith [R.c,c i])),?_⟩⟩
  change cell v (intercept (snap w ∘ p.c) p)-cell v (intercept (snap w ∘ p.c) o) ∈ bins V v
  apply bins_mem r.y
  have a (i) : |(snap w ∘ p.c-o.c) i| ≤ 2*W := by
    obtain ⟨l,t⟩ := quant r.c (p.c i); obtain ⟨j,d⟩ := abs_le.mp (c i)
    simp only [Pi.sub_apply,Function.comp_apply]; exact abs_le.mpr ⟨by linarith [R.c],by linarith [R.c]⟩
  rw [show intercept (snap w ∘ p.c) p-intercept (snap w ∘ p.c) o =
    offset o p-pairing (snap w ∘ p.c-o.c) (p.x-o.x) by linarith [offset_id o p (snap w ∘ p.c)]]
  apply (abs_sub _ _).trans
  linarith [pairing_le (c := p.x-o.x) a x,R.adm]

#print axioms one_cell
#print axioms shifted
end
end ObjectiveTransport.Triple.CPZProof
