import Pure.ControlledThree

/-! The original six-pole interpolation example, t = 1/21600. Compute each
matrix entry from the displayed change of basis, not rounded decimals.
The first group gets p,t,2t; the second gets q,3t,4t. -/
namespace Controlled.Poles
open Sharp Machine
abbrev I := Fin 3
abbrev Vec := I → ℚ

def t : ℚ := 1/21600
def p : ℚ := 1/2
def q : ℚ := p+t^6

def pole : Bool → Vec
  | false => ![p,t,2*t]
  | true => ![q,3*t,4*t]

def weight (s : ℚ) : ℚ :=
  let g (u : ℚ) := if s = u then 1 else s-u
  1/(g p * g q * g t * g (2*t) * g (3*t) * g (4*t))

def total := weight p + weight t + weight (2*t)
def coeff (b : Bool) (i : I) := weight (pole b i)/(if b then -total else total)

/-- Column j of V diag(poles) V⁻¹, minus the fair reset. -/
def kernel (b : Bool) (i j : I) : ℚ :=
  let z (a k : I) : ℚ := (if k = a then 1 else 0) - (if k = 2 then 1 else 0)
  let y (a : I) : ℚ := (if j = a then 1 else 0) - 1/3
  let v := coeff b 1 + t*z 0 i
  let w := coeff b 2 + t*z 1 i
  let r := 1/3 - (coeff b 1 * y 0 + coeff b 2 * y 1)/t
  (1-v-w)*pole b 0*r + v*pole b 1*(r+y 0/t) + w*pole b 2*(r+y 1/t) - 1/6

def applyQ (b : Bool) (x : Vec) (i : I) :=
  kernel b i 0 * x 0 + kernel b i 1 * x 1 + kernel b i 2 * x 2

def iterate (b : Bool) : ℕ → Vec
  | 0 => fun _ => 1
  | n+1 => applyQ b (iterate b n)

def moment (b : Bool) (j : ℕ) :=
  (iterate b j 0 + iterate b j 1 + iterate b j 2)/3

/-- Tolerances for the successive posterior moments, in units of 10⁻³⁰.
At depth eight the two individual sup norms close the induction. -/
def budget (j : ℕ) : ℚ :=
  (match j with
  | 1 => 10230 | 2 => 5080 | 3 => 2530 | 4 => 1260
  | 5 => 625 | 6 => 5/2 | 7 => 1 | _ => 2/5) / 10^30

theorem entries (b : Bool) (i j : I) : |kernel b i j| ≤ 1/3000 := by
  revert b i j; decide +kernel

theorem terminal (b : Bool) (i : I) : |iterate b 8 i| ≤ 1/5/10^30 := by
  revert b i; decide +kernel

theorem small (j : Fin 7) (i : I) : |iterate true (j.val+1) i| ≤ (1/1000)^(j.val+1) := by
  revert j i; decide +kernel

theorem pass (i : Fin 7) : let j := i.val+1
    |moment false j - moment true j|/2 + budget (j+1) + budget 1*(1/1000)^j ≤ 499/1000*budget j := by
  revert i; decide +kernel

theorem initial (i : Fin 7) : |moment false (i.val+1) - moment true (i.val+1)| ≤ budget (i.val+1) := by
  revert i; decide +kernel

theorem agree (i : Fin 5) : moment false i.val = moment true i.val := by
  revert i; decide +kernel

theorem gap : moment false 5 - moment true 5 = 1/total ∧ 1/total ≠ 0 := by decide +kernel

noncomputable section
open Matrix Finset

def K (b : Bool) : Matrix I I ℝ := Matrix.of fun i j => (kernel b i j : ℝ)

def label (b x y : Bool) : Matrix I I ℝ := Matrix.of fun i j =>
  1/6 + sign (x,y) * K b i j

private theorem narrow (b x y : Bool) (i j : I) : |3 * label b x y i j - 1/2| ≤ 1/1000 := by
  have e : |K b i j| ≤ 1/3000 := by simpa [K] using (Rat.cast_le (K := ℝ)).mpr (entries b i j)
  obtain ⟨l,u⟩ := abs_le.mp e
  simp only [label,of_apply,sign]; split <;> rw [abs_le] <;> constructor <;> linarith

def source (b : Bool) : Machine Bool Bool I where
  initial _ := 1/3
  edge := label b
  initial_nn := by intros; norm_num
  initial_sum := by simp [I]
  edge_nn x y i j := by linarith [(abs_le.mp (narrow b x y i j)).1]
  edge_sum x i := by
    rw [sum_comm]
    have e (j : I) : ∑ y, label b x y i j = 1/3 := by
      cases x <;> simp [label,sign] <;> ring
    simp only [e]; simp [I]

theorem close (b : Bool) : Close (source b) 1000 := by
  intro x y i j
  simpa [source,one_div] using narrow b x y i j

theorem interior (b : Bool) : Interior (source b) where
  start _ := by norm_num [source,one_div]
  iid x i j := by cases x <;> simp [source,label,sign] <;> ring
  rational x y i j := by
    refine ⟨1/6 + (if x=y then 1 else -1) * kernel b i j,?_⟩
    by_cases h : x = y <;> simp [source,label,sign,K,h]
  bounds x y i j := by
    have e := abs_le.mp (narrow b x y i j)
    simp only [source,Nat.cast_ofNat]; constructor <;> linarith

def reset (b : Bool) : Reset (source b) 1 where
  D := (K b).mulVecLin
  split x v := by
    ext i
    simp only [act,source,label,mulVecLin_apply,mulVec,of_apply,
      Machine.row,LinearMap.coe_mk,AddHom.coe_mk,Pi.add_apply,Pi.smul_apply,smul_eq_mul,Pi.one_apply,
      mul_one,dotProduct,add_mul,sum_add_distrib,div_eq_mul_inv,sum_mul,mul_sum]
    congr 1 <;> apply sum_congr rfl <;> intros <;> ring

theorem powers (b : Bool) (j : ℕ) : ((reset b).D ^ j) 1 = fun i => (iterate b j i : ℝ) := by
  induction j with
  | zero => ext; simp [iterate]
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,ih]
    ext i; simp [reset,K,mulVec,dotProduct,Fin.sum_univ_succ,iterate,applyQ,add_assoc,I]

theorem read (b : Bool) (j : ℕ) : (reset b).moment j = (moment b j : ℝ) := by
  have e : ((reset b).D ^ j) 1 = _ := powers b j
  simp only [Reset.moment,Reset.read,LinearMap.comp_apply,e]
  simp [source,Machine.row,dotProduct,Fin.sum_univ_succ,moment,I]; ring

theorem sharp : Attains (source false) (source true) := by
  have eq (j : ℕ) (h : j < 5) : (reset false).moment j = (reset true).moment j := by
    rw [read,read,agree ⟨j,h⟩]
  refine ⟨interior _,interior _,(reset false).match_short (reset true) eq,⟨((1/total : ℚ) : ℝ),?_,?_⟩⟩
  · exact_mod_cast gap.2
  · intro w hw
    rw [(reset false).first_gap (reset true) eq w hw,read,read,one_pow,mul_one,← Rat.cast_sub,gap.1]

#print axioms sharp
end
end Controlled.Poles
