import Pure.ObjectiveTriple

/-! On the line where both endpoint residuals vary in the same proportion,
a loss of margin can occur only in one annulus. A periodic coloring removes
that annulus with 32 colors per dyadic scale. -/
namespace ObjectiveTransport.Triple
open Finset
noncomputable section
variable {p q u v : Point} {e g x y : ℝ} {K : ℕ}

abbrev Dye (K : ℕ) := Fin (K+1) × Fin 32

def dye (k : Fin (K+1)) (x : ℝ) : Dye K :=
  (k,⟨⌊4*2^k.val*x⌋₊ % 32,Nat.mod_lt _ (by decide)⟩)

theorem periodic {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (eq : ⌊a⌋₊ % 32 = ⌊b⌋₊ % 32) :
    |b-a| ≤ 1 ∨ 31 ≤ |b-a| := by
  have f := Nat.floor_le ha; have l := Nat.floor_le hb
  have j := Nat.lt_floor_add_one a; have r := Nat.lt_floor_add_one b
  have alt : ⌊a⌋₊ = ⌊b⌋₊ ∨ ⌊a⌋₊+32 ≤ ⌊b⌋₊ ∨ ⌊b⌋₊+32 ≤ ⌊a⌋₊ := by omega
  rcases alt with h|h|h
  · rw [h] at f j; exact Or.inl (abs_le.mpr ⟨by linarith,by linarith⟩)
  · right; exact le_abs.mpr (Or.inl (by linarith [show (⌊a⌋₊:ℝ)+32 ≤ ⌊b⌋₊ by exact_mod_cast h]))
  · right; exact le_abs.mpr (Or.inr (by linarith [show (⌊b⌋₊:ℝ)+32 ≤ ⌊a⌋₊ by exact_mod_cast h]))

theorem annulus (hg : |g| ≤ 2^K) : ∃ k : Fin (K+1), ∀ x ∈ Set.Icc (0:ℝ) 1,
    ∀ y ∈ Set.Icc (0:ℝ) 1, dye k x = dye k y → 3/4 ≤ |1+g*(y-x)| := by
  have ex : ∃ k : ℕ, |g| ≤ 2^k := ⟨K,hg⟩
  let n := Nat.find ex
  have bound : |g| ≤ 2^n := Nat.find_spec ex
  refine ⟨⟨n,Nat.lt_succ_of_le (Nat.find_min' ex hg)⟩,fun x hx y hy eq => ?_⟩
  have d : |y-x| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1,hx.2],by linarith [hy.2,hx.1]⟩
  have pos : 0 < (4:ℝ)*2^n := by positivity
  have a := periodic (mul_nonneg pos.le hx.1) (mul_nonneg pos.le hy.1)
    (congrArg (fun c => c.2.val) eq)
  rw [← mul_sub,abs_mul,abs_of_pos pos] at a
  rcases a with h|h
  · have t : |g*(y-x)| ≤ 1/4 := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right bound (abs_nonneg (y-x))]
    exact le_abs.mpr (Or.inl (by linarith [(abs_le.mp t).1]))
  · have lo : 2^n ≤ 2*|g| := by
      have ne : n ≠ 0 := by intro z; rw [z,pow_zero] at h; linarith
      have t : ¬ |g| ≤ (2:ℝ)^(n-1) := Nat.find_min ex (show n-1 < n by omega)
      rw [show n = n-1+1 by omega,pow_succ]; linarith
    have t : 2 ≤ |g*(y-x)| := by
      rw [abs_mul]; linarith [mul_le_mul_of_nonneg_right lo (abs_nonneg (y-x))]
    rcases le_abs.mp t with s|s
    · exact le_abs.mpr (Or.inl (by linarith))
    · exact le_abs.mpr (Or.inr (by linarith))

def coord (b : Bool) (p : Point) := if b then p.1 else p.2

theorem coord_mem (b) (h : p ∈ simplex) : coord b p ∈ Set.Icc (0:ℝ) 1 := by
  obtain ⟨a,c,d⟩ := h; cases b <;> simp [coord] <;> constructor <;> linarith

theorem direction (u v : Point) : ∃ (b : Bool) (w : Point) (g : ℝ),
    |w.1| ≤ 1 ∧ |w.2| ≤ 1 ∧ |g| ≤ |u.1|+|u.2| ∧ ∀ p q : Point,
    dot u (q-p) = g*(coord b q-coord b p)+coord (!b) u*dot w (q-p) ∧
    dot v (q-p) = g*(coord b q-coord b p)+coord (!b) v*dot w (q-p) := by
  have ratio (x y : ℝ) (le : |x| ≤ |y|) : ∃ s, |s| ≤ 1 ∧ x = s*y := by
    by_cases z : y = 0
    · rw [z,abs_zero] at le; exact ⟨0,by norm_num,by rw [abs_nonpos_iff.mp le,zero_mul]⟩
    exact ⟨x/y,by rw [abs_div]; exact (div_le_one (abs_pos.mpr z)).mpr le,(div_mul_cancel₀ _ z).symm⟩
  rcases le_total |u.1-v.1| |u.2-v.2| with h|h
  · obtain ⟨s,hs,eq⟩ := ratio _ _ h
    refine ⟨true, (s,1),u.1-s*u.2,hs,by norm_num,?_,fun p q => ?_⟩
    · exact (abs_sub _ _).trans (by rw [abs_mul]; exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hs))
    · have t : u.1-s*u.2 = v.1-s*v.2 := by linarith
      constructor
      · simp [dot,coord]; ring
      · rw [t]; simp [dot,coord]; ring
  · obtain ⟨s,hs,eq⟩ := ratio _ _ h
    refine ⟨false,(1,s),u.2-s*u.1,by norm_num,hs,?_,fun p q => ?_⟩
    · exact (abs_sub _ _).trans (by rw [abs_mul,add_comm |u.1|]; exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) hs))
    · have t : u.2-s*u.1 = v.2-s*v.1 := by linarith
      constructor
      · simp [dot,coord]; ring
      · rw [t]; simp [dot,coord]; ring

#print axioms direction
#print axioms annulus
end
end ObjectiveTransport.Triple
