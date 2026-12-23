import Pure.ObjectiveApex

/-! Convert a robustly private point of a segment panel to a private line
in its color class. This needs both sides of unsigned rejection. -/
namespace ObjectiveTransport.Triple
open Finset
noncomputable section
variable {p q u v : Point} {e y : ℝ} {K : ℕ}

theorem normSlope {z : Law} (hz : z ∈ cube) (he : 0 < e) (m : e ≤ |pred z p-y|) :
    ∃ u : Point, |u.1| ≤ 1/e ∧ |u.2| ≤ 1/e ∧
      ∀ q, pred z q-y = (pred z p-y)*(1+dot u (q-p)) := by
  have nz := abs_pos.mp (he.trans_le m)
  let a := pred z p-y
  obtain ⟨l,r⟩ := slope_bound hz
  refine ⟨((slope z).1/a,(slope z).2/a),?_,?_,fun q => ?_⟩
  · rw [abs_div]; exact div_le_div₀ (by norm_num) l he m
  · rw [abs_div]; exact div_le_div₀ (by norm_num) r he m
  · have eq : dot ((slope z).1/a,(slope z).2/a) (q-p) = dot (slope z) (q-p)/a := by
      simp [dot]; ring
    rw [eq,← pred_sub,mul_add,mul_one,mul_div_cancel₀ _ nz]; ring

theorem residual {a b c d A B : ℝ} (he : 0 < e)
    (peak : (e ≤ a ∧ e ≤ b) ∨ (a ≤ -e ∧ b ≤ -e))
    (ac : c = a*A) (bd : d = b*B) (far : (1/2 ≤ A ∧ 1/2 ≤ B) ∨ (A ≤ -1/2 ∧ B ≤ -1/2)) :
    (e/2 ≤ c ∧ e/2 ≤ d) ∨ (c ≤ -e/2 ∧ d ≤ -e/2) := by
  rcases peak with ⟨l,r⟩|⟨l,r⟩ <;> rcases far with ⟨s,t⟩|⟨s,t⟩
  · left; constructor <;> nlinarith
  · right; constructor <;> nlinarith
  · right; constructor <;> nlinarith
  · left; constructor <;> nlinarith

abbrev Color (K : ℕ) := Bool × Dye K

def color (b : Bool) (k : Fin (K+1)) (p : Point) : Color K := (b,dye k (coord b p))

theorem tube {w : Row} (hp : p ∈ simplex) (he : 0 < e) (big : 2/e ≤ 2^K) (peak : w.away e p) :
    ∃ (b : Bool) (k : Fin (K+1)) (n : Point), |n.1| ≤ 1 ∧ |n.2| ≤ 1 ∧
      ∀ q ∈ simplex, color b k p = color b k q → |dot n (q-p)| < e/4 → w.away (e/2) q := by
  obtain ⟨u,ul,ur,ae⟩ := normSlope w.left he (peak _ (left_mem_segment ℝ _ _))
  obtain ⟨v,vl,vr,be⟩ := normSlope w.right he (peak _ (right_mem_segment ℝ _ _))
  obtain ⟨b,n,g,nl,nr,gb,de⟩ := direction u v
  obtain ⟨k,ok⟩ := annulus (show |g| ≤ 2^K by linarith [show 1/e+1/e = 2/e by ring])
  refine ⟨b,k,n,nl,nr,fun q hq same near z hz => ?_⟩
  have av := ok _ (coord_mem b hp) _ (coord_mem b hq) (congrArg Prod.snd same)
  have approx (r : Point) (l : |r.1| ≤ 1/e) (t : |r.2| ≤ 1/e) :
      |coord (!b) r * dot n (q-p)| ≤ 1/4 := by
    rw [abs_mul]; have m : |coord (!b) r| ≤ 1/e := by cases b; exact l; exact t
    exact (mul_le_mul m near.le (abs_nonneg _) (by positivity)).trans (by field_simp; exact le_rfl)
  obtain ⟨a,c⟩ := abs_le.mp (approx u ul ur)
  obtain ⟨d,f⟩ := abs_le.mp (approx v vl vr)
  obtain ⟨s,t⟩ := de p q
  have sameSide : (1/2 ≤ 1+dot u (q-p) ∧ 1/2 ≤ 1+dot v (q-p)) ∨
      (1+dot u (q-p) ≤ -1/2 ∧ 1+dot v (q-p) ≤ -1/2) := by
    rcases le_abs.mp av with h|h
    · exact Or.inl ⟨by linarith,by linarith⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
  have mem : pred z q ∈ (fun x => pred x q) '' w.laws := ⟨z,hz,rfl⟩
  rw [w.image] at mem
  rcases residual he (w.sign he peak) (ae q) (be q) sameSide with ⟨l,r⟩|⟨l,r⟩
  · have t := (le_min (show w.y+e/2 ≤ pred w.a q by linarith) (show w.y+e/2 ≤ pred w.b q by linarith)).trans mem.1
    exact le_abs.mpr (Or.inl (by linarith))
  · have t := mem.2.trans (max_le (show pred w.a q ≤ w.y-e/2 by linarith) (show pred w.b q ≤ w.y-e/2 by linarith))
    exact le_abs.mpr (Or.inr (by linarith))

#print axioms tube
end
end ObjectiveTransport.Triple
