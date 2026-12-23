import Pure.ObjectiveMarginSharp

/-! Row-local slope geometry. A signed row consists of two endpoints
of a segment in the probability square. Reflecting both probabilities and
the live answer in 1/2 handles rejection below rather than above. -/
namespace ObjectiveTransport.Envelope
open Margin
noncomputable section
structure Row where
  ends : Bool → ℝ × ℝ
  y : ℝ
  valid : ∀ b, ends b ∈ square
  live : y ∈ Set.Icc (0:ℝ) 1

def Row.hit (w : Row) (t : ℝ) := ∀ b, w.y < pred (w.ends b) t
def Row.peak (w : Row) (t e : ℝ) := ∀ b, w.y + e ≤ pred (w.ends b) t

def M (t : ℝ) := max t (1-t)

variable {a b c d x y e L R : ℝ}

/-- If a row can miss both sides of a point of positive margin then both
misses must be at least e away; their harmonic mean is constrained too. -/
def possible (x e L R : ℝ) := e ≤ L ∧ e ≤ R ∧ e*M x*(L+R) ≤ L*R

theorem necessary {w : Row} (ab : 0 ≤ a) (ax : a ≤ x) (xd : x ≤ d) (du : d ≤ 1)
    (peak : w.peak x e) (ma : ¬ w.hit a) (md : ¬ w.hit d) : possible x e (x-a) (d-x) := by
  unfold Row.hit at ma md; push Not at ma md
  obtain ⟨i,hi⟩ := ma
  obtain ⟨j,hj⟩ := md
  obtain ⟨⟨i₁,i₂⟩,i₃,i₄⟩ := w.valid i
  obtain ⟨⟨j₁,j₂⟩,j₃,j₄⟩ := w.valid j
  have pi := peak i; have pj := peak j
  let z := w.y+e
  have l : 0 ≤ x-a := sub_nonneg.mpr ax
  have r : 0 ≤ d-x := sub_nonneg.mpr xd
  have xl := ab.trans ax; have xu := xd.trans du
  unfold pred at hi hj pi pj
  have A : e*x ≤ (x-a)*z := by
    unfold z; linarith [mul_nonneg l i₃,mul_le_mul_of_nonneg_left hi xl,mul_le_mul_of_nonneg_left pi ab]
  have B : e*(1-x) ≤ (x-a)*(1-z) := by
    unfold z; linarith [mul_le_mul_of_nonneg_left i₂ l,mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr xu),
      mul_le_mul_of_nonneg_left pi (sub_nonneg.mpr (ax.trans xu))]
  have C : e*x ≤ (d-x)*(1-z) := by
    unfold z; linarith [mul_le_mul_of_nonneg_left j₄ r,mul_le_mul_of_nonneg_left hj xl,
      mul_le_mul_of_nonneg_left pj (xl.trans xd)]
  have D : e*(1-x) ≤ (d-x)*z := by
    unfold z; linarith [mul_nonneg r j₁,mul_le_mul_of_nonneg_left hj (sub_nonneg.mpr xu),
      mul_le_mul_of_nonneg_left pj (sub_nonneg.mpr du)]
  refine ⟨by linarith,by linarith,?_⟩
  unfold M; rcases le_total x (1-x) with h|h
  · rw [max_eq_right h]; linarith [mul_le_mul_of_nonneg_right B r,mul_le_mul_of_nonneg_right D l]
  · rw [max_eq_left h]; linarith [mul_le_mul_of_nonneg_right A r,mul_le_mul_of_nonneg_right C l]

/-- A tangent bound attaining equality at R=3L. -/
theorem tangent (he : 0 < e) (h : possible x e L R) :
    16*e*M x ≤ 9*L+R ∧ 16*e*M x ≤ L+9*R := by
  have pos : 0 < L+R := by linarith [h.1,h.2.1]
  exact ⟨le_of_mul_le_mul_right (by linarith [sq_nonneg (3*L-R),h.2.2]) pos,
    le_of_mul_le_mul_right (by linarith [sq_nonneg (3*R-L),h.2.2]) pos⟩

/-- Converse: choose the live value and both extremal laws. Together the
endpoints meet the live answer at every t outside (x−L,x+R). -/
theorem realize (he : 0 < e) (ex : e ≤ x) (xe : e ≤ 1-x) (h : possible x e L R) :
    ∃ w : Row, w.peak x e ∧ ∀ t, t ≤ x-L ∨ x+R ≤ t →
      (∃ b, pred (w.ends b) t ≤ w.y) ∧ (∃ b, w.y ≤ pred (w.ends b) t) := by
  let p := e/L; let q := e/R
  have lp := he.trans_le h.1; have rp := he.trans_le h.2.1
  have pn : 0 < p := div_pos he lp; have qn : 0 < q := div_pos he rp
  have pu : p ≤ 1 := (div_le_one lp).mpr h.1
  have qu : q ≤ 1 := (div_le_one rp).mpr h.2.1
  have sum : M x*(p+q) ≤ 1 := by
    unfold p q; field_simp; linarith [h.2.2]
  have sx := (mul_le_mul_of_nonneg_right (le_max_left x (1-x)) (add_pos pn qn).le).trans sum
  have sy := (mul_le_mul_of_nonneg_right (le_max_right x (1-x)) (add_pos pn qn).le).trans sum
  let z := max e (max (x*p) ((1-x)*q))
  have xl := he.le.trans ex; have xu := he.le.trans xe
  have lo : e ≤ z := le_max_left _ _
  have low : x*p ≤ z := le_max_of_le_right (le_max_left _ _)
  have low' : (1-x)*q ≤ z := le_max_of_le_right (le_max_right _ _)
  have u₁ := mul_le_mul_of_nonneg_left pu xl
  have u₂ := mul_le_mul_of_nonneg_left qu xu
  have u₃ := mul_le_mul_of_nonneg_left pu xu
  have u₄ := mul_le_mul_of_nonneg_left qu xl
  have high : z ≤ 1-(1-x)*p := max_le (by linarith) (max_le (by linarith) (by linarith))
  have high' : z ≤ 1-x*q := max_le (by linarith) (max_le (by linarith) (by linarith))
  have up : z ≤ 1 := by linarith [mul_nonneg xu pn.le]
  let ends (b : Bool) := line x z (if b then p else -q)
  have valid (b) : ends b ∈ square := by
    cases b <;> simp only [ends,line,square,Set.mem_prod,Set.mem_Icc,if_true,if_false,Bool.false_eq_true]
    all_goals refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩ <;> linarith [mul_nonneg xu qn.le,mul_nonneg xl pn.le,
      mul_nonneg xu pn.le,mul_nonneg xl qn.le]
  refine ⟨⟨ends,z-e,valid,by constructor <;> linarith⟩,fun b => ?_,fun t side => ?_⟩
  · simp [ends,line_eval]
  · have pe : L*p = e := mul_div_cancel₀ _ lp.ne'
    have qe : R*q = e := mul_div_cancel₀ _ rp.ne'
    rcases side with h|h
    · refine ⟨⟨true,?_⟩,⟨false,?_⟩⟩ <;> simp [ends,line_eval] <;>
        linarith [mul_le_mul_of_nonneg_right h pn.le,mul_le_mul_of_nonneg_right h qn.le,mul_pos lp qn]
    · refine ⟨⟨false,?_⟩,⟨true,?_⟩⟩ <;> simp [ends,line_eval] <;>
        linarith [mul_le_mul_of_nonneg_right h pn.le,mul_le_mul_of_nonneg_right h qn.le,mul_pos rp pn]

#print axioms necessary
#print axioms tangent
#print axioms realize
end
end ObjectiveTransport.Envelope
