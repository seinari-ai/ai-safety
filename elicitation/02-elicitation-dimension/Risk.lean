import Perspective

/-! # An affine quantile and expected-shortfall experiment

Coordinates `(r,u)` assign weights `α-u`, `r`, `1-α+u-r` to the point zero,
the uniform law on `[0,1]`, and the point one. The level `α` lies strictly
inside the continuous part. The lower tail convention is used throughout.
-/
noncomputable section
open Set Module Filter
open scoped Topology Classical
namespace EDim.Risk

abbrev Chart := ℝ × ℝ

structure Inside (α : ℝ) (p : Chart) : Prop where
  level : 0 < α
  below : α < 1
  left : 0 < p.2
  right : p.2 < p.1
  atom0 : p.2 < α
  atom1 : p.1 - p.2 < 1 - α

variable {α : ℝ} {p : Chart}

lemma Inside.pos (h : Inside α p) : 0 < p.1 := h.left.trans h.right

def cdf (α : ℝ) (p : Chart) (z : ℝ) :=
  if z < 0 then 0 else if z < 1 then α-p.2+p.1*z else 1

def q (p : Chart) := p.2 / p.1

def es (α : ℝ) (p : Chart) := p.2^2/(2*α*p.1)

/-- `z - E[(z-Y)₊]/α` evaluated on the three mixture components. -/
def objective (α : ℝ) (p : Chart) (z : ℝ) := if z < 0 then z else
  if z ≤ 1 then (p.2*z-p.1*z^2/2)/α else (p.2-p.1/2+(α-1)*(z-1))/α

lemma q_inside (h : Inside α p) : 0 < q p ∧ q p < 1 :=
  ⟨div_pos h.left h.pos,(div_lt_iff₀ h.pos).mpr (by simpa using h.right)⟩

/-- The increasing continuous part crosses the level exactly at `u/r`. -/
theorem quantile (h : Inside α p) (z : ℝ) : cdf α p z < α ↔ z < q p := by
  rw [cdf]
  split_ifs with hz h1
  · exact iff_of_true h.level (hz.trans (q_inside h).1)
  · rw [q,lt_div_iff₀ h.pos]; constructor <;> intro h' <;> linarith
  · exact iff_of_false h.below.not_gt (not_lt_of_ge ((q_inside h).2.le.trans (le_of_not_gt h1)))

lemma gap (h : Inside α p) (z : ℝ) :
    es α p - (p.2*z-p.1*z^2/2)/α = (p.2-p.1*z)^2/(2*α*p.1) := by
  have h₁ := h.pos.ne'
  have h₂ := h.level.ne'
  rw [es]; field_simp; ring

/-- The value is expected shortfall and the optimal threshold is unique. -/
theorem expected_shortfall (h : Inside α p) : objective α p (q p) = es α p ∧
    ∀ z, z ≠ q p → objective α p z < es α p := by
  have hd : 0 < 2*α*p.1 := mul_pos (mul_pos (by norm_num) h.level) h.pos
  have interior (z : ℝ) (hne : z ≠ q p) : (p.2*z-p.1*z^2/2)/α < es α p := by
    have ne : p.2-p.1*z ≠ 0 := sub_ne_zero.mpr fun e => hne
      ((div_eq_iff h.pos.ne').mpr (e.trans (mul_comm _ _))).symm
    rw [← sub_pos,gap h]
    exact div_pos (sq_pos_of_ne_zero ne) hd
  obtain ⟨h0,h1⟩ := q_inside h
  constructor
  · rw [objective,if_neg h0.not_gt,if_pos h1.le,eq_comm,← sub_eq_zero,gap h]
    have hq : p.1*q p = p.2 := (mul_comm _ _).trans (div_mul_cancel₀ _ h.pos.ne')
    rw [hq,sub_self]; norm_num
  · intro z hz
    rw [objective]
    split_ifs with hl hr
    · exact hl.trans (div_pos (sq_pos_of_ne_zero h.left.ne') hd)
    · exact interior _ hz
    have hh := interior 1 h1.ne'
    simp only [mul_one,one_pow] at hh
    apply lt_trans _ hh
    rw [div_lt_div_iff_of_pos_right h.level]
    linarith [mul_neg_of_neg_of_pos (sub_neg.mpr h.below) (sub_pos.mpr (lt_of_not_ge hr))]

lemma no_line (h : Inside α p) (v : Chart)
    (ev : ∀ᶠ r : ℝ in 𝓝 0, es α p = es α (p+r • v)) : v = 0 := by
  have pos : ∀ᶠ r : ℝ in 𝓝 0, 0 < p.1+r*v.1 :=
    continuousAt_const.eventually_lt (continuousAt_const.add (continuousAt_id.mul continuousAt_const))
      (by simpa using h.pos)
  have eq : ∀ᶠ r : ℝ in 𝓝 0,
      p.2^2*v.1 = (2*p.2*v.2+r*v.2^2)*p.1 ∨ r = 0 := by
    filter_upwards [ev,pos] with r he hr
    change p.2^2/(2*α*p.1) = (p.2+r*v.2)^2/(2*α*(p.1+r*v.1)) at he
    have ha := h.level
    have hp := h.pos
    have hc := (div_eq_div_iff (by positivity) (by positivity)).mp he
    by_cases hn : r = 0
    · exact Or.inr hn
    left
    apply mul_left_cancel₀ (mul_ne_zero ha.ne' hn)
    linarith only [hc]
  obtain ⟨r,hr,er⟩ := eq.exists_gt
  obtain ⟨s,hs,es'⟩ := eq.exists_lt
  have e := er.resolve_right hr.ne'
  have e' := es'.resolve_right hs.ne
  have H : (r-s)*v.2^2*p.1 = 0 := by linarith only [e,e']
  have hv := sq_eq_zero_iff.mp ((mul_eq_zero.mp ((mul_eq_zero.mp H).resolve_right
    h.pos.ne')).resolve_left (sub_pos.mpr (hs.trans hr)).ne')
  have he : p.2^2*v.1 = 0 := by rw [e,hv]; ring
  exact Prod.ext ((mul_eq_zero.mp he).resolve_left (pow_ne_zero _ h.left.ne')) hv

/-- The quantile costs one; the tail value costs two, as does the pair. -/
theorem dimensions {U : Set Chart} (ho : IsOpen U) (hc : Convex ℝ U) (hn : U.Nonempty)
    (sub : ∀ x ∈ U, Inside α x) : cost U q = 1 ∧ cost U (es α) = 2 ∧
      cost U (fun p => (q p,es α p)) = 2 := by
  have hq : q = normalize := by funext x; rw [q,normalize,smul_eq_mul,mul_comm,div_eq_mul_inv]
  have h := ratio_cost ho hc hn (fun x hx => (sub x hx).pos)
  obtain ⟨x,hx⟩ := hn
  have dim : finrank ℝ Chart = 2 := by rw [finrank_prod,finrank_self]
  refine ⟨by rw [hq,h,finrank_self],(full_at ho hc hx (no_line (sub x hx))).trans dim,?_⟩
  exact (full_at ho hc hx fun v ev => no_line (sub x hx) v
    (ev.mono fun _ he => congrArg Prod.snd he)).trans dim

end EDim.Risk
