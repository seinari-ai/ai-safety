import WeakToStrong.Witnesses

/-! The five advertised readouts plus copying: optimize over their actual convex hull. -/
noncomputable section
open Finset
namespace WeakToStrong.Six

/-- Copy receives the unused weight. -/
def Readout (p : Atom → ℝ) : Prop :=
  ∃ u v w x y : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ y ∧ u+v+w+x+y ≤ 1 ∧
    ∀ i, p i = u*hard a i + v*hard b i + w*hard c i + x*hard f i + y*hard g i

theorem Readout.policy {p} (hp : Readout p) : Policy p := by
  obtain ⟨u,v,w,x,y,hu,hv,hw,hx,hy,hs,e⟩ := hp
  intro i
  rw [e]
  constructor
  · repeat' first | apply add_nonneg | exact mul_nonneg (by assumption) (policy_hard _ _).1
  · apply le_trans _ hs
    repeat' first | apply add_le_add | exact mul_le_of_le_one_right (by assumption) (policy_hard _ _).2

/-- The optimizing mixture has a simple affine relation to the unrestricted student. -/
def blend (i : Atom) := (5 + 8 * student i) / 19

theorem blend_mem : Readout blend := by
  refine ⟨3/19,3/19,3/19,5/19,5/19,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,by norm_num,fun i => ?_⟩
  fin_cases i <;> norm_num [blend, student, small, large, hard, a,b,c,f,g] <;> simp +decide <;> norm_num

variable {d : ℝ} (hd : 0 ≤ d)

theorem blend_lower {z} (hz : (design d hd).Compatible H z) :
    3/209 - 8*d/19 ≤ (design d hd).gain blend z := by
  let D := design d hd
  have hl := student_guarantee hd hz
  obtain ⟨h,_,hw⟩ := hz
  have eq : D.gain blend z = (5 * D.gain (hard univ) z + 8 * D.gain student z) / 19 := by
    simp only [Design.gain_dot, mul_sum, ← sum_add_distrib, div_eq_mul_inv, sum_mul]
    exact sum_congr rfl fun i _ => by simp [blend,hard]; ring
  rw [Design.gain_hard, D.total] at eq
  change 3/209 - 8*d/19 ≤ D.gain blend z
  change 1/11 - d ≤ D.gain student z at hl
  linarith [show 5/11 ≤ mass z univ from hw.lower]

private theorem groups {p : Atom → ℝ} {u v w x y : ℝ}
    (e : ∀ i, p i = u*hard a i + v*hard b i + w*hard c i + x*hard f i + y*hard g i) (t : ℝ) :
    let G := (design d hd).gain p
    let A := u+v+w
    let m := A+x+y
    (G (za t) + G (zb t) + G (zc t))/3 = (20*A/3-3*m)/11-t*(m/2-A/6) ∧
    (G (zf t) + G (zg t))/2 = (3*m-6*A)/11-t*(m/2-A/6) := by
  have hp : p = ![u+v+w,u+x+y,v+x+y,w+x+y,x,y] := by
    funext i; rw [e]; fin_cases i <;> norm_num [hard,a,b,c,f,g] <;> simp +decide
  rw [hp]
  simp [Design.gain_dot, design, za, zb, zc, zf, zg, Fin.sum_univ_six, Matrix.cons_val]
  constructor <;> ring

/-- Group averaging acts on the adversary, so this covers nonuniform policies. -/
theorem readout_upper {p} (hp : Readout p) :
    ∃ z, (design d hd).Compatible H z ∧ (design d hd).gain p z ≤ max 0 (3/209-8*d/19) := by
  let t := min d (3/88)
  have ht : 0 ≤ t := le_min hd (by norm_num)
  have ht' : t ≤ 3/88 := min_le_right _ _
  obtain ⟨ha,hb,hc,hf,hg⟩ := worlds hd ht (by linarith) (min_le_left _ _)
  have eq : max 0 (3/209-8*d/19) = 3/209-8*t/19 := by
    unfold t
    rcases le_total d (3/88) with h|h
    · rw [min_eq_left h, max_eq_right (by linarith : 0 ≤ 3/209-8*d/19)]
    · rw [min_eq_right h, max_eq_left (by linarith : 3/209-8*d/19 ≤ 0)]; norm_num
  rw [eq]
  obtain ⟨u,v,w,x,y,_,_,_,_,_,hs,e⟩ := hp
  obtain ⟨h1,h2⟩ := groups hd e t
  let A := u+v+w
  let m := A+x+y
  have hc' : m*(3/209-8*t/19) ≤ 3/209-8*t/19 := mul_le_of_le_one_left (by linarith) hs
  by_contra! bad
  rcases le_total (19*A) (9*m) with h|h
  · have h' := mul_le_mul_of_nonneg_right h ht
    unfold m A at *
    linarith only [h,h',hc',h1,bad _ ha,bad _ hb,bad _ hc]
  · have h' := mul_le_mul_of_nonneg_right h (show 0 ≤ 3/88-t by linarith)
    unfold m A at *
    linarith only [h,h',hc',h2,bad _ hf,bad _ hg]

theorem readout_law :
    let V := max 0 (3/209-8*d/19)
    (∃ p, Readout p ∧ ∀ z, (design d hd).Compatible H z → V ≤ (design d hd).gain p z) ∧
    (∀ p, Readout p → ∃ z, (design d hd).Compatible H z ∧ (design d hd).gain p z ≤ V) := by
  refine ⟨?_, fun _ => readout_upper hd⟩
  rcases le_total 0 (3/209-8*d/19) with h|h
  · rw [max_eq_right h]; exact ⟨blend,blend_mem,fun _ => blend_lower hd⟩
  · rw [max_eq_left h]
    exact ⟨hard ∅, ⟨0,0,0,0,0,by simp [hard]⟩, fun _ _ => by simp [Design.gain_hard, mass]⟩

end WeakToStrong.Six
