import WeakToStrong.Witnesses

/-! A cell has one indivisible truth. The five fractional perturbations are then unavailable. -/
noncomputable section
open Finset
namespace WeakToStrong.Six
variable {d : ℝ} (hd : 0 ≤ d)

def Pure (z : Atom → ℝ) := ∀ i, z i = 0 ∨ z i = (design 0 le_rfl).w i

theorem pure_lower (lt : d < 4/11) {z} (hz : (design d hd).Compatible H z) (hp : Pure z) :
    1/11 ≤ (design d hd).gain student z := by
  obtain ⟨h,hh,hw⟩ := hz
  have total : mass z univ = 5/11 := le_antisymm hw.upper hw.lower
  have near := hw.near
  rw [Design.risk_hard, total, (geometry hd hh).1] at near
  have hm : 3/11 < mass z h := by change 5/11 + 5/11 - 2 * mass z h ≤ d at near; linarith
  have he : (design d hd).gain student z = z 0 + 2*(z 1+z 2+z 3)-5/11 := by
    norm_num [Design.gain_dot, student, small, large, hard, Fin.sum_univ_six, design]
    simp +decide; ring
  rw [he]
  rw [mass, Fin.sum_univ_six] at total
  have h0 : z 0 = 0 ∨ z 0 = 4/11 := hp 0
  have h4 : z 4 = 0 ∨ z 4 = 2/11 := hp 4
  have h5 : z 5 = 0 ∨ z 5 = 2/11 := hp 5
  have h1 := hw.nonneg 1
  have h2 := hw.nonneg 2
  have h3 := hw.nonneg 3
  rcases h0 with h0|h0 <;> rcases h4 with h4|h4 <;> rcases h5 with h5|h5 <;> try linarith
  simp only [H, mem_insert, mem_singleton] at hh
  rcases hh with rfl|rfl|rfl|rfl|rfl <;>
    norm_num [a,b,c,f,g, atom_mass, Fin.sum_univ_six] at hm <;>
    simp +decide at hm <;> linarith

def ya : Atom → ℝ := ![0,1/11,0,0,2/11,2/11]
def yb : Atom → ℝ := ![0,0,1/11,0,2/11,2/11]
def yc : Atom → ℝ := ![0,0,0,1/11,2/11,2/11]

theorem extra (le : 4/11 ≤ d) : (design d hd).Compatible H ya ∧
    (design d hd).Compatible H yb ∧ (design d hd).Compatible H yc := by
  refine ⟨⟨f,by simp [H],?_⟩, ⟨f,by simp [H],?_⟩, ⟨f,by simp [H],?_⟩⟩
  all_goals
    constructor
    · intro i; fin_cases i <;> norm_num [ya,yb,yc]
    · intro i; fin_cases i <;> norm_num [ya,yb,yc,design]
    · norm_num [ya,yb,yc,design,mass,Fin.sum_univ_succ]
    · norm_num [ya,yb,yc,design,mass,Fin.sum_univ_succ]
    · rw [Design.risk_hard]
      norm_num [ya,yb,yc,design,f,atom_mass,Fin.sum_univ_six]
      simp +decide; linarith

theorem pure_upper (p : Atom → ℝ) (hp : Policy p) :
    ∃ z, (design d hd).Compatible H z ∧ Pure z ∧
      (design d hd).gain p z ≤ if d < 4/11 then 1/11 else 0 := by
  have hs : Pure (za 0) ∧ Pure (zb 0) ∧ Pure (zc 0) ∧ Pure (zf 0) ∧ Pure (zg 0) ∧
      Pure ya ∧ Pure yb ∧ Pure yc := by
    repeat' constructor
    all_goals intro i; fin_cases i <;> norm_num [design,za,zb,zc,zf,zg,ya,yb,yc]
  obtain ⟨pa,pb,pc,pf,pg,qa,qb,qc⟩ := hs
  obtain ⟨ha,hb,hc,hf,hg⟩ := worlds hd le_rfl (by norm_num) hd
  have hn := add_nonneg (add_nonneg (hp 1).1 (hp 2).1) (hp 3).1
  split
  · rename_i lt
    by_contra! bad
    have h1 := bad _ ha pa
    have h2 := bad _ hb pb
    have h3 := bad _ hc pc
    have h4 := bad _ hf pf
    have h5 := bad _ hg pg
    simp [Design.gain_dot,design,za,zb,zc,zf,zg,Fin.sum_univ_six,Matrix.cons_val] at h1 h2 h3 h4 h5
    linarith only [h1,h2,h3,h4,h5,(hp 1).2,(hp 2).2,(hp 3).2,(hp 4).1,(hp 5).1]
  · rename_i le
    obtain ⟨wa,wb,wc⟩ := extra hd (not_lt.mp le)
    by_contra! bad
    have h1 := bad _ ha pa
    have h2 := bad _ hb pb
    have h3 := bad _ hc pc
    have h4 := bad _ wa qa
    have h5 := bad _ wb qb
    have h6 := bad _ wc qc
    simp [Design.gain_dot,design,za,zb,zc,ya,yb,yc,Fin.sum_univ_six,Matrix.cons_val] at h1 h2 h3 h4 h5 h6
    linarith only [h1,h2,h3,h4,h5,h6,hn]

theorem pure_law :
    let v : ℝ := if d < 4/11 then 1/11 else 0
    (∃ p, Policy p ∧ ∀ z, (design d hd).Compatible H z → Pure z → v ≤ (design d hd).gain p z) ∧
    (∀ p, Policy p → ∃ z, (design d hd).Compatible H z ∧ Pure z ∧ (design d hd).gain p z ≤ v) := by
  refine ⟨?_, pure_upper hd⟩
  split
  · rename_i lt; exact ⟨student,student_policy,fun _ => pure_lower hd lt⟩
  · exact ⟨hard ∅,policy_hard _,fun _ _ _ => by simp [Design.gain_hard,mass]⟩

end WeakToStrong.Six
