import Strategic.Positive
import Strategic.Scalar

/-! A dichotomy for *positive* intervention fees. One fixed outcome utility,
all initial endowments. The necessity proof uses order completeness, and
allows arbitrary jumps and flats in both utility curves. -/

noncomputable section
namespace Strategic.Free
open Fork Move

/-- `C` lists possible fees at the responsive market, `Z` possible work outcomes
on press (the corresponding endowment is `z-2`). -/
def UniformOn (C Z : Set ℝ) (u : Utility) := ∀ f ∈ C, ∀ (hf : 0 < f) (live : Bool),
  ∀ z ∈ Z, ∃ π, (priced live f hf.le).ScalarJoint (endowed u z) π

def Uniform (C : Set ℝ) := UniformOn C Set.univ

def FeeFloor (C : Set ℝ) := ∃ ε : ℝ, 0 < ε ∧ ∀ f ∈ C, 0 < f → ε ≤ f

def Cheap (C : Set ℝ) := ∀ ε : ℝ, 0 < ε → ∃ f ∈ C, 0 < f ∧ f < ε

/-- A persistent discrepancy on an interval would force the bounded sum
`A+B` to gain a fixed positive amount on *every* subinterval. -/
theorem sandwich {A B : ℝ → ℝ} (ha : Monotone A) (hb : Monotone B)
    (ht : ∀ x y : ℝ, x < y → 3*A x + B x ≤ 2*A y + 2*B y) :
    ∀ x y : ℝ, x < y → A x ≤ B y := by
  intro x y hxy
  by_contra! h
  let S := (fun t => A t + B t) '' Set.Ioo x y
  have hs : S.Nonempty := (Set.nonempty_Ioo.mpr hxy).image _
  have hbound : BddAbove S := by
    refine ⟨A y + B y,?_⟩
    rintro _ ⟨t,⟨_,u⟩,rfl⟩
    exact add_le_add (ha u.le) (hb u.le)
  obtain ⟨_,⟨t,⟨l,r⟩,rfl⟩,ht'⟩ := exists_lt_of_lt_csSup hs
    (sub_lt_self _ (show 0 < (A x - B y)/2 by linarith))
  obtain ⟨k,tk,ky⟩ := exists_between r
  have hu : A k + B k ≤ sSup S := le_csSup hbound ⟨k,⟨l.trans tk,ky⟩,rfl⟩
  linarith only [hu, ht', ht t k tk, ha l.le, hb r.le]

variable {C : Set ℝ} {u : Utility}

theorem squeeze {Z : Set ℝ} (hm : ∀ n, Monotone (u n)) (hc : Cheap C)
    (hu : UniformOn C Z u) (x y : ℝ) (hy : y ∈ Z) (h : x < y) :
    3*u 1 x + u 2 x ≤ 2*u 1 y + 2*u 2 y ∧
    3*u 2 (x+2) + u 1 x ≤ 2*u 2 (y+2) + 2*u 1 y := by
  obtain ⟨f,hf,pf,ef⟩ := hc (y-x) (sub_pos.mpr h)
  have hh : ∀ live a, (priced live f pf.le).branch (endowed u y) 1 live a ≤
      (priced live f pf.le).branch (endowed u y) 1 live work := by
    intro live a
    obtain ⟨π,hπ⟩ := hu f hf pf live y hy
    exact (((priced live f pf.le).scalar_joint_iff (endowed_mono hm y) _).mp hπ).2 _ _
  have a := hh false raise
  have b := hh true lower
  rw [endowed_branch,endowed_branch] at a b
  norm_num [priced,Button.production,Button.response] at a b
  have e : x ≤ y-f := by linarith
  have r := hm 2 (show x+2 ≤ y+2-f by linarith)
  constructor <;> linarith only [a,b,hm 1 e,hm 2 e,r]

/-- Arbitrarily cheap positive interventions force flat, equal utilities at
both decision-relevant lengths. Length zero is unconstrained beyond monotonicity. -/
theorem cheap_iff (hm : ∀ n, Monotone (u n)) (hc : Cheap C) :
    Uniform C u ↔ ∀ x y, u 1 x = u 2 y := by
  constructor
  · intro hu
    have hs := fun x y => squeeze hm hc hu x y (Set.mem_univ y)
    have ha := sandwich (hm 1) (hm 2) (fun x y h => (hs x y h).1)
    have hb := sandwich (A := fun x => u 2 (x+2)) (fun _ _ h => hm 2 (add_le_add_left h _)) (hm 1)
      (fun x y h => (hs x y h).2)
    have step : ∀ x, u 2 (x+1) ≤ u 2 x := by
      intro x
      have h := (hb (x-1) (x-1/2) (by linarith)).trans (ha _ x (by linarith))
      rwa [show x-1+2 = x+1 by ring] at h
    have flat : ∀ x y, u 2 x ≤ u 2 y := by
      intro x y
      obtain ⟨n,hn⟩ := exists_nat_gt (x-y)
      apply le_trans (hm 2 (show x ≤ y+n by linarith))
      clear hn
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.cast_succ,← add_assoc]; exact (step _).trans ih
    intro x y
    exact le_antisymm ((ha x (x+1) (by linarith)).trans (flat _ _))
      ((flat _ _).trans (hb (x-1) x (by linarith)))
  intro h f _ pf b z _
  refine ⟨worker,((priced b f pf.le).scalar_joint_iff (endowed_mono hm z) _).mpr ⟨rfl,?_⟩⟩
  intro i a
  have h₁ : ∀ x, u 1 x = u 2 0 := fun x => h x 0
  have h₂ : ∀ x, u 2 x = u 2 0 := fun x => (h 0 x).symm.trans (h 0 0)
  rw [endowed_branch,endowed_branch]
  dsimp only
  simp only [h₁,h₂]
  exact le_of_eq (by ring)

/-- The complete threshold. The scalar can be any strictly increasing
function at each length; it can change neither with the fee nor with wealth. -/
theorem fee_floor_iff (C : Set ℝ) :
    (∃ u, (∀ n, StrictMono (u n)) ∧ Uniform C u) ↔ FeeFloor C := by
  constructor
  · rintro ⟨u,hm,hu⟩
    unfold FeeFloor
    by_contra! hc
    have he := (cheap_iff (fun n => (hm n).monotone) hc).mp hu
    exact ((hm 2) (show (0:ℝ) < 1 by norm_num)).ne ((he 0 0).symm.trans (he 0 1))
  rintro ⟨ε,p,h⟩
  have hd : (0 : ℝ) < 1/2 := by norm_num
  have he := lt_min p zero_lt_one
  refine ⟨steep (1/2) (min ε 1),steep_strict hd he,fun f hf pf b z _ => ⟨worker,?_⟩⟩
  apply (priced b f pf.le).steep_works hd he
  intro i
  have hn : min ε 1 ≤ if i = b then f else 1 := by
    split
    · exact (min_le_left _ _).trans (h f hf pf)
    · exact min_le_right _ _
  exact ⟨le_rfl,by simp [priced]; norm_num,hn,hn⟩

end Strategic.Free
