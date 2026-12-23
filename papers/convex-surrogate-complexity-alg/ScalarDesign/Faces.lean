import ScalarDesign.Segment

/-!
The ternary matrix construction. Columns are anchors and incidence copies.
The promise consists of their vertices, the anchor-to-copy edges, and one
copy-to-copy edge per triple. All mixtures use nonnegative unnormalized masses.
-/

open Set ConvexReports
open scoped Classical
noncomputable section
namespace ScalarDesign.Faces

structure Triple (A : Type*) where
  x : A
  b : A
  z : A
  xb : x ≠ b
  zb : z ≠ b
  xz : x ≠ z

variable {A J : Type*}

def endpt (t : Triple A) (d : Bool) := if d then t.z else t.x

theorem endpt_ne (t : Triple A) (d : Bool) : endpt t d ≠ t.b := by
  cases d <;> simp [endpt,t.xb,t.zb]

abbrev Atom (A J : Type*) := A ⊕ (J × Bool)

def owner (T : J → Triple A) : Atom A J → A
  | .inl x => x
  | .inr (j,d) => endpt (T j) d

def column (T : J → Triple A) : Atom A J → Option A → ℝ
  | .inl x, a => if a = some x then 0 else 1
  | .inr (j,d), a => if a = some (endpt (T j) d) then 0
      else if a = some (endpt (T j) (!d)) ∨ a = some (T j).b then 1 else 1/2

def bayes (T : J → Triple A) (i k : Atom A J) (p q : ℝ) : Set (Option A) :=
  {a | ∀ b, p * column T i a + q * column T k a ≤ p * column T i b + q * column T k b}

def mix {U : Type*} (p q : ℝ) (F G : U → ℝ) (u : U) := p * F u + q * G u

/-- The complete binary-face input, including the isolated anchors. -/
def Meets {U : Type*} (T : J → Triple A) (L : Atom A J → U → ℝ) (f : U → Option A) :=
  (∀ x, Gap (L (.inl x)) f (bayes T (.inl x) (.inl x) 1 0)) ∧
  (∀ j d p q, 0 ≤ p → 0 ≤ q → 0 < p+q →
    Gap (mix p q (L (.inl (endpt (T j) d))) (L (.inr (j,d)))) f
      (bayes T (.inl (endpt (T j) d)) (.inr (j,d)) p q)) ∧
  (∀ j p q, 0 ≤ p → 0 ≤ q → 0 < p+q →
    Gap (mix p q (L (.inr (j,false))) (L (.inr (j,true)))) f
      (bayes T (.inr (j,false)) (.inr (j,true)) p q))

def mask (t : Triple A) (p q : ℝ) : Set (Option A) :=
  if q < p then {some t.x} else if p < q then {some t.z} else {a | a ≠ some t.b}

theorem forbids (t : Triple A) (p q : ℝ) : some t.b ∉ mask t p q := by
  unfold mask
  split_ifs <;> simp [Ne.symm t.xb,Ne.symm t.zb]

theorem pure_target (T : J → Triple A) (x : A) : bayes T (.inl x) (.inl x) 1 0 = {some x} := by
  ext a
  simp only [bayes,mem_ofPred_eq,mem_singleton_iff,column,one_mul,zero_mul,add_zero]
  constructor
  · intro h
    by_contra e
    specialize h (some x)
    norm_num [e] at h
  · rintro rfl b
    simp
    split <;> norm_num

theorem glue_target (T : J → Triple A) (j : J) (d : Bool) {p q : ℝ} (hp : 0 ≤ p)
    (hs : 0 < p+q) :
    bayes T (.inl (endpt (T j) d)) (.inr (j,d)) p q = {some (endpt (T j) d)} := by
  ext a
  simp only [bayes,mem_ofPred_eq,mem_singleton_iff,column]
  constructor
  · intro h
    by_contra e
    specialize h (some (endpt (T j) d))
    simp only [if_neg e] at h
    split_ifs at h <;> linarith
  · rintro rfl b
    simp only
    split_ifs <;> linarith

theorem pair_target (T : J → Triple A) (j : J) {p q : ℝ}
    (hs : 0 < p+q) :
    bayes T (.inr (j,false)) (.inr (j,true)) p q = mask (T j) p q := by
  let t := T j
  let V := fun a => p * column T (.inr (j,false)) a + q * column T (.inr (j,true)) a
  have casesV (a : Option A) : V a =
      if a = some t.x then q else if a = some t.z then p
      else if a = some t.b then p+q else (p+q)/2 := by
    simp only [V,column,endpt,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_false,if_true,t]
    by_cases hx : a = some (T j).x
    · simp [hx,(T j).xz]
    by_cases hz : a = some (T j).z
    · simp [hz,Ne.symm (T j).xz]
    simp only [hx,hz,false_or,if_false]
    split <;> ring
  have vx : V (some t.x) = q := by simp [casesV]
  have vz : V (some t.z) = p := by simp [casesV,Ne.symm t.xz]
  have minimum (a) : (∀ b, V a ≤ V b) ↔ V a ≤ p ∧ V a ≤ q := by
    refine ⟨fun h => ⟨(h _).trans_eq vz,(h _).trans_eq vx⟩,?_⟩
    rintro ⟨ha,hb⟩ b
    rw [casesV b]; split_ifs <;> linarith
  ext a
  change (∀ b, V a ≤ V b) ↔ a ∈ mask t p q
  rw [minimum]
  rcases lt_trichotomy q p with h|h|h
  · rw [mask,if_pos h,mem_singleton_iff]
    refine ⟨fun he => ?_,fun he => he.symm ▸ (show V (some t.x) ≤ p ∧ V (some t.x) ≤ q by
      rw [vx]; exact ⟨h.le,le_rfl⟩)⟩
    by_contra hn
    rw [casesV,if_neg hn] at he
    split_ifs at he <;> linarith
  · rw [mask,if_neg h.not_lt,if_neg h.symm.not_lt,mem_ofPred_eq]
    constructor
    · rintro he rfl
      rw [casesV] at he
      simp only [Option.some.injEq,Ne.symm t.xb,Ne.symm t.zb,if_false,if_true] at he
      linarith
    · intro hn
      rw [casesV,if_neg hn]
      split_ifs <;> constructor <;> linarith
  · rw [mask,if_neg h.not_gt,if_pos h,mem_singleton_iff]
    constructor
    · intro he
      by_contra hn
      rw [casesV,if_neg hn] at he
      split_ifs at he <;> linarith
    · rintro rfl
      rw [vz]; exact ⟨le_rfl,h.le⟩

theorem meets_iff {U : Type*} (T : J → Triple A) (L : Atom A J → U → ℝ) (f : U → Option A) :
    Meets T L f ↔ (∀ x, Gap (L (.inl x)) f {some x}) ∧
      (∀ j d p q, 0 ≤ p → 0 ≤ q → 0 < p+q →
        Gap (mix p q (L (.inl (endpt (T j) d))) (L (.inr (j,d)))) f {some (endpt (T j) d)}) ∧
      (∀ j p q, 0 ≤ p → 0 ≤ q → 0 < p+q →
        Gap (mix p q (L (.inr (j,false))) (L (.inr (j,true)))) f (mask (T j) p q)) := by
  unfold Meets
  simp_rw [pure_target]
  constructor <;> rintro ⟨h,hg,hp⟩ <;> refine ⟨h,fun j d p q a b c => ?_,fun j p q a b c => ?_⟩
  · simpa only [glue_target T j d a c] using hg j d p q a b c
  · simpa only [pair_target T j c] using hp j p q a b c
  · rw [glue_target T j d a c]; exact hg j d p q a b c
  · rw [pair_target T j c]; exact hp j p q a b c

end ScalarDesign.Faces
