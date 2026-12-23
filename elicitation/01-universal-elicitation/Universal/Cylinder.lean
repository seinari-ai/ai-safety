import Universal.Strata
import Mathlib.Tactic.FinCases

/-! # A compact convex family and arbitrary subdivisions of its ruled boundary
Every point off the rim is a singleton. Over `x ∈ S` each boundary point is a
singleton too. Else the whole vertical segment receives one report.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Classical
namespace Universal.Cylinder
open Sites

abbrev E := Fin 3 → ℝ
abbrev Price := E → Row E

def body : Set E := {p | p 0 ∈ UnitSeg ∧ p 1 ∈ UnitSeg ∧ p 2 ∈ UnitSeg ∧ p 0 ^ 2 ≤ p 2}

def rim (x y : I) : E := ![x.val,y.val,x.val^2]

theorem rim_mem (x y : I) : rim x y ∈ body :=
  ⟨x.property,y.property,⟨sq_nonneg _,square x⟩,le_rfl⟩

theorem convex : Convex ℝ body := by
  intro p hp q hq a b ha hb hab
  refine ⟨(convex_Icc _ _) hp.1 hq.1 ha hb hab,(convex_Icc _ _) hp.2.1 hq.2.1 ha hb hab,
    (convex_Icc _ _) hp.2.2.1 hq.2.2.1 ha hb hab,?_⟩
  change (a * p 0 + b * q 0)^2 ≤ a * p 2 + b * q 2
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hp.2.2.2 ha)
    (mul_le_mul_of_nonneg_left hq.2.2.2 hb))
  linarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (p 0 - q 0)),
    congrArg (fun t => t * (a * p 0 ^ 2 + b * q 0 ^ 2)) hab]

theorem compact : IsCompact body := by
  let B : Set E := Set.pi univ (fun _ => UnitSeg)
  have h : body = B ∩ {p : E | p 0 ^ 2 ≤ p 2} := by
    ext p
    simp only [body,mem_inter_iff,mem_ofPred_eq,B,Set.mem_pi,mem_univ,forall_true_left]
    constructor
    · rintro ⟨h₀,h₁,h₂,h⟩
      refine ⟨?_,h⟩
      intro i
      fin_cases i <;> assumption
    · exact fun ⟨h,h'⟩ => ⟨h 0,h 1,h 2,h'⟩
  rw [h]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_le ((continuous_apply 0).pow 2) (continuous_apply 2))

def depth (p : E) := p 2 - p 0 ^ 2

theorem depth_nonneg {p} (hp : p ∈ body) : 0 ≤ depth p := sub_nonneg.mpr hp.2.2.2

theorem rim_eq {p} (hp : p ∈ body) (he : depth p = 0) :
    rim ⟨p 0,hp.1⟩ ⟨p 1,hp.2.1⟩ = p := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · exact (sub_eq_zero.mp he).symm

def splitAt (S : Set I) (a : ℝ) := ∃ u ∈ S, u.val = a

@[simp] theorem split_iff (S : Set I) (x : I) : splitAt S x.val ↔ x ∈ S := by
  constructor
  · rintro ⟨u,hu,he⟩; exact Subtype.ext he ▸ hu
  · exact fun h => ⟨x,h,rfl⟩

def mark (S : Set I) (p : E) := if depth p = 0 ∧ ¬ splitAt S (p 0) then
    ![p 0,0,p 2] else p

@[simp] theorem mark_rim (S : Set I) (x y : I) :
    mark S (rim x y) = if x ∈ S then rim x y else rim x zero := by
  unfold mark
  have hd : depth (rim x y) = 0 := sub_self _
  rw [hd,show rim x y 0 = x.val from rfl,split_iff]
  by_cases hx : x ∈ S <;> simp only [hx,not_true_eq_false,not_false_eq_true,true_and,
    if_true,if_false]; rfl

@[simp] theorem mark_x (S : Set I) (p : E) : mark S p 0 = p 0 := by unfold mark; split <;> rfl
@[simp] theorem mark_z (S : Set I) (p : E) : mark S p 2 = p 2 := by unfold mark; split <;> rfl
@[simp] theorem mark_depth (S : Set I) (p : E) : depth (mark S p) = depth p := by simp [depth]

theorem mark_deep (S : Set I) {p} (h : 0 < depth p) : mark S p = p := if_neg (fun e => h.ne' e.1)

theorem coarsen {S T : Set I} (h : T ⊆ S) (p : E) : mark T (mark S p) = mark T p := by
  unfold mark at *
  by_cases e : depth p = 0 ∧ ¬ splitAt S (p 0)
  · have ne : ¬ splitAt T (p 0) := fun ⟨u,hu,hx⟩ => e.2 ⟨u,h hu,hx⟩
    rw [if_pos e,if_pos (show depth ![p 0,0,p 2] = 0 ∧ ¬ splitAt T (![p 0,0,p 2] 0) from
      ⟨e.1,ne⟩),if_pos ⟨e.1,ne⟩]
    rfl
  · rw [if_neg e]

def Weak (S : Set I) (f : Price) := ∀ p ∈ body, ∀ q ∈ body, f (mark S q) p ≤ f (mark S p) p

def Strict (S : Set I) (f : Price) := ∀ p ∈ body, ∀ q ∈ body,
  mark S p ≠ mark S q → f (mark S q) p < f (mark S p) p

def Sequence (S : Set I) := ∃ f : ℕ → Price, (∀ n, Weak S (f n)) ∧
  ∀ p ∈ body, ∀ q ∈ body, mark S p ≠ mark S q → ∃ n, f n (mark S q) p < f n (mark S p) p

variable {S : Set I} {f : Price}

theorem Strict.weak (h : Strict S f) : Weak S f := by
  intro p hp q hq
  rcases eq_or_ne (mark S p) (mark S q) with eq | ne
  · rw [eq]
  · exact (h _ hp _ hq ne).le

theorem Strict.seq (h : Strict S f) : Sequence S :=
  ⟨fun _ => f, fun _ => h.weak, fun _ hp _ hq ne => ⟨0,h _ hp _ hq ne⟩⟩

/-- Every pair distinguished by `S` is distinguished by some closed part of `S`. -/
theorem distinguish {J : Type*} [Nonempty J] {K : J → Set I} (he : ⋃ n, K n = S)
    {p q} (ne : mark S p ≠ mark S q) : ∃ n, mark (K n) p ≠ mark (K n) q := by
  by_contra! eq
  obtain ⟨n⟩ := ‹Nonempty J›
  have hx : p 0 = q 0 := by simpa using congrFun (eq n) 0
  have hz : p 2 = q 2 := by simpa using congrFun (eq n) 2
  have hd : depth p = depth q := by rw [depth,depth,hx,hz]
  apply ne
  by_cases ht : splitAt S (q 0)
  · obtain ⟨u,hu,hq⟩ := ht
    rw [← he] at hu
    obtain ⟨i,hi⟩ := mem_iUnion.mp hu
    have h : splitAt (K i) (q 0) := ⟨u,hi,hq⟩
    have e := eq i
    unfold mark at e
    rw [hx,if_neg (fun a => a.2 h),if_neg (fun a => a.2 h)] at e
    rw [e]
  · by_cases h : depth q = 0
    · simp only [mark,hd,hx,hz,h,ht,not_false_eq_true,true_and,if_true]
    · have e := eq n
      unfold mark at e
      rw [hd,if_neg (fun a => h a.1),if_neg (fun a => h a.1)] at e
      rw [e]

end Universal.Cylinder
