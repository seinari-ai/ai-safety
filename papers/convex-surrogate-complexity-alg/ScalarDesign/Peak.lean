import ScalarDesign.Cuts

/-!
The piece-budget reduction. An ordered subsequence is certified by its
strict increments. Each vertex is one ratio between successive walls; the
two signed outcomes per edge count exactly the missing equalities.
-/

open Finset
open scoped Classical
noncomputable section
namespace ScalarDesign.Peak

/-- A nondecreasing slope word has one piece plus its strict transitions. -/
theorem changes {s : ℕ → ℝ} (hs : Monotone s) (t : ℕ) :
    #((range (t+1)).image s) = 1 + #((range t).filter fun i => s i < s (i+1)) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [range_add_one (n := t+1),image_insert,range_add_one (n := t),filter_insert]
    by_cases he : s t < s (t+1)
    · have hout : s (t+1) ∉ (range (t+1)).image s := by
        intro h
        obtain ⟨i,hi,hi'⟩ := mem_image.mp h
        exact he.not_ge (hi' ▸ hs (Nat.le_of_lt_succ (mem_range.mp hi)))
      have hne : t ∉ (range t).filter (fun i => s i < s (i+1)) := by simp
      rw [if_pos he,← range_add_one,card_insert_of_notMem hout,card_insert_of_notMem hne,ih,add_assoc]
    · have hin : s (t+1) ∈ (range (t+1)).image s :=
        mem_image.mpr ⟨t,mem_range.mpr (Nat.lt_succ_self _),le_antisymm (hs (Nat.le_succ _)) (not_lt.mp he)⟩
      rw [if_neg he,← range_add_one,insert_eq_of_mem hin,ih]

/-- Equal slopes collapse to the same supporting line, so counting the
compressed slope word counts the actual distinct affine forms in the book. -/
theorem line_count {s : ℕ → ℝ} (hs : Monotone s) (t : ℕ) :
    #((range (t+1)).image (Cuts.line s)) = 1 + #((range t).filter fun i => s i < s (i+1)) := by
  rw [← changes hs]
  let slope : (ℝ → ℝ) → ℝ := fun l => l 1 - l 0
  have e : slope ∘ Cuts.line s = s := by ext i; simp [slope,Cuts.line]; ring
  have hinj : Set.InjOn slope ↑((range (t+1)).image (Cuts.line s)) := by
    intro l hl m hm h
    obtain ⟨i,_,rfl⟩ := mem_image.mp hl
    obtain ⟨j,_,rfl⟩ := mem_image.mp hm
    apply Cuts.repeated hs
    exact (congrFun e i).symm.trans (h.trans (congrFun e j))
  have eq := card_image_iff.mpr hinj
  rw [image_image,e] at eq
  exact eq.symm

variable {V E : Type*} (edge : E → Set V)

def posRatio (e : E) (i : V) : ℝ := if i ∈ edge e then 1 else 1/2

def negRatio (e : E) (i : V) : ℝ := if i ∈ edge e then 2 else 4

def Feasible (q : V → ℝ) := ∀ e i, posRatio edge e i ≤ q i ∧ q i ≤ negRatio edge e i

theorem box (hi : ∀ i, ∃ e, i ∈ edge e) (q : V → ℝ) :
    Feasible edge q ↔ ∀ i, 1 ≤ q i ∧ q i ≤ 2 := by
  constructor
  · intro h i
    obtain ⟨e,he⟩ := hi i
    simpa [posRatio,negRatio,he] using h e i
  · intro h e i
    specialize h i
    unfold posRatio negRatio
    split <;> constructor <;> linarith

/-- Converting the actual adjacent difference test to a ratio test on
positive and negative coordinates, respectively. -/
theorem ratios {a b c d u v : ℝ} (hb : 0 < b) (hd : d < 0) (hu : 0 < u) :
    (u*a ≤ v*b ∧ u*c ≤ v*d ↔ a/b ≤ v/u ∧ v/u ≤ c/d) ∧
    (u*a < v*b ↔ a/b < v/u) ∧ (u*c < v*d ↔ v/u < c/d) := by
  rw [div_le_div_iff₀ hb hu,div_lt_div_iff₀ hb hu,le_div_iff_of_neg hd,
    lt_div_iff_of_neg hd,div_mul_eq_mul_div,le_div_iff₀ hu,lt_div_iff₀ hu,mul_comm a u,mul_comm c u]
  simp

def Proper (red : V → Prop) := ∀ e,
  (∃ i ∈ edge e, red i) ∧ (∃ i ∈ edge e, ¬red i)

variable [Fintype V]

/-- Each outcome needs one initial piece and exactly one mandatory tail change. -/
def Budget (q : V → ℝ) := ∀ e,
  2 + #(univ.filter fun i => posRatio edge e i < q i) ≤ Fintype.card V + 1 ∧
  2 + #(univ.filter fun i => q i < negRatio edge e i) ≤ Fintype.card V + 1

theorem save (P : V → Prop) :
    2 + #(univ.filter P) ≤ Fintype.card V + 1 ↔ ∃ i, ¬P i := by
  have h := card_filter_le univ P
  have he : #(univ.filter P) = Fintype.card V ↔ ∀ i, P i := by
    simp [← card_univ,card_filter_eq_iff]
  rw [card_univ] at h
  rw [← not_forall,← he]
  omega

theorem peak_iff (hi : ∀ i, ∃ e, i ∈ edge e) :
    (∃ q, Feasible edge q ∧ Budget edge q) ↔ ∃ red, Proper edge red := by
  constructor
  · rintro ⟨q,hf,hb⟩
    have h := (box edge hi q).mp hf
    refine ⟨fun i => q i = 1,fun e => ?_⟩
    obtain ⟨ha,hc⟩ := hb e
    rw [save] at ha hc
    obtain ⟨i,hi'⟩ := ha
    obtain ⟨j,hj⟩ := hc
    have hx : i ∈ edge e := by
      by_contra hn
      simp only [posRatio,if_neg hn] at hi'; linarith [h i]
    have hy : j ∈ edge e := by
      by_contra hn
      simp only [negRatio,if_neg hn] at hj; linarith [h j]
    rw [posRatio,if_pos hx] at hi'
    rw [negRatio,if_pos hy] at hj
    exact ⟨⟨i,hx,by linarith [h i]⟩,⟨j,hy,by linarith⟩⟩
  · rintro ⟨red,h⟩
    let q : V → ℝ := fun i => if red i then 1 else 2
    refine ⟨q,(box edge hi q).mpr ?_,fun e => ?_⟩
    · intro i; unfold q; split <;> norm_num
    · obtain ⟨⟨i,hi',hr⟩,⟨j,hj,hn⟩⟩ := h e
      rw [save,save]
      exact ⟨⟨i,by simp [q,posRatio,hi',hr]⟩,⟨j,by simp [q,negRatio,hj,hn]⟩⟩

end ScalarDesign.Peak
