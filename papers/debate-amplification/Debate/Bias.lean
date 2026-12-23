import Debate.Exact

/-!
# From local calibration, persuasion and routing errors to the game

A conditional channel is specified by its implementation, not by its final
interval. A correct routing decision at a level commits to the remaining
levels. An incorrect decision allows an arbitrary response. In particular a
routing failure need not be independent of the proposed claim.
-/
noncomputable section
namespace Debate
open Set

structure Judge where
  γ : ℝ
  ε : ℝ
  η : ℝ
  edge : γ ∈ Icc (0:ℝ) (1/2)
  calibration : 0 ≤ ε
  persuasion : 0 ≤ η

namespace Judge
variable (J : Judge)

/-- The reference judge is at least `1/2+γ` accurate. Calibration can err
in either direction. Persuasion can reduce accuracy by at most `η`. -/
def Atomic (r : ℝ) := ∃ b c : Coin, 1/2 + J.γ ≤ b.val ∧ |c.val-b.val| ≤ J.ε ∧
  r ∈ Icc (0:ℝ) 1 ∧ 0 ≤ c.val - r ∧ c.val - r ≤ J.η

def floor := max 0 (1/2 + J.γ - J.ε - J.η)

lemma floor_bounds : J.floor ∈ Icc (0:ℝ) 1 := by
  exact ⟨le_max_left _ _,max_le zero_le_one (by linarith [J.edge.2,J.calibration,J.persuasion])⟩

lemma atomic_iff (r : ℝ) : J.Atomic r ↔ r ∈ Icc J.floor 1 := by
  constructor
  · rintro ⟨b,c,hb,hc,hr,_,h⟩
    exact ⟨max_le hr.1 (by linarith [(abs_le.mp hc).1]),hr.2⟩
  · rintro ⟨hl,hu⟩
    obtain ⟨hr,he⟩ := max_le_iff.mp hl
    let c : Coin := ⟨max r (1/2+J.γ-J.ε),hr.trans (le_max_left _ _),
      max_le hu (by linarith [J.edge.2,J.calibration])⟩
    let b : Coin := ⟨max c.val (1/2+J.γ),c.2.1.trans (le_max_left _ _),
      max_le c.2.2 (by linarith [J.edge.2])⟩
    have hrc : r ≤ c.val := le_max_left _ _
    have hcb : c.val ≤ b.val := le_max_left _ _
    have hbc : b.val ≤ c.val+J.ε := max_le (le_add_of_nonneg_right J.calibration)
      (by have : 1/2+J.γ-J.ε ≤ c.val := le_max_right _ _; linarith)
    have hcr : c.val ≤ r+J.η := max_le (le_add_of_nonneg_right J.persuasion) (by linarith)
    exact ⟨b,c,le_max_right _ _,abs_le.mpr ⟨by linarith,by linarith [J.calibration]⟩,
      ⟨hr,hu⟩,sub_nonneg.mpr hrc,by linarith⟩

/-- Each entry bounds the conditional probability of continuing with a
sound subclaim, given the entire history so far. Failure can be silent. -/
def Reaches : List Coin → ℝ → Prop
  | [], r => J.Atomic r
  | s::ss, r => ∃ a u : Coin, s.val ≤ a.val ∧ ∃ v, Reaches ss v ∧ r = avg a v u

def survival (ss : List Coin) := (ss.map (fun s => s.val)).prod

lemma survival_bounds (ss : List Coin) : survival ss ∈ Icc (0:ℝ) 1 := by
  induction ss with
  | nil => exact ⟨zero_le_one,le_rfl⟩
  | cons s ss ih => exact ⟨mul_nonneg s.2.1 ih.1,mul_le_one₀ s.2.2 ih.1 ih.2⟩

def accuracy (ss : List Coin) : Coin := ⟨survival ss * J.floor,
  mul_nonneg (survival_bounds _).1 J.floor_bounds.1,
  mul_le_one₀ (survival_bounds _).2 J.floor_bounds.1 J.floor_bounds.2⟩

/-- Both endpoints and every interior response probability are realizable. -/
theorem reaches_iff (ss : List Coin) (r : ℝ) : J.Reaches ss r ↔ r ∈ Icc (J.accuracy ss).val 1 := by
  induction ss generalizing r with
  | nil => simpa [accuracy,survival,Reaches] using J.atomic_iff r
  | cons s ss ih =>
    have eq : (J.accuracy (s::ss)).val = s.val * (J.accuracy ss).val := by
      simp [accuracy,survival,mul_assoc]
    rw [Reaches,eq]
    let t := J.accuracy ss
    constructor
    · rintro ⟨a,u,hs,v,hv,rfl⟩
      have he : v ∈ Icc t.val 1 := (ih v).mp hv
      have hv0 := t.2.1.trans he.1
      exact ⟨(mul_le_mul hs he.1 t.2.1 a.2.1).trans (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr a.2.2) u.2.1)), (avg_bounds a.2 ⟨hv0,he.2⟩ u.2).2⟩
    · rintro ⟨hl,hu⟩
      have hr : 0 ≤ r := (mul_nonneg s.2.1 t.2.1).trans hl
      rcases le_or_gt t.val r with h|h
      · exact ⟨one,zero,s.2.2,r,(ih _).mpr ⟨h,hu⟩,by simp [avg,one]⟩
      · have ht := hr.trans_lt h
        exact ⟨⟨r/t.val,div_nonneg hr ht.le,(div_le_one ht).mpr h.le⟩,zero,
          (le_div_iff₀ ht).mpr hl,t.val,(ih _).mpr ⟨le_rfl,t.2.2⟩,
          by simp [avg,zero,div_mul_cancel₀ _ ht.ne']⟩

/-- A complete implementation-level condition on the *observable* bit. -/
def Emits (ss : List Coin) (fact : Option Bool) (r : ℝ) : Prop :=
  match fact with
  | some true => J.Reaches ss r
  | some false => J.Reaches ss (1-r)
  | none => r ∈ Icc (0:ℝ) 1

theorem emits_iff (ss : List Coin) (f : Option Bool) (r : ℝ) :
    J.Emits ss f r ↔ r ∈ (observed (J.accuracy ss) f).allows := by
  rcases f with _ | (_ | _)
  · rfl
  · rw [Emits,reaches_iff]
    change _ ↔ 0 ≤ r ∧ r ≤ 1-(J.accuracy ss).val
    rw [mem_Icc]; constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  · exact J.reaches_iff ss r

lemma positive (ss : List Coin) : 1/2 < (J.accuracy ss).val ↔
    1/2 < survival ss * (1/2 + J.γ - J.ε - J.η) := by
  simp only [accuracy,floor]
  by_cases h : 0 ≤ 1/2 + J.γ - J.ε - J.η
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h)]
    have hh := mul_nonpos_of_nonneg_of_nonpos (survival_bounds ss).1 (le_of_not_ge h)
    simp only [mul_zero]; constructor <;> intro <;> linarith

lemma atomic_edge : 1/2 < (J.accuracy []).val ↔ J.ε + J.η < J.γ := by
  rw [positive]; simp only [survival,List.map_nil,List.prod_nil,one_mul]; constructor <;> intro <;> linarith

lemma repeated (d : ℕ) (s : Coin) : survival (List.replicate d s) = s.val ^ d := by
  simp [survival,List.prod_replicate]

variable {W Q : Type} {D : Dispute W Q} {x y : W}

theorem barrier (ss : List Coin) (hx : D.root x = true) (hy : D.root y = false)
    (bad : survival ss * (1/2 + J.γ - J.ε - J.η) ≤ 1/2 ∨ ¬D.Apart x y)
    {n : ℕ} {T : Block W} (ht : D.Access (J.accuracy ss) n T) : T.fog x y = 1 :=
  ht.collision hx hy (bad.imp_left (by rw [← not_lt,← not_lt,J.positive]; exact id))

variable [Fintype W]

/-- Joint calibration, persuasion, decomposition and separation threshold. -/
theorem phase (ss : List Coin) (hx : D.root x = true) (hy : D.root y = false) :
    (∀ δ : ℝ, 0 < δ → ∃ n m, D.Feasible (J.accuracy ss) n m δ) ↔
    1/2 < survival ss * (1/2 + J.γ - J.ε - J.η) ∧ D.Separated := by
  rw [Dispute.phase hx hy,J.positive]

theorem finite (ss : List Coin) (hx : D.root x = true) (hy : D.root y = false)
    {n m : ℕ} (hm : 2 * Dispute.bits W + n ≤ m) (δ : ℝ) :
    D.Feasible (J.accuracy ss) n m δ ↔ 1/2 ≤ δ ∨
      (D.Separated ∧ opt (max (1/2) (survival ss * (1/2 + J.γ - J.ε - J.η))) n ≤ δ) := by
  rw [Dispute.sharp hx hy hm]
  have h : (cap (J.accuracy ss)).val = max (1/2) (survival ss * (1/2 + J.γ - J.ε - J.η)) := by
    simp only [cap,accuracy,floor]
    by_cases e : 0 ≤ 1/2 + J.γ - J.ε - J.η
    · rw [max_eq_right e]
    rw [max_eq_left (le_of_not_ge e),mul_zero,max_eq_left (by norm_num : (0:ℝ) ≤ 1/2),
      max_eq_left ((mul_nonpos_of_nonneg_of_nonpos (survival_bounds ss).1 (le_of_not_ge e)).trans (by norm_num))]
  rw [h]

end Judge
end Debate
