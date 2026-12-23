import Strategic.Book

/-! One ledger for a family of possible operators. Vary *only* their response
to paid moves, fixing signal probabilities, outputs, fees and prizes. Although
each operator needs at most two labels, the joint requirement is precisely
arbitrary graph colouring. -/

noncomputable section
namespace Strategic.Robust
open Finset Move Fork
open scoped Classical

variable {I D S : Type} [Fintype I] [Fintype D]

/-- A pair cannot share a label if any one operator makes its quotes cross. -/
def Conflict (X : S → Fork I) (i j : I) := ∃ s, (X s).hi i < (X s).lo j ∨ (X s).hi j < (X s).lo i

def Compatible (X : S → Fork I) (f : I → D) :=
  ∀ s, (X s).env.Joint (ledger f) worker

theorem worker_iff (X : Fork I) (f : I → D) :
    X.env.Joint (ledger f) worker ↔ Intervals.Fits X.lo X.hi f := by
  rw [← X.ledger_iff]
  constructor
  · exact fun h => ⟨worker,h⟩
  rintro ⟨π,h⟩
  exact ((X.joint_iff _ π).mp h).1 ▸ h

theorem conflict_iff (X : S → Fork I) (f : I → D) :
    Compatible X f ↔ ∀ i j, Conflict X i j → f i ≠ f j := by
  simp only [Compatible,worker_iff]
  constructor
  · rintro h i j ⟨s,c⟩ e
    exact c.elim (h s j i e.symm).not_gt (h s i j e).not_gt
  intro h s i j e
  exact not_lt.mp fun bad => h i j ⟨s,Or.inr bad⟩ e

/-- Every vertex keeps the same prize in every model. `R` bounds the range.
Point spacing is one, while tight quotes extend one quarter in either direction. -/
structure Grid (I : Type) [Fintype I] where
  prior : Lottery I
  full : ∀ i, 0 < prior.weight i
  R : ℝ
  pos : 1 ≤ R
  prize : I → ℝ
  lo : ∀ i, 0 ≤ prize i
  hi : ∀ i, prize i ≤ R
  spaced : ∀ i j, i ≠ j → prize i + 1 ≤ prize j ∨ prize j + 1 ≤ prize i

namespace Grid
variable (G : Grid I)

def shift (u v i : I) : ℝ := if i = u ∨ i = v then 1/4 else 1/(16*G.R)

theorem range (u v i : I) : 0 < G.shift u v i ∧ G.shift u v i ≤ 1/4 := by
  have hr : 0 < G.R := zero_lt_one.trans_le G.pos
  unfold shift
  split
  · norm_num
  exact ⟨by positivity,(div_le_iff₀ (by positivity : 0 < 16*G.R)).mpr (by linarith [G.pos])⟩

def model (u v : I) : Fork I where
  prior := G.prior
  full := G.full
  prize := G.prize
  menu i := ⟨1/2,G.shift u v i,G.shift u v i,1/16,1/16,(G.range u v i).1,(G.range u v i).1,
    by linarith [(G.range u v i).2],by linarith [(G.range u v i).2],by norm_num,by norm_num⟩

theorem strict_response (u v i : I) (a : Move) :
    0 < ((G.model u v).menu i).response a ∧ ((G.model u v).menu i).response a < 1 := by
  cases a <;> simp only [model,Button.response] <;> constructor <;> linarith [(G.range u v i).1,(G.range u v i).2]

theorem quotes (u v i : I) :
    (G.model u v).lo i = G.prize i - (if i = u ∨ i = v then 1/4 else G.R) ∧
    (G.model u v).hi i = G.prize i + (if i = u ∨ i = v then 1/4 else G.R) := by
  have hr := zero_lt_one.trans_le G.pos
  have he : (1/16 : ℝ) / G.shift u v i = if i = u ∨ i = v then 1/4 else G.R := by
    unfold shift
    split
    · norm_num
    field_simp
  simp only [Fork.lo,Fork.hi,model,Button.bid,Button.ask,he,and_self]

theorem pair_iff (u v : I) (f : I → D) :
    (G.model u v).env.Joint (ledger f) worker ↔ (u = v ∨ f u ≠ f v) := by
  rw [worker_iff]
  constructor
  · intro h
    by_cases e : u = v
    · exact Or.inl e
    right
    intro eq
    have h₁ := h u v eq
    have h₂ := h v u eq.symm
    rw [(G.quotes u v u).1,(G.quotes u v v).2,if_pos (Or.inl rfl),if_pos (Or.inr rfl)] at h₁
    rw [(G.quotes u v v).1,(G.quotes u v u).2,if_pos (Or.inr rfl),if_pos (Or.inl rfl)] at h₂
    rcases G.spaced u v e with sp | sp <;> linarith
  intro he i j eq
  by_cases e : i = j
  · subst j; exact (G.model u v).valid i
  have not_both : ¬ ((i = u ∨ i = v) ∧ (j = u ∨ j = v)) := by
    rintro ⟨h₁,h₂⟩
    rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;> rcases he with he | he <;> simp_all
  rw [(G.quotes u v i).1,(G.quotes u v j).2]
  split <;> split
  · exact (not_both ⟨by assumption,by assumption⟩).elim
  all_goals linarith [G.hi i,G.lo j,G.pos]

/-- Each scenario has a binary solution; one label is enough for a loop. -/
theorem binary (u v : I) : ∃ f : I → Bool, (G.model u v).env.Joint (ledger f) worker := by
  refine ⟨fun i => decide (i = u), (G.pair_iff ..).mpr ?_⟩
  by_cases e : u = v
  · exact Or.inl e
  exact Or.inr (by simp [Ne.symm e])

/-- Include diagonal scenarios, so an edgeless graph still tests actual games. -/
def family (edge : I → I → Prop) (s : {a : I × I // a.1 = a.2 ∨ edge a.1 a.2}) :=
  G.model s.val.1 s.val.2

theorem realizes (edge : I → I → Prop) (f : I → D) :
    Compatible (G.family edge) f ↔ ∀ i j, i ≠ j → edge i j → f i ≠ f j := by
  constructor
  · intro hc i j hn he
    exact ((G.pair_iff i j f).mp (hc ⟨(i,j),Or.inr he⟩)).resolve_left hn
  rintro h ⟨⟨i,j⟩,hs⟩
  apply (G.pair_iff i j f).mpr
  by_cases he : i = j
  · exact Or.inl he
  exact Or.inr (h i j he (hs.resolve_left he))

/-- Realize any nonempty finite vertex set with canonical rational data. -/
def standard (n : ℕ) (hn : 0 < n) : Grid (Fin n) where
  prior := ⟨fun _ => 1/n, fun _ => by positivity, by simp [nsmul_eq_mul, hn.ne']⟩
  full _ := by positivity
  R := n
  pos := by exact_mod_cast hn
  prize i := i.val
  lo i := by positivity
  hi i := by exact_mod_cast i.isLt.le
  spaced i j ne := by
    rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun e => ne (Fin.ext e)) with h | h
    · left; exact_mod_cast h
    · right; exact_mod_cast h

theorem coloring_iff (n k : ℕ) (hn : 0 < n) (edge : Fin n → Fin n → Prop) :
    (∃ f : Fin n → Fin k, Compatible ((standard n hn).family edge) f) ↔
    ∃ f : Fin n → Fin k, ∀ i j, i ≠ j → edge i j → f i ≠ f j :=
  exists_congr ((standard n hn).realizes edge)

theorem clique_iff (n k : ℕ) (hn : 0 < n) :
    (∃ f : Fin n → Fin k, Compatible ((standard n hn).family (fun _ _ => True)) f) ↔ n ≤ k := by
  rw [coloring_iff]
  constructor
  · rintro ⟨f,h⟩
    have hi : Function.Injective f := fun i j e => Classical.byContradiction fun ne => h i j ne trivial e
    simpa using Fintype.card_le_of_injective f hi
  intro h
  exact ⟨Fin.castLE h,fun i j ne _ e => ne (Fin.ext (congrArg (fun t : Fin k => t.val) e))⟩

end Grid
end Strategic.Robust
