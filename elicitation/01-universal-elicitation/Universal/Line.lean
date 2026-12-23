import Universal.Series

/-! # One affine dimension, including arbitrary holes in the domain
Every wrong point must avoid the closed interval spanned by each rival cell.
Countably many admissible binary cuts suffice even for an arbitrary report space.
-/
noncomputable section
open Set Filter MeasureTheory Elicitation Topology TopologicalSpace
open scoped Classical
namespace Universal.Line

variable {X R : Type*} {x : X → ℝ} {Γ : X → R}

def band (x : X → ℝ) (Γ : X → R) (r : R) : Set ℝ :=
  {t | ∃ a b, Γ a = r ∧ Γ b = r ∧ x a ≤ t ∧ t ≤ x b}

def inside (x : X → ℝ) (Γ : X → R) (r : R) : Set ℝ :=
  {t | ∃ a b, Γ a = r ∧ Γ b = r ∧ x a < t ∧ t < x b}

def Compatible (x : X → ℝ) (Γ : X → R) :=
  ∀ p r, Γ p ≠ r → x p ∉ closure (band x Γ r)

def cuts (x : X → ℝ) (Γ : X → R) : Set ℝ := {t | ∀ r, t ∉ inside x Γ r}

private theorem open_inside (r : R) : IsOpen (inside x Γ r) := by
  rw [isOpen_iff_forall_mem_open]
  rintro t ⟨a,b,ha,hb,h₁,h₂⟩
  exact ⟨Ioo (x a) (x b),fun z hz => ⟨a,b,ha,hb,hz.1,hz.2⟩,isOpen_Ioo,h₁,h₂⟩

theorem Compatible.eq (h : Compatible x Γ) {p q} (he : x p = x q) : Γ p = Γ q := by
  by_contra ne
  exact h p _ ne (subset_closure ⟨q,q,rfl,rfl,he.ge,he.le⟩)

private theorem unique (h : Compatible x Γ) {t r s} (a : t ∈ inside x Γ r)
    (b : t ∈ inside x Γ s) : r = s := by
  obtain ⟨a,b,ha,hb,h₁,h₂⟩ := a
  obtain ⟨c,d,hc,hd,h₃,h₄⟩ := ‹t ∈ inside x Γ s›
  by_contra ne
  rcases le_total (x a) (x c) with le|le
  · exact h c _ (hc.trans_ne (Ne.symm ne)) (subset_closure ⟨a,b,ha,hb,le,(h₃.trans h₂).le⟩)
  · exact h a _ (ha.trans_ne ne) (subset_closure ⟨c,d,hc,hd,le,(h₁.trans h₄).le⟩)

/-- A cut may lie at a common limit of two cells; it need not be rational or
belong to the domain. -/
theorem between (h : Compatible x Γ) {p q} (ne : Γ p ≠ Γ q) (lt : x p < x q) :
    ∃ t ∈ cuts x Γ, t ∈ Ioo (x p) (x q) := by
  by_contra! hn
  have hit (t) (ht : t ∈ Ioo (x p) (x q)) : ∃ r, t ∈ inside x Γ r := by
    by_contra! no
    exact hn t no ht
  obtain ⟨t,ht⟩ := nonempty_Ioo.mpr lt
  obtain ⟨r,hr⟩ := hit t ht
  let V := ⋃ s ∈ ({r}ᶜ : Set R), inside x Γ s
  have cov : Ioo (x p) (x q) ⊆ inside x Γ r ∪ V := by
    intro u hu
    obtain ⟨s,hs⟩ := hit u hu
    by_cases eq : s = r
    · exact Or.inl (eq ▸ hs)
    · exact Or.inr (mem_iUnion₂.mpr ⟨s,eq,hs⟩)
  have all : Ioo (x p) (x q) ⊆ band x Γ r := by
    intro u hu
    rcases cov hu with ⟨a,b,ha,hb,l,g⟩ | hv
    · exact ⟨a,b,ha,hb,l.le,g.le⟩
    obtain ⟨z,_,hz,hv'⟩ := isPreconnected_Ioo _ _ (open_inside r)
      (isOpen_biUnion fun s _ => open_inside s) cov ⟨t,ht,hr⟩ ⟨u,hu,hv⟩
    obtain ⟨s,hs,hz'⟩ := mem_iUnion₂.mp hv'
    exact (hs (unique h hz' hz)).elim
  have both := closure_mono all
  rw [closure_Ioo lt.ne] at both
  exact ne ((by_contradiction fun e => h p r e (both ⟨le_rfl,lt.le⟩)).trans
    (by_contradiction fun e => h q r e (both ⟨lt.le,le_rfl⟩)).symm)

variable {Y : Type*} [MeasurableSpace Y] {P : Set (ProbabilityMeasure Y)}

/-- Every observable, on all laws where its absolute risk is finite, is affine
in a common scalar observable. -/
def OneDim (u : Tests P) := ∀ f : Y → ℝ, Measurable f → ∃ a b : ℝ, ∀ p : P,
  Integrable f p.val.toMeasure → (∫ y, f y ∂p.val.toMeasure) = a + b * expect p u

variable {γ : P → R} {u : Tests P}

theorem necessary (d : OneDim u) (h : AllCountable γ) :
    Compatible (fun p => expect p u) γ := by
  intro p r ne hp
  obtain ⟨t,ht,lim⟩ := mem_closure_iff_seq_limit.mp hp
  choose l b hl hb lo hi using ht
  let Q := insert p.val (range (fun n => (l n).val) ∪ range (fun n => (b n).val))
  have sub : Q ⊆ P := by
    rintro _ (rfl | ⟨n,rfl⟩ | ⟨n,rfl⟩)
    · exact p.property
    · exact (l n).property
    · exact (b n).property
  obtain ⟨L,hL⟩ := h Q sub (((countable_range _).union (countable_range _)).insert _)
  choose A B H using fun s => d (L s) (hL.1 s).1
  let F (s : R) (v : ℝ) := A s + B s * v
  have better (q : P) (hq : q.val ∈ Q) (s : R) (hn : γ q ≠ s) :
      F (γ q) (expect q u) < F s (expect q u) := by
    unfold F
    rw [← H _ q ((hL.1 _).2 ⟨_,hq⟩),← H _ q ((hL.1 _).2 ⟨_,hq⟩)]
    exact (singleton_min_iff _ _).mp (hL.2 ⟨_,hq⟩) s hn
  have le (n : ℕ) : F r (t n) ≤ F (γ p) (t n) := by
    have left := better (l n) (Or.inr (Or.inl (mem_range_self n))) (γ p) ((hl n).trans_ne ne.symm)
    have right := better (b n) (Or.inr (Or.inr (mem_range_self n))) (γ p) ((hb n).trans_ne ne.symm)
    rw [hl] at left
    rw [hb] at right
    unfold F at left right ⊢
    rcases le_total (B r) (B (γ p)) with vv|vv
    · linarith only [left,mul_le_mul_of_nonneg_right vv (sub_nonneg.mpr (lo n))]
    · linarith only [right,mul_le_mul_of_nonneg_right vv (sub_nonneg.mpr (hi n))]
  have ct (s : R) : Continuous (F s) := by unfold F; fun_prop
  exact (better p (mem_insert _ _) _ ne).not_ge (le_of_tendsto_of_tendsto
    ((ct r).continuousAt.tendsto.comp lim) ((ct (γ p)).continuousAt.tendsto.comp lim)
    (Eventually.of_forall le))

variable (u : Tests P) (γ : P → R)

abbrev Cut := cuts (fun p => expect p u) γ

def high (t : Cut u γ) (r : R) := ∃ p, γ p = r ∧ t.val < expect p u

def charge (t : Cut u γ) : Tests P :=
  ⟨fun _ => t.val,measurable_const,fun _ => integrable_const _⟩ - u

theorem charge_eq (p : P) (t : Cut u γ) : expect p (charge u γ t) = t.val - expect p u := by
  rw [charge,map_sub]
  congr 1
  change (∫ _ : Y, t.val ∂p.val.toMeasure) = _
  rw [integral_const,probReal_univ,one_smul]

theorem low {p : P} {t : Cut u γ} (h : expect p u < t.val) : ¬high u γ t (γ p) := by
  rintro ⟨q,hq,h'⟩
  exact t.property (γ p) ⟨p,q,rfl,hq,h,h'⟩

def hinge (t : Cut u γ) : Witness γ := by
  refine ⟨fun r => if high u γ t r then charge u γ t else 0,fun e => ?_⟩
  rcases e with ⟨⟨p,q⟩,hne⟩
  simp only [weakDrift,sub_nonneg]
  split_ifs with h k k
  · exact le_rfl
  · rw [map_zero,charge_eq,sub_nonpos]
    exact le_of_not_gt (fun he => low u γ he h)
  · rw [map_zero,charge_eq,sub_nonneg]
    exact le_of_not_gt (fun he => h ⟨p,rfl,he⟩)
  · exact le_rfl

theorem sufficient (h : Compatible (fun p => expect p u) γ) : Elicitable γ := by
  rcases isEmpty_or_nonempty (Cut u γ) with empty|has
  · apply extend_active γ 0
    intro p q ne
    rcases lt_trichotomy (expect p u) (expect q u) with lt|eq|gt
    · obtain ⟨t,ht,_⟩ := between h ne lt
      exact isEmptyElim (⟨t,ht⟩ : Cut u γ)
    · exact (ne (h.eq eq)).elim
    · obtain ⟨t,ht,_⟩ := between h ne.symm gt
      exact isEmptyElim (⟨t,ht⟩ : Cut u γ)
  let T := denseSeq (Cut u γ)
  have sep (p q : P) (ne : γ p ≠ γ q) (lt : expect p u < expect q u) :
      ∃ n, expect p u < (T n).val ∧ (T n).val < expect q u := by
    obtain ⟨t,ht,hin⟩ := between h ne lt
    exact (denseRange_denseSeq (Cut u γ)).exists_mem_open
      (isOpen_Ioo.preimage continuous_subtype_val) ⟨⟨t,ht⟩,hin⟩
  have cov : Covers (fun n => hinge u γ (T n)) := by
    rintro ⟨⟨p,q⟩,hne⟩
    have ne : γ p ≠ γ q := hne
    rcases lt_trichotomy (expect p u) (expect q u) with lt|eq|gt
    · obtain ⟨n,a,b⟩ := sep p q ne lt
      refine ⟨n,?_⟩
      simp only [weakDrift,hinge,if_neg (low u γ a),if_pos (show high u γ (T n) (γ q) from ⟨q,rfl,b⟩),
        charge_eq,map_zero,sub_zero,sub_pos,a]
    · exact (ne (h.eq eq)).elim
    · obtain ⟨n,a,b⟩ := sep q p ne.symm gt
      refine ⟨n,?_⟩
      simp only [weakDrift,hinge,if_neg (low u γ a),if_pos (show high u γ (T n) (γ p) from ⟨p,rfl,b⟩),
        charge_eq,map_zero,sub_pos,sub_neg,b]
  apply cov.elicit
  refine ⟨fun k n => ‖(T n).val‖ + k,fun i => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_ge (expect i.1 (normTest u))
  refine ⟨k,fun n => ?_⟩
  simp only [costs,hinge]
  split_ifs
  · refine le_trans (integral_mono (((charge u γ (T n)).property.2 i.1).norm)
      ((integrable_const ‖(T n).val‖).add ((u.property.2 i.1).norm)) (fun y => norm_sub_le _ _)) ?_
    simp only [Pi.add_apply]
    rw [integral_add (integrable_const _) ((u.property.2 i.1).norm),integral_const,probReal_univ,one_smul]
    exact add_le_add_right hk _
  · change (∫ _ : Y, ‖(0:ℝ)‖ ∂i.1.val.toMeasure) ≤ _
    rw [norm_zero,integral_zero]
    positivity

theorem classification (d : OneDim u) :
    (Elicitable γ ↔ Compatible (fun p => expect p u) γ) ∧
    (Elicitable γ ↔ AllCountable γ) ∧ (Elicitable γ ↔ Irreversible (weakDrift γ)) := by
  have h := fun h : AllCountable γ => sufficient u γ (necessary d h)
  exact ⟨⟨fun t => necessary d (allCountable_of_irreversible t.irreversible),sufficient u γ⟩,
    ⟨fun t => allCountable_of_irreversible t.irreversible,h⟩,
    ⟨Elicitable.irreversible,fun t => h (allCountable_of_irreversible t)⟩⟩

/-- The statement covers every subfamily of the two-outcome simplex. -/
def bernoulli (D : Set (ProbabilityMeasure Bool)) : Tests D :=
  ⟨fun b => if b then 1 else 0,measurable_of_finite _,fun _ => Integrable.of_finite⟩

theorem binary (D : Set (ProbabilityMeasure Bool)) : OneDim (bernoulli D) := by
  intro f _
  refine ⟨f false,f true - f false,fun p _ => ?_⟩
  have mass := sum_measureReal_singleton (μ := p.val.toMeasure) Finset.univ
  rw [Finset.coe_univ,probReal_univ,Fintype.sum_bool] at mass
  change _ = _ + _ * ∫ b, (if b then (1:ℝ) else 0) ∂p.val.toMeasure
  rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite]
  simp only [Fintype.sum_bool,smul_eq_mul,Bool.false_eq_true,if_false,if_true,mul_one,mul_zero,add_zero]
  rw [show p.val.toMeasure.real {false} = 1 - p.val.toMeasure.real {true} by linarith]
  ring

end Universal.Line
