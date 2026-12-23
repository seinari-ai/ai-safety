import WeakToStrong.Threshold

/-!
The action-side boundary of the cut argument. For classes containing copying,
testing two-rule averages already detects every failure of closure.
-/
noncomputable section
open Finset
namespace WeakToStrong.Actions
variable {X : Type} [DecidableEq X]

def Closed (A : Finset (Finset X)) := ∀ s ∈ A, ∀ t ∈ A, s ∩ t ∈ A ∧ s ∪ t ∈ A

def Respects (A : Finset (Finset X)) (p : X → ℝ) :=
  (∀ i, (∀ s ∈ A, i ∉ s) → p i ≤ 0) ∧
  (∀ i j, (∀ s ∈ A, i ∈ s → j ∈ s) → p i ≤ p j)

variable {A : Finset (Finset X)}

theorem mix_respects {r : ↥A → ℝ} (hr : r ∈ stdSimplex ℝ _) :
    Respects A (Design.mix Subtype.val r) := by
  constructor
  · exact fun i h => avg_le hr fun s => by simp [hard,h s.val s.property]
  · intro i j h
    apply avg_mono hr
    intro s
    by_cases hi : i ∈ s.val
    · simp [hard,hi,h _ s.property hi]
    · simpa [hard,hi] using (policy_hard s.val j).1

/-- Each active point has a least allowed support; the cut is their union. -/
theorem closed_cuts (zero : ∅ ∈ A) (cl : Closed A) {p} (hp : Respects A p) :
    Design.Cuts (fun s : ↥A => s.val) p := by
  intro s upper pos
  classical
  obtain ⟨u,hu,maximal⟩ := (A.filter fun u => u ⊆ s).exists_max_image card
    ⟨∅,mem_filter.mpr ⟨zero,empty_subset _⟩⟩
  obtain ⟨ha,hs⟩ := mem_filter.mp hu
  refine ⟨⟨u,ha⟩, Subset.antisymm hs ?_⟩
  intro i hi
  have ex : ∃ t ∈ A, i ∈ t := by
    by_contra! bad
    exact (pos i hi).not_ge (hp.1 i bad)
  obtain ⟨t,ht,hit⟩ := ex
  obtain ⟨v,hv,minimal⟩ := (A.filter fun v => i ∈ v).exists_min_image card
    ⟨t,mem_filter.mpr ⟨ht,hit⟩⟩
  obtain ⟨hv',hiv⟩ := mem_filter.mp hv
  have vs : v ⊆ s := by
    intro j hj
    by_contra hjs
    apply (upper i hi j hjs).not_ge
    apply hp.2 i j
    intro w hw hiw
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := v) (s₂ := w))
      (minimal _ (mem_filter.mpr ⟨(cl v hv' w hw).1,mem_inter.mpr ⟨hiv,hiw⟩⟩))
    exact (mem_inter.mp (eq.symm ▸ hj : j ∈ v ∩ w)).2
  have eq := eq_of_subset_of_card_le (subset_union_left (s₁ := u) (s₂ := v))
    (maximal _ (mem_filter.mpr ⟨(cl u ha v hv').2,union_subset hs vs⟩))
  exact eq.ge (mem_union_right u hiv : i ∈ u ∪ v)

def mid (s t : Finset X) (i : X) := (hard s i + hard t i) / 2

private theorem mid_respects {s t} (hs : s ∈ A) (ht : t ∈ A) : Respects A (mid s t) := by
  constructor
  · intro i h; simp [mid,hard,h _ hs,h _ ht]
  · intro i j h
    have mono (u) (hu : u ∈ A) : hard u i ≤ hard u j := by
      by_cases hi : i ∈ u
      · simp [hard,hi,h _ hu hi]
      · simpa [hard,hi] using (policy_hard u j).1
    exact div_le_div_of_nonneg_right (add_le_add (mono _ hs) (mono _ ht)) (by norm_num)

/-- Missing intersection or union gives a strict cut separating an equal mixture
from every available hard action. This is the witness used in the one-column game. -/
theorem closed_iff (zero : ∅ ∈ A) : Closed A ↔
    ∀ s ∈ A, ∀ t ∈ A, Design.Cuts (fun x : ↥A => x.val) (mid s t) := by
  refine ⟨fun _cl _ hs _ ht => closed_cuts zero _cl (mid_respects hs ht), ?_⟩
  intro h s hs t ht
  have pass (u) (r : ℝ) (hr : 0 ≤ r) (level : ∀ i, i ∈ u ↔ r < mid s t i) : u ∈ A := by
    obtain ⟨j,rfl⟩ := h s hs t ht u
      (fun i hi k hk => (not_lt.mp (mt (level k).mpr hk)).trans_lt ((level i).mp hi))
      (fun i hi => hr.trans_lt ((level i).mp hi))
    exact j.property
  constructor
  · apply pass _ (1/2) (by norm_num)
    intro i; by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> norm_num [mid,hard,a,b]
  · apply pass _ 0 le_rfl
    intro i; by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> norm_num [mid,hard,a,b]

/-- Exact restricted minimax theorem in the calibrated anchor model. -/
theorem restricted [Fintype X] (D : Design X) (H : Finset (Finset X)) (ne : (D.centers H).Nonempty)
    (zero : ∅ ∈ A) (cl : Closed A) :
    ∃ v r a, Saddle (fun j : ↥A => D.matrix (D.centers H) j.val) v r a ∧
      (∀ z, D.Compatible H z → v ≤ D.gain (Design.mix Subtype.val r) z) ∧
      ∀ q ∈ stdSimplex ℝ ↥A, ∃ z, D.Compatible H z ∧ D.gain (Design.mix Subtype.val q) z ≤ v := by
  let _ : Nonempty ↥A := ⟨⟨∅,zero⟩⟩
  let _ : Nonempty ↥(D.centers H) := ne.to_subtype
  obtain ⟨v,r,a,cert⟩ := finite_saddle (fun j : ↥A => D.matrix (D.centers H) j.val)
  obtain ⟨lo,hi⟩ := D.restricted_saddle (fun j : ↥A => j.val) (H := H) cert
  exact ⟨v,r,a,cert,lo,fun _ hq => hi _ (Design.policy_mix Subtype.val hq)
    (closed_cuts zero cl (mix_respects hq))⟩

/-- A finite one-column uncertainty set. Each payoff is linear in flip
probabilities. The outside option is a dummy coordinate with value zero. -/
def Spike (u : Finset X) (p : X → ℝ) (v : ℝ) : Prop :=
  ∀ i ∈ u, v ≤ p i ∧ ∀ j ∉ u, v ≤ p i - p j

private theorem spike_hard {u s : Finset X} (hne : u.Nonempty) {v : ℝ} (hv : 0 < v)
    (h : Spike u (hard s) v) : s = u := by
  obtain ⟨i,hi⟩ := hne
  ext j
  constructor
  · intro hj
    by_contra hn
    have h' := (h i hi).2 j hn
    rw [show hard s j = 1 from if_pos hj] at h'
    linarith [(policy_hard s i).2]
  · intro hj
    by_contra hn
    have h' := (h j hj).1
    rw [show hard s j = 0 from if_neg hn] at h'
    linarith

/-- Closure is necessary even for a single column with chain attainment:
the true mixed gain is at least a half unit, all hard scores are nonpositive. -/
theorem spike_gap (zero : ∅ ∈ A) (failure : ¬ Closed A) :
    ∃ u : Finset X, u.Nonempty ∧ (∀ s ∈ A, ∀ v : ℝ, 0 < v → ¬ Spike u (hard s) v) ∧
      ∃ s ∈ A, ∃ t ∈ A, Spike u (mid s t) (1/2) := by
  rw [closed_iff zero] at failure
  unfold Design.Cuts at failure
  push Not at failure
  obtain ⟨s,hs,t,ht,u,hu,hpos,miss⟩ := failure
  have absent : u ∉ A := fun h => miss ⟨u,h⟩ rfl
  have ne := nonempty_iff_ne_empty.mpr (show u ≠ ∅ by rintro rfl; contradiction)
  refine ⟨u,ne,fun w hw v hv hg => absent (spike_hard ne hv hg ▸ hw),s,hs,t,ht,?_⟩
  intro i hi
  constructor
  · have h := hpos i hi
    by_cases a : i ∈ s <;> by_cases b : i ∈ t <;> norm_num [mid,hard,a,b] at *
  · intro j hj
    have h := hu i hi j hj
    by_cases a : i ∈ s <;> by_cases b : i ∈ t <;>
      by_cases c : j ∈ s <;> by_cases d : j ∈ t <;> norm_num [mid,hard,a,b,c,d] at *

end WeakToStrong.Actions
