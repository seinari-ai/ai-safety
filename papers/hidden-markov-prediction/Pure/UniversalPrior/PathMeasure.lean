import Pure.UniversalPrior.WeakGuard
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! From a binary source to a probability measure on infinite paths.
Each parent interval is split at the cumulative mass of its false child.
Half-open endpoints make the preimages exact, including empty intervals. -/
namespace UniversalPrior.Source
open Weak MeasureTheory Set
noncomputable section
variable (μ : Word → ℝ)

private def advance (s : Word × ℝ) (b : Bool) :=
  (s.1++[b],s.2 + if b then μ (s.1++[false]) else 0)
private def lo (x : Word) := (x.foldl (advance μ) ([],0)).2
private def cut (x : Word) := lo μ x + μ (x++[false])
private def interval (x : Word) := Ico (lo μ x) (lo μ x + μ x)

private theorem lo_step (x : Word) (b : Bool) :
    lo μ (x++[b]) = lo μ x + if b then μ (x++[false]) else 0 := by
  have e : (x.foldl (advance μ) ([],0)).1 = x := by
    induction x using List.reverseRecOn with
    | nil => rfl
    | append_singleton y a ih => simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,advance,ih]
  simp only [lo,List.foldl_append,List.foldl_cons,List.foldl_nil,advance,e]

private def branch (t : ℝ) (x : Word) := if t < cut μ x then false else true
private def node (t : ℝ) : ℕ → Word
  | 0 => []
  | n+1 => node t n ++ [branch μ t (node t n)]
private def path (t : ℝ) (n : ℕ) := branch μ t (node μ t n)

private theorem pref_path (t : ℝ) (n) : pref (path μ t) n = node μ t n := by
  induction n with
  | zero => simp [pref,node]
  | succ n ih => rw [pref_succ,ih]; rfl

private theorem measurable_path : Measurable (path μ) := by
  let : MeasurableSpace Word := ⊤
  let : MeasurableSingletonClass Word := ⟨fun _ => trivial⟩
  have hb (f : ℝ → Word) (hf : Measurable f) : Measurable (fun t => branch μ t (f t)) :=
    Measurable.ite (measurableSet_lt measurable_id ((measurable_of_countable (cut μ)).comp hf))
      measurable_const measurable_const
  refine measurable_pi_lambda _ fun n => hb _ ?_
  change Measurable (fun t => node μ t n)
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (measurable_of_countable (fun z : Word × Bool => z.1++[z.2])).comp (ih.prodMk (hb _ ih))

variable {μ} (h : Source μ)
include h in
private theorem interval_step (x : Word) (b : Bool) (t : ℝ) :
    t ∈ interval μ (x++[b]) ↔ t ∈ interval μ x ∧ branch μ t x = b := by
  have hs := h.step x
  have h0 := h.nonneg (x++[false])
  have h1 := h.nonneg (x++[true])
  cases b
  · have eq : branch μ t x = false ↔ t < cut μ x := by unfold branch; split_ifs <;> simp_all
    rw [eq]; simp only [interval,mem_Ico,lo_step,cut,Bool.false_eq_true,if_false,add_zero]
    exact ⟨fun a => ⟨⟨a.1,by linarith [a.2]⟩,a.2⟩,fun a => ⟨a.1.1,a.2⟩⟩
  · have eq : branch μ t x = true ↔ cut μ x ≤ t := by
      unfold branch; split_ifs with ht
      · simp [not_le_of_gt ht]
      · simp [le_of_not_gt ht]
    rw [eq]; simp only [interval,mem_Ico,lo_step,cut,if_true]
    exact ⟨fun a => ⟨⟨by linarith [a.1],by linarith [a.2]⟩,a.1⟩,fun a => ⟨a.2,by linarith [a.1.2]⟩⟩

include h in
private theorem preimage (x : Word) : (path μ ⁻¹' Weak.cyl x) ∩ Ico 0 1 = interval μ x := by
  ext t
  change (pref (path μ t) x.length = x ∧ t ∈ Ico 0 1) ↔ _
  rw [pref_path]
  induction x using List.reverseRecOn with
  | nil => simp [node,interval,lo,h.root]
  | append_singleton x b ih =>
    rw [interval_step h,← ih,List.length_append,List.length_singleton,node]
    have eq (y : Word) (a : Bool) : y++[a] = x++[b] ↔ y = x ∧ a = b := by
      rw [← List.reverse_inj]; simp [and_comm]
    rw [eq]; constructor
    · rintro ⟨⟨hy,hb⟩,ht⟩; exact ⟨⟨hy,ht⟩,by rwa [hy] at hb⟩
    · rintro ⟨⟨hy,ht⟩,hb⟩; exact ⟨⟨hy,by rw [hy,hb]⟩,ht⟩

/-- The canonical path measure determined by the finite source. -/
def paths (_ : Source μ) : Measure Path := (volume.restrict (Ico (0:ℝ) 1)).map (path μ)

instance : IsProbabilityMeasure h.paths := by
  constructor
  rw [paths,Measure.map_apply (measurable_path μ) MeasurableSet.univ]
  simp [Real.volume_Ico]

theorem cyl_mass (x : Word) : h.paths.real (Weak.cyl x) = μ x := by
  have hm := (cyl_clopen x).isOpen.measurableSet
  rw [paths,Measure.real,Measure.map_apply (measurable_path μ) hm,
    Measure.restrict_apply ((measurable_path μ) hm),preimage h,interval,Real.volume_Ico,
    add_sub_cancel_left,ENNReal.toReal_ofReal (h.nonneg _)]

#print axioms cyl_mass
end
end UniversalPrior.Source
