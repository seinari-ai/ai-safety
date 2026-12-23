import TargetReports.Experiment

/-! # The exact dimension of a finite spectrum on ordered components

Distinct observations are Dirac components. The same sharp result holds
for arbitrary non-overlapping bands, with the band index as observation.
Observing the real draw instead can never reduce the lower bound. -/

noncomputable section
open MeasureTheory Set Module
open scoped Classical
namespace ConvexReports.Targets.Experiment
open Cuts
variable {n k : ℕ} {Y X E : Type*} [Fintype Y] [Fintype X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def narrow (M : Experiment Y) (e : X ↪ Y) : Experiment X where
  law i := M.law (e i)
  prob i := M.prob (e i)
  moment i := M.moment (e i)

omit [FiniteDimensional ℝ E] in
theorem face {M : Experiment Y} {s : Spectrum (Fin k)} (e : X ↪ Y)
    (h : Value.Via obs (fun z => s.value (M.mix z)) E) :
    Value.Via obs (fun z => s.value ((M.narrow e).mix z)) E := by
  let z (p : Law X) := Function.extend e p.val (fun _ => 0)
  have hz (p : Law X) (i) (hi : i ∉ range e) : z p i = 0 := Function.extend_apply' _ _ _ hi
  have he (p : Law X) (i) : z p (e i) = p.val i := e.injective.extend_apply _ _ i
  let g (p : Law X) : Law Y := ⟨z p,fun i => by
    by_cases hi : i ∈ range e
    · obtain ⟨x,rfl⟩ := hi; rw [he]; exact p.property.1 _
    rw [hz p i hi], by
    rw [← Fintype.sum_of_injective e e.injective p.val (z p) (hz p) (fun i => (he p i).symm)]
    exact p.property.2⟩
  have hm (p) : (M.narrow e).mix p = M.mix (g p) := by
    unfold mix
    refine Fintype.sum_of_injective e e.injective _ _ (fun i hi => ?_) (fun i => ?_)
    · simp [g,hz p i hi]
    simp [g,he,narrow]
  obtain ⟨S,L,ψ,hL,hv⟩ := h.restrict g
  let R := fun i => L (e i)
  have eq (p : Law X) : risk (Domain.within S R) p.val = risk (Domain.within S L) (g p).val := by
    ext u
    exact Fintype.sum_of_injective e e.injective _ _ (fun i hi => by simp [g,hz p i hi])
      (fun i => by simp [g,he,R,Domain.within])
  refine ⟨S,R,ψ,⟨hL.inhabited,hL.convex,fun i => hL.section_convex _⟩,?_⟩
  unfold Value.Correct Indirect Best Calibrated FiniteRisk obs at *
  simpa only [Function.comp_apply,eq,hm] using hv

/-- If there are at least as many knots as cuts, use a different knot for
all adjacent pairs and choose the remaining quantiles freely. -/
theorem saturated (M : Experiment (Fin (n+1))) (s : Spectrum (Fin k)) (hs : StrictMono s.α)
    (hn : n ≤ k) (c : Fin n → ℝ) (hc : ∀ i, Separates M i.castSucc (c i))
    (h : Value.Via obs (fun z => s.value (M.mix z)) E) : n ≤ finrank ℝ E := by
  let e := Fin.castLE hn
  have he := Fin.strictMono_castLE hn
  obtain ⟨p,hp,hm⟩ := construct (hs.comp he) (fun i => s.pos _) (fun i => s.lt _)
  have hq (i : Fin n) : ∀ z, Shortfall.pin (s.α (e i)) (M.mix p) (c i) ≤
      Shortfall.pin (s.α (e i)) (M.mix p) z :=
    (Knot.optimal (M.finite p) (M.ae (hc i).ne p) (s.pos _)).mpr ((hc i).mass p |>.trans (hm i))
  obtain ⟨r,hr,_⟩ := s.minimum (M.finite p)
  let q := Function.extend e c r
  have eq (i) : q (e i) = c i := he.injective.extend_apply c r i
  have ht : s.base (M.mix p) (q,1) = s.value (M.mix p) := by
    refine (M.component s p q).mpr fun j => ?_
    by_cases hj : j ∈ range e
    · obtain ⟨i,rfl⟩ := hj; rw [eq]; exact hq _
    rw [show q j = r j from Function.extend_apply' _ _ _ hj]
    exact (M.component s p r).mp hr j
  suffices Fintype.card (Fin (n+1))-1 ≤ finrank ℝ E by simpa
  refine M.rank s hp q ht (fun u hu _ => identify fun i => ?_) h
  rw [hm,← (hc i).mass u]
  simpa only [eq,e,Function.comp_apply] using hu (e i) (by rw [eq]; exact (hc i).ne)

/-- Otherwise all knots are used and two components share the first band. -/
theorem extra [NeZero k] (M : Experiment (Fin (k+2))) (s : Spectrum (Fin k))
    (hs : StrictMono s.α) (q : Vector (Fin k)) (hc : ∀ j, Separates M j.succ.castSucc (q j))
    (hd : (∫ y, y ∂M.law 0) < ∫ y, y ∂M.law (Fin.succ 0))
    (h : Value.Via obs (fun z => s.value (M.mix z)) E) : k+1 ≤ finrank ℝ E := by
  let a := s.α 0 / 2
  have ha := s.pos 0
  have he (j) : a < s.α j := (half_lt_self ha).trans_le (hs.monotone (Fin.zero_le _))
  have h₀ (i) : 0 < (Fin.cons a s.α : Vector (Fin (k+1))) i := by
    induction i using Fin.cases with
    | zero => exact half_pos ha
    | succ j => simp [s.pos]
  have h₁ (i) : (Fin.cons a s.α : Vector (Fin (k+1))) i < 1 := by
    induction i using Fin.cases with
    | zero => exact (he _).trans (s.lt 0)
    | succ j => simp [s.lt]
  obtain ⟨p,hp,hm⟩ := construct (Fin.strictMono_cons.mpr ⟨he,hs⟩) h₀ h₁
  have hm' (j : Fin k) : cdf p.val j.succ.castSucc = s.α j := by simpa using hm j.succ
  have hr : M.row s q (Fin.succ 0) < M.row s q 0 := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ =>
      mul_lt_mul_of_pos_left ?_ (s.weight j)
    change Shortfall.pin _ _ _ < Shortfall.pin _ _ _
    rw [(hc j).below (i := Fin.succ 0) (by rw [Fin.castSucc_succ]; exact Fin.succ_le_succ_iff.mpr (Fin.zero_le _)),
      (hc j).below (Fin.zero_le _)]
    linarith [mul_lt_mul_of_pos_left hd (inv_pos.mpr (s.pos j))]
  suffices Fintype.card (Fin (k+2))-1 ≤ finrank ℝ E by simpa
  exact M.rich s hp q (fun j => (hc j).ne) (fun j => ((hc j).mass p).trans (hm' j))
    (fun u hu => Cuts.split hr.ne' fun j => ((hc j).mass u).symm.trans ((hu j).trans (hm' j).symm)) h

end ConvexReports.Targets.Experiment
