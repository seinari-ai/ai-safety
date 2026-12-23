import SmoothRates.Polyhedral

/-!
# One exact curvature test for arbitrary actions, calibration and rates

Every question asks for lower bounds, marked upper bounds and implications
on closed risk sublevels. The tests share a single decoder. A quantitative
requirement uses copies of a law with tighter and tighter marked bounds.
-/
noncomputable section
open Set Module ConvexReports
namespace SmoothRates.Programs

variable {I Y A E : Type*} [Fintype Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {m M : ℝ} {P : I → Vector Y} {Γ : I → Set A}
  {l h b : Vector I} {L : Loss Y E}

def Curvature (m M : ℝ) (L : Loss Y E) :=
  ∀ y, StrongConvexOn univ (2*m) (L y) ∧ Smooth (2*M) (L y)

def Realizes (P : I → Vector Y) (Γ : I → Set A) (l h b : Vector I) (L : Loss Y E) (ψ : E → A) :=
  ∀ i, (∀ u, l i ≤ risk L (P i) u) ∧ (∃ u, risk L (P i) u ≤ h i) ∧
    ∀ u, risk L (P i) u ≤ b i → ψ u ∈ Γ i

/-- A test entirely in panels, marks, halfspaces and pairwise quadratic inequalities. -/
def Test (m M : ℝ) (P : I → Vector Y) (Γ : I → Set A) (l h b : Vector I)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ∃ B : Portfolio P E, (∀ i, l i ≤ (B.floors.atLaw i).value (P i)) ∧
    (∀ i, B.marks.cost P i ≤ h i) ∧ B.Separates Γ b ∧
    Interpolation.Fits m M (fun D : B.book => D.val) B.marks

variable [Nonempty I] (hp : ∀ i y, 0 ≤ P i y) (hm : 0 ≤ m) (hM : m < M)
include hp hm hM

theorem test_iff : Test m M P Γ l h b E ↔
    ∃ (L : Loss Y E) (ψ : E → A), Curvature m M L ∧ Realizes P Γ l h b L ψ := by
  have hM' := hm.trans hM.le
  constructor
  · rintro ⟨B,hl,hh,hs,hf⟩
    have := B.nonempty
    obtain ⟨K,hK,hD,hv⟩ := (Interpolation.iff_loss hm hM).mp hf
    choose ψ hψ using B.decode hp hs
    refine ⟨K,ψ,fun y => (window_iff hm hM').mp (hK y),fun i => ⟨fun u => ?_,
      ⟨B.marks.site i,?_⟩,fun u hu => hψ u i (le_trans ?_ hu)⟩⟩
    · exact (hl i).trans ((B.floors.atLaw i).lower (hD ⟨_,B.includes i⟩) (hp i) (B.floors.balance i) u)
    · exact le_trans (Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hv i y) (hp i y)) (hh i)
    · exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (Panel.roof_le fun D : B.book => hD D y u) (hp i y)
  · rintro ⟨K,ψ,hK,H⟩
    have hw (y : Y) := (window_iff hm hM').mpr (hK y)
    choose v hv using fun i => (H i).2.1
    choose D hD hz hl using fun i => support (fun y => (hw y).convex hm) (hp i) (l i) (H i).1
    let B : Portfolio P E := ⟨⟨v,fun i y => K y (v i)⟩,⟨D,hz,fun i j y => hD i y (v j)⟩,
      {d | d.Under K},hD,fun _ hd i y => hd y (v i),Panel.bounded_of_under (L := K) (fun d => d.property)⟩
    have := B.nonempty
    refine ⟨B,hl,hv,B.separates_of_contacts (L := K) ?_ ψ (fun u i => (H i).2.2 u),
      (Interpolation.iff_loss hm hM).mpr ⟨K,hw,fun d => d.property,fun _ _ => le_rfl⟩⟩
    intro u
    choose g c hh hc using fun y => outcome_support ((hw y).convex hm) u
    exact ⟨⟨⟨g,c⟩,hh⟩,hc⟩

theorem calibration_iff : (∃ (L : Loss Y E) (ψ : E → A), Curvature m M L ∧ Calibrated P Γ L ψ) ↔
    ∃ l h b, (∀ i, h i < b i) ∧ Test m M P Γ l h b E := by
  constructor
  · rintro ⟨K,ψ,hK,H⟩
    choose v ε hε hv using fun i => (H i).2
    refine ⟨fun i => bayes K (P i),fun i => risk K (P i) (v i),
      fun i => risk K (P i) (v i) + ε i / 2,fun i => lt_add_of_pos_right _ (half_pos (hε i)),
      (test_iff hp hm hM).mpr ⟨K,ψ,hK,fun i => ⟨base_le (H i).1,⟨v i,le_rfl⟩,?_⟩⟩⟩
    intro u hu
    by_contra hn
    linarith [hv i u hn,hε i]
  · rintro ⟨l,h,b,hh,H⟩
    obtain ⟨K,ψ,hK,hR⟩ := (test_iff hp hm hM).mp H
    refine ⟨K,ψ,hK,fun i => ?_⟩
    obtain ⟨hl,⟨v,hv⟩,hd⟩ := hR i
    refine ⟨⟨l i,forall_mem_range.mpr hl⟩,v,b i - h i,sub_pos.mpr (hh i),fun u hu => ?_⟩
    linarith [lt_of_not_ge (mt (hd u) hu)]

theorem indirect_iff : (∃ (L : Loss Y E) (ψ : E → A), Curvature m M L ∧ Indirect P Γ L ψ) ↔
    ∃ b, Test m M P Γ b b b E := by
  constructor
  · rintro ⟨K,ψ,hK,H⟩
    choose v hv using fun i => (H i).1
    exact ⟨fun i => risk K (P i) (v i),(test_iff hp hm hM).mpr ⟨K,ψ,hK,fun i =>
      ⟨hv i,⟨v i,le_rfl⟩,fun u hu => (H i).2 u (fun w => hu.trans (hv i w))⟩⟩⟩
  · rintro ⟨b,H⟩
    obtain ⟨K,ψ,hK,hR⟩ := (test_iff hp hm hM).mp H
    refine ⟨K,ψ,hK,fun i => ?_⟩
    obtain ⟨hl,⟨v,hv⟩,hd⟩ := hR i
    exact ⟨⟨v,fun u => hv.trans (hl u)⟩,fun u hu => hd u ((hu v).trans hv)⟩

/-- A real threshold and a positive approximation tolerance; neither an
optimizer nor a regularity hypothesis on the penalty is required. -/
abbrev Copies (I : Type*) := I × Set.Ioi (0 : ℝ) × ℝ

instance {I : Type*} [Nonempty I] : Nonempty (Copies I) :=
  ⟨Classical.arbitrary I,⟨1,show (0:ℝ) < 1 from one_pos⟩,0⟩

def RateTest (m M : ℝ) (P : I → Vector Y) (Δ : I → A → ℝ) (c : ℝ)
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  ∃ β : Vector I, Test m M (fun z : Copies I => P z.1) (fun z => {a | c * Δ z.1 a ≤ z.2.2})
    (fun z => β z.1) (fun z => β z.1 + z.2.1.val) (fun z => β z.1 + z.2.2) E

theorem rate_iff {Δ : I → A → ℝ} {c : ℝ} (hc : 0 < c) :
    (∃ (L : Loss Y E) (ψ : E → A), Curvature m M L ∧ Transfer P Δ L ψ c) ↔
      RateTest m M P Δ c E := by
  have hp' (z : Copies I) := hp z.1
  constructor
  · rintro ⟨K,ψ,hK,H⟩
    refine ⟨fun i => bayes K (P i),(test_iff hp' hm hM).mpr ⟨K,ψ,hK,fun z =>
      ⟨base_le (H.finite z.1),?_,fun u hu => ?_⟩⟩⟩
    · obtain ⟨_,⟨x,rfl⟩,hx⟩ := exists_lt_of_csInf_lt (range_nonempty (risk K (P z.1)))
        (show bayes K (P z.1) < bayes K (P z.1) + z.2.1.val from lt_add_of_pos_right _ z.2.1.property)
      exact ⟨x,hx.le⟩
    · exact le_of_add_le_add_left ((H.gap z.1 _ (base_le (H.finite z.1)) u).trans hu)
  · rintro ⟨β,H⟩
    obtain ⟨K,ψ,hK,hR⟩ := (test_iff hp' hm hM).mp H
    refine ⟨K,ψ,hK,hc,fun i => ⟨β i,forall_mem_range.mpr (hR (i,⟨1,show (0:ℝ) < 1 from one_pos⟩,0)).1⟩,
      fun i a ha u => ?_⟩
    have hb : a ≤ β i := by
      by_contra! hn
      obtain ⟨x,hx⟩ := (hR (i,⟨(a-β i)/2,show (0:ℝ) < (a-β i)/2 from half_pos (sub_pos.mpr hn)⟩,0)).2.1
      change risk K (P i) x ≤ β i + (a-β i)/2 at hx
      linarith [ha x]
    have hd : c * Δ i (ψ u) ≤ risk K (P i) u - β i :=
      (hR (i,⟨1,show (0:ℝ) < 1 from one_pos⟩,risk K (P i) u - β i)).2.2 u (by dsimp; linarith)
    linarith

end SmoothRates.Programs
