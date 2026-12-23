import Universal.Patches
import Mathlib.Tactic.FinCases

/-! # The common compact test set in eight affine coordinates -/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Universal.Nine
open Sites

abbrev Space := Fin 8 → ℝ
abbrev Domain : Set Space := {x | 0 ≤ x 7}

def rays : Set ℝ := insert 0 (range dy)

theorem ray_zero : (0 : ℝ) ∈ rays := mem_insert _ _
theorem ray (m : ℕ) : dy m ∈ rays := mem_insert_of_mem _ (mem_range_self _)

theorem ray_seg {s : ℝ} (hs : s ∈ rays) : s ∈ UnitSeg := by
  rcases hs with he | ⟨m, rfl⟩
  · exact he.symm ▸ zero_seg
  · exact ⟨(dy_pos m).le,dy_le m⟩

def raw (s x P Q A B : ℝ) : Space :=
  ![x, P+Q, (P+Q)*s, (P+Q)*s^2, P, A, B, 0]

def base (s x p q A B : ℝ) := raw s x ((1+A)*p + B*(p+q)) (q + B*(p+q)) A B

def axis (x t : ℝ) : Space := ![x,0,0,0,0,0,0,t]

def lift (i : ℕ) := axis (c i) (height i)

def baseSet : Set Space := {z | ∃ s ∈ rays, ∃ x ∈ UnitSeg, ∃ p ∈ UnitSeg, ∃ q ∈ UnitSeg,
    ∃ A ∈ UnitSeg, ∃ B ∈ UnitSeg, base s x p q A B = z}

def tests := baseSet ∪ range lift

theorem base_mem {s x p q A B : ℝ} (hs : s ∈ rays) (hx : x ∈ UnitSeg)
    (hp : p ∈ UnitSeg) (hq : q ∈ UnitSeg) (ha : A ∈ UnitSeg) (hb : B ∈ UnitSeg) :
    base s x p q A B ∈ tests := Or.inl ⟨s,hs,x,hx,p,hp,q,hq,A,ha,B,hb,rfl⟩

theorem lift_mem (i : ℕ) : lift i ∈ tests := Or.inr (mem_range_self i)

theorem base_axis (s x : ℝ) : base s x 0 0 0 0 = axis x 0 := by
  simp [base,raw,axis]

theorem axis_mem {x : ℝ} (hx : x ∈ UnitSeg) : axis x 0 ∈ tests := by
  rw [← base_axis 0]
  exact base_mem ray_zero hx zero_seg zero_seg zero_seg zero_seg

theorem center_seg (i : ℕ) : c i ∈ UnitSeg := ⟨(cs i).1.le,(cs i).2.le⟩

theorem tests_sub : tests ⊆ Domain := by
  rintro _ (⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ | ⟨i,rfl⟩)
  · exact (le_refl (0 : ℝ))
  · exact (hp i).le

theorem axis_cont : Continuous (fun z : ℝ × ℝ => axis z.1 z.2) := by
  apply continuous_pi
  intro i
  fin_cases i <;> simp [axis] <;> fun_prop

private theorem base_compact : IsCompact baseSet := by
  let F (r : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) := base r.1 r.2.1 r.2.2.1 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2
  have cF : Continuous F := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp [F,base,raw] <;> fun_prop
  have he : baseSet = F '' (rays ×ˢ UnitSeg ×ˢ UnitSeg ×ˢ UnitSeg ×ˢ UnitSeg ×ˢ UnitSeg) := by
    ext z
    constructor
    · rintro ⟨s,hs,x,hx,p,hp,q,hq,A,ha,B,hb,rfl⟩
      exact ⟨(s,x,p,q,A,B),⟨hs,hx,hp,hq,ha,hb⟩,rfl⟩
    · rintro ⟨⟨s,x,p,q,A,B⟩,⟨hs,hx,hp,hq,ha,hb⟩,rfl⟩
      exact ⟨s,hs,x,hx,p,hp,q,hq,A,ha,B,hb,rfl⟩
  rw [he]
  exact (dy_zero.isCompact_insert_range.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))))).image cF

/-- An open cover of the base swallows a tube around the entire zero-height segment.
Finitely many lifted points lie outside. -/
theorem tests_compact : IsCompact tests := by
  rw [isCompact_iff_finite_subcover]
  intro ι U ho hu
  obtain ⟨f,hf⟩ := base_compact.elim_finite_subcover U ho (fun _ h => hu (Or.inl h))
  let V := ⋃ j ∈ f, U j
  have hv : IsOpen V := isOpen_biUnion (fun j _ => ho j)
  have hsub : UnitSeg ×ˢ ({0} : Set ℝ) ⊆ (fun z : ℝ × ℝ => axis z.1 z.2) ⁻¹' V := by
    rintro ⟨x,t⟩ ⟨hx,ht⟩
    change t = 0 at ht
    subst t
    exact hf ⟨0,ray_zero,x,hx,0,zero_seg,0,zero_seg,0,zero_seg,0,zero_seg,base_axis _ _⟩
  obtain ⟨u,v,_,hv',hu',hv0,ht⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton (hv.preimage axis_cont) hsub
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hz.eventually (hv'.mem_nhds (hv0 (mem_singleton 0))))
  have hc : IsCompact (lift '' Iio N) := ((finite_Iio N).image lift).isCompact
  obtain ⟨g,hg⟩ := hc.elim_finite_subcover U ho (by
    rintro _ ⟨i,_,rfl⟩
    exact hu (lift_mem i))
  refine ⟨f ∪ g, fun z h => ?_⟩
  have sub : V ∪ (⋃ j ∈ g, U j) ⊆ ⋃ j ∈ f ∪ g, U j := by
    rintro a (ha | ha)
    · obtain ⟨j,hj,ha⟩ := mem_iUnion₂.mp ha
      exact mem_iUnion₂.mpr ⟨j,Finset.mem_union_left _ hj,ha⟩
    · obtain ⟨j,hj,ha⟩ := mem_iUnion₂.mp ha
      exact mem_iUnion₂.mpr ⟨j,Finset.mem_union_right _ hj,ha⟩
  apply sub
  rcases h with h | ⟨i,rfl⟩
  · exact Or.inl (hf h)
  rcases lt_or_ge i N with hi | hi
  · exact Or.inr (hg ⟨i,hi,rfl⟩)
  · exact Or.inl (ht (show (c i,height i) ∈ u ×ˢ v from ⟨hu' (center_seg i), hN i hi⟩))

/-- Normalization box. The ninth outcome absorbs the unused mass. -/
def box : Set Space := {z | ∀ i, z i ∈ Icc (0 : ℝ) 8}

theorem axis_box {x t : ℝ} (hx : x ∈ UnitSeg) (ht : t ∈ UnitSeg) : axis x t ∈ box := by
  intro i
  fin_cases i <;> simp [axis,mem_Icc] <;> constructor <;> linarith [hx.1,hx.2,ht.1,ht.2]

private theorem base_box {s x p q A B : ℝ} (hs : s ∈ rays) (hx : x ∈ UnitSeg)
    (h₁ : p ∈ UnitSeg) (h₂ : q ∈ UnitSeg) (ha : A ∈ UnitSeg) (hb : B ∈ UnitSeg) :
    base s x p q A B ∈ box := by
  have h := ray_seg hs
  have u : 0 ≤ (1 + A) * p := mul_nonneg (by linarith [ha.1]) h₁.1
  have v : 0 ≤ B*(p+q) := mul_nonneg hb.1 (add_nonneg h₁.1 h₂.1)
  have a : (1 + A) * p ≤ 2 := (mul_le_mul_of_nonneg_left h₁.2 (by linarith [ha.1] : 0 ≤ 1 + A)).trans
    (by linarith [ha.2])
  have b : B * (p + q) ≤ 2 := (mul_le_mul_of_nonneg_right hb.2 (add_nonneg h₁.1 h₂.1)).trans
    (by linarith [h₁.2,h₂.2])
  let w := (1+A)*p + B*(p+q) + (q + B*(p+q))
  have hw : w ∈ Icc (0:ℝ) 8 := by unfold w; constructor <;> linarith [h₂.1,h₂.2]
  have bw (r : ℝ) (hr : r ∈ UnitSeg) : w*r ∈ Icc (0:ℝ) 8 :=
    ⟨mul_nonneg hw.1 hr.1,(mul_le_mul_of_nonneg_left hr.2 hw.1).trans (by simpa using hw.2)⟩
  intro i
  fin_cases i
  · exact ⟨hx.1,by change x ≤ 8; linarith [hx.2]⟩
  · exact hw
  · exact bw s h
  · exact bw (s^2) ⟨sq_nonneg _,pow_le_one₀ h.1 h.2⟩
  · change (1+A)*p+B*(p+q) ∈ Icc (0:ℝ) 8
    constructor <;> linarith
  · exact ⟨ha.1,by change A ≤ 8; linarith [ha.2]⟩
  · exact ⟨hb.1,by change B ≤ 8; linarith [hb.2]⟩
  · exact ⟨le_rfl,by norm_num [base,raw]⟩

theorem tests_box : tests ⊆ box := by
  rintro _ (⟨_,hs,_,hx,_,hp',_,hq,_,ha,_,hb,rfl⟩ | ⟨i,rfl⟩)
  · exact base_box hs hx hp' hq ha hb
  · exact axis_box (center_seg i) ⟨(hp i).le,by linarith [hl i]⟩

end Universal.Nine
