import Universal.Plane
import Universal.Series
import Simplex

/-! # Threshold on a single compact nonconvex family of three-outcome laws
Individual exposure holds for every split set S. Countable coverage and global
elicitation both hold exactly for countable S. All masses are strictly positive.
-/
noncomputable section
open Set MeasureTheory Elicitation
open scoped ENNReal Classical
namespace Universal.Three
open Plane

abbrev Law := ProbabilityMeasure (Fin 3)

def w (x : ℝ) (b : Bool) : Fin 3 → ℝ :=
  ![(4+x)/12,(4+level x b)/12,(4-x-level x b)/12]

theorem pos {x : ℝ} (hx : x ∈ I) (b : Bool) (j : Fin 3) : 0 < w x b j := by
  cases b <;> fin_cases j <;> norm_num [w,level] <;>
    linarith [hx.1,hx.2,depth_nonneg x,depth_bound hx]

theorem realize {x : ℝ} (hx : x ∈ I) (b : Bool) : ∃ p : Law, masses p = w x b := by
  have one : ∑ j, w x b j = 1 := by
    rw [Fin.sum_univ_three]
    change (4+x)/12 + (4+level x b)/12 + (4-x-level x b)/12 = 1
    ring
  have sum : ∑ j, ENNReal.ofReal (w x b j) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun j _ => (pos hx b j).le),one,ENNReal.ofReal_one]
  let m := PMF.ofFintype (fun j => ENNReal.ofReal (w x b j)) sum
  refine ⟨⟨m.toMeasure,inferInstance⟩,funext fun j => ?_⟩
  change (m.toMeasure {j}).toReal = _
  rw [m.toMeasure_apply_singleton _ (measurableSet_singleton _)]
  exact ENNReal.toReal_ofReal (pos hx b j).le

def laws := {p : Law | ∃ x ∈ I, ∃ b, masses p = w x b}

theorem onto {x : ℝ} (hx : x ∈ I) (b : Bool) : ∃ p : laws, masses p.val = w x b := by
  obtain ⟨p,hp⟩ := realize hx b
  exact ⟨⟨p,x,hx,b,hp⟩,hp⟩

theorem inside : laws ⊆ interiorLaws (Fin 3) := by
  rintro p ⟨x,hx,b,h⟩ j
  rw [h]; exact pos hx b j

theorem shape : IsCompact (masses '' laws) ∧ ¬Convex ℝ (masses '' laws) := by
  have mem {x} (hx : x ∈ I) (b) : w x b ∈ masses '' laws := by
    obtain ⟨p,hp⟩ := onto hx b
    exact ⟨_,p.property,hp⟩
  constructor
  · have eq : masses '' laws = ⋃ b : Bool, (fun x => w x b) '' I := by
      ext z
      constructor
      · rintro ⟨p,⟨x,hx,b,hp⟩,rfl⟩; exact mem_iUnion.mpr ⟨b,x,hx,hp.symm⟩
      · intro h
        obtain ⟨b,x,hx,rfl⟩ := mem_iUnion.mp h
        exact mem hx _
    rw [eq]
    apply isCompact_iUnion
    intro b
    apply isCompact_Icc.image
    have hd : Continuous depth := Metric.continuous_infDist_pt cantorSet
    apply continuous_pi
    intro j
    fin_cases j <;> cases b <;> norm_num [w,level] <;> fun_prop
  intro h
  have z : (0:ℝ) ∈ I := ⟨le_rfl,zero_le_one⟩
  obtain ⟨p,⟨x,_,b,hp⟩,eq⟩ := h (mem z false) (mem z true) (a := 1/2) (b := 1/2)
    (by norm_num) (by norm_num) (by norm_num)
  rw [hp] at eq
  have e := congrFun eq 1
  cases b <;> norm_num [w,level] at e <;> linarith [depth_nonneg x]

def property (S : Set ℝ) (p : laws) : Tag :=
  mark S (12 * masses p.val 0 - 4) (decide (4 < 12 * masses p.val 1))

theorem label (S : Set ℝ) {p : laws} {x b} (h : masses p.val = w x b) :
    property S p = mark S x b := by
  unfold property
  rw [h]
  change mark S (12*((4+x)/12)-4) (decide (4 < 12*((4+level x b)/12))) = _
  rw [show 12*((4+x)/12)-4 = x by ring]
  cases b
  · have e : ¬4 < 12 * ((4 + level x false)/12) := by
      simp only [level,Bool.false_eq_true,ite_false]; linarith [depth_nonneg x]
    rw [decide_eq_false e]
  · have e : 4 < 12 * ((4 + level x true)/12) := by
      simp only [level,ite_true]; linarith [depth_nonneg x]
    rw [decide_eq_true e]

/-- Read any real loss as a maximized affine score. -/
def form (g : Tests laws) : Form :=
  ⟨(g.val 2 - g.val 0)/12,(g.val 2 - g.val 1)/12,-(g.val 0 + g.val 1 + g.val 2)/3⟩

theorem form_eval (g : Tests laws) {p : laws} {x b} (h : masses p.val = w x b) :
    (form g).v x (level x b) = -expect p g := by
  change _ = -(∫ j, g.val j ∂p.val.toMeasure)
  rw [integral_fintype Integrable.of_finite,Fin.sum_univ_three]
  change _ = -(masses p.val 0 * _ + masses p.val 1 * _ + masses p.val 2 * _)
  rw [h]
  rw [show w x b 2 = (4-x-level x b)/12 from rfl]
  norm_num [form,w,Form.v]; ring

def loss (f : Form) : Tests laws :=
  ⟨![4*f.b-8*f.a-f.d,4*f.a-8*f.b-f.d,4*f.a+4*f.b-f.d],measurable_of_finite _,
    fun _ => Integrable.of_finite⟩

theorem form_loss (f : Form) : form (loss f) = f := by
  cases f
  simp [loss,form]
  exact ⟨by ring,by ring,by ring⟩

theorem cost (f : Form) (hf : Small f) (p : laws) : expect p (normTest (loss f)) ≤ 26 := by
  have bd (j) : ‖(loss f).val j‖ ≤ 26 := by
    have ⟨a,b,d⟩ := hf
    rw [abs_le] at a b d
    fin_cases j <;> norm_num [loss,Real.norm_eq_abs,abs_le] <;> constructor <;> linarith
  have h := integral_mono ((loss f).property.2 p).norm (integrable_const (26:ℝ)) bd
  rw [integral_const,probReal_univ,one_smul] at h
  exact h

variable {S : Set ℝ}

theorem read (g : Witness (property S)) : Honest S (form ∘ g.val) := by
  intro x hx b t ht c
  obtain ⟨p,hp⟩ := onto hx b
  obtain ⟨q,hq⟩ := onto ht c
  rw [← label _ hp,← label _ hq,Function.comp_apply,Function.comp_apply,form_eval _ hp,form_eval _ hp]
  exact neg_le_neg (weak_expect g.property p q)

def write (sub : S ⊆ cantorSet) (i : Pivot S) : Witness (property S) := by
  refine ⟨fun r => loss (menu i r),fun e => ?_⟩
  rcases e with ⟨⟨p,q⟩,ne⟩
  obtain ⟨x,hx,b,hp⟩ := p.property
  obtain ⟨t,ht,c,hq⟩ := q.property
  simp only [weakDrift,sub_nonneg,label _ hp,label _ hq]
  rw [← neg_le_neg_iff,← form_eval _ hp,← form_eval _ hp,form_loss,form_loss]
  exact honest sub i x hx b t ht c

theorem strict (sub : S ⊆ cantorSet) (e : Pair (property S)) :
    ∃ i : Pivot S, 0 < weakDrift (property S) e (write sub i).val := by
  rcases e with ⟨⟨p,q⟩,ne⟩
  obtain ⟨x,hx,b,hp⟩ := p.property
  obtain ⟨t,ht,c,hq⟩ := q.property
  have n : mark S x b ≠ mark S t c := by rw [← label _ hp,← label _ hq]; exact ne
  obtain ⟨i,hi⟩ := distinguish sub n
  refine ⟨i,?_⟩
  simp only [weakDrift,sub_pos,write,label _ hp,label _ hq]
  rwa [← neg_lt_neg_iff,← form_eval _ hp,← form_eval _ hp,form_loss,form_loss]

theorem irreversible (sub : S ⊆ cantorSet) : Irreversible (weakDrift (property S)) := by
  apply (no_reverse_iff _).mpr
  intro p q ne
  obtain ⟨i,hi⟩ := strict sub ⟨(p,q),ne⟩
  exact ⟨_,weak_expect (write sub i).property,sub_pos.mp hi⟩

theorem necessary (sub : S ⊆ cantorSet) (g : ℕ → Witness (property S)) (cover : Covers g) :
    S.Countable := by
  apply (countable_iUnion (fun n => (read (g n)).countable sub)).mono
  intro x hx
  have ht := cantorSet_subset_unitInterval (sub hx)
  obtain ⟨p,hp⟩ := onto ht true
  obtain ⟨q,hq⟩ := onto ht false
  have ne : property S p ≠ property S q := by rw [label _ hp,label _ hq]; simp [mark,hx]
  obtain ⟨n,hn⟩ := cover ⟨(p,q),ne⟩
  refine mem_iUnion.mpr ⟨n,hx,?_⟩
  rw [TopWin,← label _ hp,← label _ hq,Function.comp_apply,Function.comp_apply,
    form_eval _ hp,form_eval _ hp,neg_lt_neg_iff]
  exact sub_pos.mp hn

theorem sufficient (sub : S ⊆ cantorSet) (count : S.Countable) : Elicitable (property S) := by
  let := count.to_subtype
  obtain ⟨f,hf⟩ := exists_surjective_nat (Pivot S)
  have h : Covers (fun n => write sub (f n)) := by
    intro e
    obtain ⟨i,hi⟩ := strict sub e
    obtain ⟨n,rfl⟩ := hf i
    exact ⟨n,hi⟩
  apply h.elicit
  refine ⟨fun _ _ => 26,fun i => ⟨0,fun n => ?_⟩⟩
  obtain ⟨p,hp⟩ := i.2.property
  obtain ⟨x,hx,b,h⟩ := p.property
  change expect i.1 (normTest (loss (menu (f n) i.2.val))) ≤ 26
  rw [← hp,label _ h]
  exact cost _ (small sub _ hx b) _

theorem cover_iff (sub : S ⊆ cantorSet) :
    (∃ g : ℕ → Witness (property S), Covers g) ↔ S.Countable := by
  refine ⟨fun ⟨g,h⟩ => necessary sub g h,fun count => ?_⟩
  obtain ⟨g,h,_⟩ := (series_iff _).mp (sufficient sub count)
  exact ⟨g,h⟩

theorem elicit_iff (sub : S ⊆ cantorSet) : Elicitable (property S) ↔ S.Countable := by
  refine ⟨fun h => ?_,sufficient sub⟩
  obtain ⟨g,hg,_⟩ := (series_iff _).mp h
  exact necessary sub g hg

/-- The two-outcome classification stops at three, even for compact families
inside the open probability simplex. -/
theorem failure : Irreversible (weakDrift (property cantorSet)) ∧
    AllCountable (property cantorSet) ∧
    (¬ ∃ g : ℕ → Witness (property cantorSet), Covers g) ∧ ¬ Elicitable (property cantorSet) :=
  ⟨irreversible (Subset.refl _),allCountable_of_irreversible (irreversible (Subset.refl _)),
    fun h => many ((cover_iff (Subset.refl _)).mp h),fun h => many ((elicit_iff (Subset.refl _)).mp h)⟩

end Universal.Three
