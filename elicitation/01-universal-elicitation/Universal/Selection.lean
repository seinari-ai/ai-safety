import Universal.Countable

/-! # Extending a weak loss from a countable family of tests
A countable set of laws approximates every finite tuple lying in one cell.
Compactify the loss rows by positive scaling and pass the weak inequalities
through a closed projection. A point at infinity must lie in the
normal directions of a face containing that entire cell.
-/
noncomputable section
open Set Filter MeasureTheory Elicitation Topology TopologicalSpace
open scoped Classical
namespace Universal.Selection

variable {X R Y : Type*} [Fintype Y]

abbrev V (Y : Type*) := Y → ℝ

/-- All finite lists lying in one cell, with an explicit label also for empty lists. -/
abbrev Tuple (Γ : X → R) (n : ℕ) := {p : R × (Fin n → X) // ∀ i, Γ (p.2 i) = p.1}

def data (x : X → V Y) {Γ : X → R} {n : ℕ} (p : Tuple Γ n) := fun i => x (p.val.2 i)

def Sound (x : X → V Y) (Γ : X → R) (C : Set X) (L : R → V Y) :=
  ∀ a ∈ C, ∀ b ∈ C, x a ⬝ᵥ L (Γ a) ≤ x a ⬝ᵥ L (Γ b)

def Sample (x : X → V Y) (Γ : X → R) (C : Set X) := ∀ n, ∀ p : Tuple Γ n,
  data x p ∈ closure (data x '' {q : Tuple Γ n | ∀ i, q.val.2 i ∈ C})

def Complete (x : X → V Y) (Γ : X → R) (C : Set X) :=
  ∀ b ∈ C, ∀ p, Γ p = Γ b → x p ∈ closure (x '' {q | q ∈ C ∧ Γ q = Γ b})

/-- A report is free if a nonnegative linear form vanishing on its cell vanishes
on the domain. This definition ignores the annihilator of the domain. -/
def Free (x : X → V Y) (Γ : X → R) (r : R) := ∀ v : V Y,
  (∀ p, 0 ≤ x p ⬝ᵥ v) → (∀ p, Γ p = r → x p ⬝ᵥ v ≤ 0) → ∀ p, x p ⬝ᵥ v = 0

variable {x : X → V Y} {Γ : X → R} {C : Set X} {L : R → V Y}

omit [Fintype Y] in
private theorem sample_space {A B : Type*} [TopologicalSpace B] [SecondCountableTopology B]
    (f : A → B) : ∃ T : Set A, T.Countable ∧ ∀ a, f a ∈ closure (f '' T) := by
  let : TopologicalSpace A := induced f inferInstance
  let : SecondCountableTopology A := secondCountableTopology_induced _ _ f
  obtain ⟨T,hT,hd⟩ := exists_countable_dense A
  exact ⟨T,hT,fun a => image_closure_subset_closure_image (f := f) continuous_induced_dom
    ⟨a,hd a,rfl⟩⟩

/-- No topology, measurability or cardinal bound on reports. -/
theorem sample (x : X → V Y) (Γ : X → R) : ∃ C : Set X, C.Countable ∧ Sample x Γ C := by
  choose T ct ht using fun n => sample_space (data x (Γ := Γ) (n := n))
  let C := ⋃ n, ⋃ i : Fin n, (fun p : Tuple Γ n => p.val.2 i) '' T n
  refine ⟨C,countable_iUnion fun n => countable_iUnion fun _ => (ct n).image _,fun n p => ?_⟩
  refine closure_mono (image_mono ?_) (ht n p)
  exact fun q hq i => mem_iUnion₂.mpr ⟨n,i,q,hq,rfl⟩

/-- Complete the labels of a chosen countable set without acquiring other labels. -/
theorem sample_with (x : X → V Y) (Γ : X → R) (A : Set X) (ha : A.Countable) :
    ∃ C : Set X, C.Countable ∧ A ⊆ C ∧ Sample x Γ C ∧ Complete x Γ C := by
  obtain ⟨B,hB,h⟩ := sample x Γ
  let D := A ∪ B
  let F (b : X) := {p | Γ p = Γ b}
  choose T ct ht using fun b => sample_space (fun p : F b => x p.val)
  let C := D ∪ ⋃ b ∈ D, Subtype.val '' T b
  have hd : D ⊆ C := subset_union_left
  refine ⟨C,(ha.union hB).union ((ha.union hB).biUnion fun b _ => (ct b).image _),
    subset_union_left.trans hd,fun n p => ?_,fun b hb p hp => ?_⟩
  · refine closure_mono (image_mono ?_) (h n p)
    exact fun q hq i => hd (Or.inr (hq i))
  · have : ∃ d ∈ D, Γ b = Γ d := by
      rcases hb with h | h
      · exact ⟨b,h,rfl⟩
      obtain ⟨d,hd,a,_,rfl⟩ := mem_iUnion₂.mp h
      exact ⟨d,hd,a.property⟩
    obtain ⟨d,hD,he⟩ := this
    refine closure_mono ?_ (ht d ⟨p,hp.trans he⟩)
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨q.val,⟨Or.inr (mem_iUnion₂.mpr ⟨d,hD,q,hq,rfl⟩),q.property.trans he.symm⟩,rfl⟩

/-- The set of rows lying above the truthful values on the sample. -/
def Upper (x : X → V Y) (Γ : X → R) (C : Set X) (L : R → V Y) :=
  {w | ∀ a ∈ C, x a ⬝ᵥ L (Γ a) ≤ x a ⬝ᵥ w}

def Fits (x : X → V Y) (Γ : X → R) (C : Set X) (L : R → V Y) (r : R) (v : V Y) :=
  v ∈ Upper x Γ C L ∧ ∀ p, Γ p = r → ∀ w ∈ Upper x Γ C L, x p ⬝ᵥ v ≤ x p ⬝ᵥ w

theorem old (h : Sound x Γ C L) (hc : Complete x Γ C) (b : X) (hb : b ∈ C) :
    Fits x Γ C L (Γ b) (L (Γ b)) := by
  refine ⟨fun a ha => h a ha b hb,fun p hp w hw => ?_⟩
  apply closure_minimal (t := {z : V Y | z ⬝ᵥ L (Γ b) ≤ z ⬝ᵥ w}) _
    (isClosed_le (continuous_id.dotProduct continuous_const)
      (continuous_id.dotProduct continuous_const)) (hc b hb p hp)
  rintro _ ⟨q,⟨hq,he⟩,rfl⟩
  change x q ⬝ᵥ L (Γ b) ≤ x q ⬝ᵥ w
  rw [← he]
  exact hw q hq

def nullRows (x : X → V Y) : Submodule ℝ (V Y) where
  carrier := {v | ∀ p, x p ⬝ᵥ v = 0}
  zero_mem' := fun p => dotProduct_zero _
  add_mem' := fun {a b} ha hb p => by rw [dotProduct_add,ha p,hb p,add_zero]
  smul_mem' := fun c _ ha p => by rw [dotProduct_smul,ha p,smul_zero]

abbrev Ray (Y : Type*) := V Y × ℝ

def cap (M : Submodule ℝ (V Y)) := Metric.sphere (0 : Ray Y) 1 ∩
  {v : Ray Y | v.1 ∈ M ∧ 0 ≤ v.2}

theorem compact_cap (M : Submodule ℝ (V Y)) : IsCompact (cap M) := by
  apply (isCompact_sphere _ _).inter_right
  exact (M.closed_of_finiteDimensional.preimage continuous_fst).inter
    (isClosed_le continuous_const continuous_snd)

/-- A row is represented by a homogeneous unit vector, modulo null rows. -/
theorem project {M : Submodule ℝ (V Y)} (cm : IsCompl (nullRows x) M) (u : V Y) :
    ∃ v ∈ cap M, ∀ p, x p ⬝ᵥ v.1 = v.2 * (x p ⬝ᵥ u) := by
  have hu : u ∈ nullRows x ⊔ M := by rw [cm.sup_eq_top]; exact Submodule.mem_top
  obtain ⟨z,hz,w,hw,rfl⟩ := Submodule.mem_sup.mp hu
  let y : Ray Y := (w,1)
  have hp : 0 < ‖y‖ := norm_pos_iff.mpr (fun e => one_ne_zero (congrArg Prod.snd e : (1:ℝ) = 0))
  refine ⟨‖y‖⁻¹ • y,⟨?_,M.smul_mem _ hw,?_⟩,fun p => ?_⟩
  · rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,
      inv_mul_cancel₀ hp.ne']
  · change 0 ≤ ‖y‖⁻¹ * 1
    positivity
  · change x p ⬝ᵥ (‖y‖⁻¹ • w) = (‖y‖⁻¹ * 1) * _
    rw [dotProduct_smul,smul_eq_mul,mul_one,dotProduct_add,hz p,zero_add]

/-- The one-point case of sampling also tests nonnegativity on the entire domain. -/
theorem test (h : Sample x Γ C) (v : V Y) (hv : ∀ a ∈ C, 0 ≤ x a ⬝ᵥ v) (p : X) :
    0 ≤ x p ⬝ᵥ v := by
  let q : Tuple Γ 1 := ⟨(Γ p,fun _ => p),fun _ => rfl⟩
  apply closure_minimal (t := {z : Fin 1 → V Y | 0 ≤ z 0 ⬝ᵥ v}) _
    (isClosed_le continuous_const ((continuous_apply 0).dotProduct continuous_const)) (h 1 q)
  rintro _ ⟨a,ha,rfl⟩
  exact hv _ (ha 0)

def upperRay (x : X → V Y) (Γ : X → R) (C : Set X) (L : R → V Y) (M : Submodule ℝ (V Y)) :=
  cap M ∩ {v : Ray Y | ∀ a ∈ C, v.2 * (x a ⬝ᵥ L (Γ a)) ≤ x a ⬝ᵥ v.1}

def contact (x : X → V Y) (Γ : X → R) (C : Set X) (L : R → V Y) (z : V Y) (v : Ray Y) :=
  ∀ w ∈ Upper x Γ C L, z ⬝ᵥ v.1 ≤ v.2 * (z ⬝ᵥ w)

variable {M : Submodule ℝ (V Y)}

theorem compact_upper : IsCompact (upperRay x Γ C L M) := by
  refine (compact_cap _).inter_right ?_
  simp only [ofPred_forall]
  exact isClosed_iInter fun a => isClosed_iInter fun _ =>
    isClosed_le (continuous_snd.mul continuous_const) (continuous_const.dotProduct continuous_fst)

theorem closed_contact {T : Type*} [TopologicalSpace T] {z : T → V Y} {v : T → Ray Y}
    (hz : Continuous z) (hv : Continuous v) : IsClosed {t | contact x Γ C L (z t) (v t)} := by
  simp only [contact,ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le (hz.dotProduct hv.fst) (hv.snd.mul (hz.dotProduct continuous_const))

/-- Project the compactified row out of a closed set. The resulting closed set
of tuples includes the closure of the sample, hence every single-cell tuple. -/
theorem finite_contact (h : Sound x Γ C L) (hs : Sample x Γ C) (cm : IsCompl (nullRows x) M)
    {n : ℕ} (p : Tuple Γ n) : ∃ v ∈ upperRay x Γ C L M, ∀ i, contact x Γ C L (data x p i) v := by
  by_cases hz : n = 0
  · subst n
    by_cases empty : C = ∅
    · obtain ⟨v,hv,_⟩ := project cm 0
      exact ⟨v,⟨hv,fun _ ha => (empty ▸ ha : _ ∈ (∅ : Set X)).elim⟩,fun i => Fin.elim0 i⟩
    · obtain ⟨a,ha⟩ := nonempty_iff_ne_empty.mpr empty
      obtain ⟨v,hv,he⟩ := project cm (L (Γ a))
      exact ⟨v,⟨hv,fun b hb => (mul_le_mul_of_nonneg_left (h b hb a ha) hv.2.2).trans_eq
        (he b).symm⟩,fun i => Fin.elim0 i⟩
  let K := upperRay x Γ C L M
  let : CompactSpace K := isCompact_iff_compactSpace.mp compact_upper
  let W := {a : (Fin n → V Y) × K | ∀ i, contact x Γ C L (a.1 i) a.2.val}
  have hw : IsClosed W := by
    simp only [W,ofPred_forall]
    exact isClosed_iInter fun i => closed_contact ((continuous_apply i).comp continuous_fst)
      continuous_snd.subtype_val
  have sub : data x '' {q : Tuple Γ n | ∀ i, q.val.2 i ∈ C} ⊆ Prod.fst '' W := by
    rintro _ ⟨q,hq,rfl⟩
    obtain ⟨v,hv,he⟩ := project cm (L q.val.1)
    have mem : v ∈ K := by
      refine ⟨hv,fun b hb => ?_⟩
      let i : Fin n := ⟨0,Nat.pos_of_ne_zero hz⟩
      have hi := h b hb _ (hq i)
      rw [q.property] at hi
      exact (mul_le_mul_of_nonneg_left hi hv.2.2).trans_eq (he b).symm
    refine ⟨(data x q,⟨v,mem⟩),?_,rfl⟩
    intro i w hw'
    have le := hw' _ (hq i)
    rw [q.property] at le
    exact (he _).trans_le (mul_le_mul_of_nonneg_left le hv.2.2)
  obtain ⟨⟨a,v⟩,ha,eq⟩ := closure_minimal sub (isClosedMap_fst_of_compactSpace W hw) (hs n p)
  change a = data x p at eq
  subst a
  exact ⟨_,v.property,ha⟩

theorem whole_contact (h : Sound x Γ C L) (hs : Sample x Γ C) (cm : IsCompl (nullRows x) M)
    (r : R) : ∃ v ∈ upperRay x Γ C L M, ∀ p, Γ p = r → contact x Γ C L (x p) v := by
  let D := {p | Γ p = r}
  let A (p : D) := {v : Ray Y | contact x Γ C L (x p.val) v}
  have closed (p) : IsClosed (A p) := closed_contact continuous_const continuous_id
  have finite (s : Finset D) : (upperRay x Γ C L M ∩ ⋂ p ∈ s, A p).Nonempty := by
    let q : Tuple Γ s.card := ⟨(r,fun i => (s.equivFin.symm i).val.val),
      fun i => (s.equivFin.symm i).val.property⟩
    obtain ⟨v,hv,he⟩ := finite_contact h hs cm q
    refine ⟨v,hv,mem_iInter₂.mpr fun p hp => ?_⟩
    simpa only [A,mem_ofPred_eq,data,q,Equiv.symm_apply_apply] using he (s.equivFin ⟨p,hp⟩)
  obtain ⟨v,hv,ha⟩ := compact_upper.inter_iInter_nonempty A closed finite
  exact ⟨v,hv,fun p hp => mem_iInter.mp ha ⟨p,hp⟩⟩

/-- A whole cell not contained in any proper exposed face has a finite row. -/
theorem free_row (h : Sound x Γ C L) (hs : Sample x Γ C) {r : R} (free : Free x Γ r)
    (p : X) (hp : p ∈ C) : ∃ v, Fits x Γ C L r v := by
  obtain ⟨M,cm⟩ := (nullRows x).exists_isCompl
  obtain ⟨v,hv,hc⟩ := whole_contact h hs cm r
  have pos : 0 < v.2 := by
    refine lt_of_le_of_ne hv.1.2.2 fun he => ?_
    have nonneg (b) : 0 ≤ x b ⬝ᵥ v.1 := by
      refine test hs _ (fun a ha => ?_) b
      simpa only [← he,zero_mul] using hv.2 a ha
    have vanish (b) (hb : Γ b = r) : x b ⬝ᵥ v.1 ≤ 0 := by
      simpa only [← he,zero_mul] using hc b hb (L (Γ p)) (fun a ha => h a ha p hp)
    have z := Submodule.disjoint_def.mp cm.disjoint v.1 (free _ nonneg vanish) hv.1.2.1
    have vz : v = 0 := Prod.ext z he.symm
    simpa only [vz,Metric.mem_sphere,dist_self,zero_ne_one] using hv.1.1
  refine ⟨v.2⁻¹ • v.1,fun a ha => ?_,fun b hb w hw => ?_⟩
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_eq_div,le_div_iff₀' pos]
    exact hv.2 a ha
  · rw [dotProduct_smul,smul_eq_mul,inv_mul_eq_div,div_le_iff₀' pos]
    exact hc b hb w hw

end Universal.Selection
