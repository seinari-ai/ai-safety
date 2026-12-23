import Sequential.Tower

/-!
# Stacking precision-dependent measurements

Read each copy on a shifted input u + P z or v - P z. Every old sensor
sees z, so it can apply this shift locally. The shifts cancel in the sum.
Taking P to be a large multiple of a right inverse also recovers z.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential.Tower

variable {V Q X J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [Fintype J] {C : Q → V →ₗ[ℝ] Vector X} {D : V →ₗ[ℝ] Vector J}
    {U : Vector J →ₗ[ℝ] V}

theorem merge_norm {E : Type} [AddCommGroup E] [Module ℝ E]
    (f g : E →ₗ[ℝ] Vector J) (v : E) {c : ℝ} (hf : ‖f v‖ ≤ c) (hg : ‖g v‖ ≤ c) :
    ‖merge f g v‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg ((norm_nonneg _).trans hf)).mpr ?_
  rintro (i|j)
  · exact (norm_le_pi_norm (f v) i).trans hf
  · exact (norm_le_pi_norm (g v) j).trans hg

def embed (U : Vector J →ₗ[ℝ] V) : Vector (J ⊕ J) →ₗ[ℝ] Twin V J :=
  ((U.comp (part Sum.inl)).prod 0).prod (part Sum.inr)

theorem Section.pair (h : Section D U) : Section (plus D) (embed U) := by
  intro z
  let x : Vector J := part Sum.inl z
  let y : Vector J := part Sum.inr z
  constructor
  · change plus D ((U x,0),y) = z
    ext (i|j)
    · change D (U x + 0) i = x i
      rw [add_zero,(h x).1]
    · rfl
  · change ‖((U x,(0:V)),y)‖ ≤ ‖z‖
    rw [Prod.norm_def,Prod.norm_def,max_le_iff,max_le_iff,norm_zero]
    refine ⟨⟨(h x).2.trans ?_,norm_nonneg _⟩,?_⟩
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm z (.inl i)
    · exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => norm_le_pi_norm z (.inr i)

def shift (C : Q → V →ₗ[ℝ] Vector X) (P : Vector J →ₗ[ℝ] V) (b : Bool)
    (r : Row Q X) : Row (Bool × Q) (X ⊕ J) :=
  ⟨(b,r.1),r.2.comp (part Sum.inl + (C r.1).comp (P.comp (part Sum.inr)))⟩

theorem project {l : List (Row Q X)} {b : Bool} {P : Vector J →ₗ[ℝ] V}
    {u v : V} {z : Vector J} (h : silent (pair C J) (l.map (shift C P b)) ((u,v),z)) :
    silent C l ((if b then v else u) + P z) := by
  intro r hr
  rw [map_add]
  have hh := h (shift C P b r) (List.mem_map_of_mem hr)
  cases b <;> exact hh

omit [Fintype J] in
theorem both {l m : List (Row Q X)} {v : V} (h : silent C (l ++ m) v) :
    silent C l v ∧ silent C m v := by
  exact ⟨fun r hr => h r (List.mem_append_left _ hr),fun r hr => h r (List.mem_append_right _ hr)⟩

/-- Full readout: retain both copies and one copy of z. -/
theorem Exact.pair [FiniteDimensional ℝ V] [Nonempty Q] (h : Exact C) (J : Type) [Fintype J] :
    Exact (Tower.pair C J) := by
  obtain ⟨l,hl,he⟩ := h
  let L := l.map (shift C (0 : Vector J →ₗ[ℝ] V) false)
  let R := l.map (shift C (0 : Vector J →ₗ[ℝ] V) true)
  let r : J → Row (Bool × Q) (X ⊕ J) := fun i => ⟨(false,Classical.arbitrary Q),LinearMap.proj (.inr i)⟩
  let z := Finset.univ.toList.map r
  refine ⟨(L ++ R) ++ z,?_,?_⟩
  · simp [L,R,z,hl,Twin,finrank_prod,add_assoc]
  rintro ⟨⟨u,v⟩,w⟩ hh
  obtain ⟨hs,hw⟩ := both hh
  obtain ⟨hl,hr⟩ := both hs
  have hu : u = 0 := by simpa using he _ (project hl)
  have hv : v = 0 := by simpa using he _ (project hr)
  have hz : w = 0 := funext fun i => hw (r i) (List.mem_map_of_mem (by simp))
  rw [hu,hv,hz]; rfl

/-- One quantitative step, for any norm on the old space. -/
theorem accuracy [FiniteDimensional ℝ V] (hs : Section D U) {ε : ℝ} (he : 0 < ε) :
    ∃ t δ : ℝ, 0 < δ ∧ ∀ (u v : V) (z : Vector J),
      ‖D (u + t • U z)‖ ≤ δ * ‖u + t • U z‖ →
      ‖D (v + (-t) • U z)‖ ≤ δ * ‖v + (-t) • U z‖ →
      ‖plus D ((u,v),z)‖ ≤ ε * ‖((u,v),z)‖ := by
  obtain ⟨M,hM,hD⟩ := D.toContinuousLinearMap.bound
  let t := (M + ε/2) / ε
  have ht : 0 < t := by unfold t; positivity
  let δ := ε / 2 / (1+t)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨t,δ,hd,?_⟩
  intro u v z hl hr
  let a := ‖((u,v),z)‖
  have hh : (‖u‖ ≤ a ∧ ‖v‖ ≤ a) ∧ ‖z‖ ≤ a := by
    unfold a; rw [Prod.norm_def,Prod.norm_def]; exact ⟨⟨le_max_of_le_left (le_max_left ..),
      le_max_of_le_left (le_max_right ..)⟩,le_max_right ..⟩
  have hb (w : V) (hw : ‖w‖ ≤ a) (s : ℝ) (hs' : ‖s‖ = t) :
      δ * ‖w + s • U z‖ ≤ ε/2 * a := by
    have hx : ‖s • U z‖ ≤ t * a := by
      rw [norm_smul,hs']; exact mul_le_mul_of_nonneg_left ((hs z).2.trans hh.2) ht.le
    have hy : ‖w + s • U z‖ ≤ (1+t)*a := (norm_add_le _ _).trans
      ((add_le_add hw hx).trans_eq (by ring))
    exact (mul_le_mul_of_nonneg_left hy hd.le).trans_eq (by
      rw [← mul_assoc,show δ*(1+t) = ε/2 from div_mul_cancel₀ _ (by positivity)])
  have hu := hl.trans (hb u hh.1.1 t (Real.norm_of_nonneg ht.le))
  have hv := hr.trans (hb v hh.1.2 (-t) (by rw [norm_neg,Real.norm_of_nonneg ht.le]))
  have hsum : ‖D (u+v)‖ ≤ ε * a := by
    have hh' := (norm_add_le _ _).trans (add_le_add hu hv)
    rw [← map_add,neg_smul,add_add_add_comm,add_neg_cancel,add_zero] at hh'
    exact hh'.trans_eq (by ring)
  have hz : ‖z‖ ≤ ε * a := by
    have hx : ‖D u‖ ≤ M * a := (hD u).trans (mul_le_mul_of_nonneg_left hh.1.1 hM.le)
    have hy := (norm_sub_le _ _).trans (add_le_add hu hx)
    rw [map_add,add_sub_cancel_left,map_smul,(hs z).1,norm_smul,Real.norm_of_nonneg ht.le] at hy
    apply le_of_mul_le_mul_left _ ht
    exact hy.trans_eq (by rw [← mul_assoc,show t*ε = M+ε/2 from div_mul_cancel₀ _ he.ne'];ring)
  exact merge_norm _ _ _ hsum hz

theorem Limit.pair [FiniteDimensional ℝ V] (h : Limit C D) (hs : Section D U) :
    Limit (Tower.pair C J) (plus D) := by
  intro ε he
  obtain ⟨t,δ,hd,hb⟩ := accuracy hs he
  obtain ⟨l,hl,hh⟩ := h δ hd
  refine ⟨l.map (shift C (t • U) false) ++ l.map (shift C ((-t) • U) true),by simp [hl],?_⟩
  rintro ⟨⟨u,v⟩,z⟩ hv
  have hm := both hv
  exact hb u v z (hh _ (project hm.1)) (hh _ (project hm.2))

end Sequential.Tower
