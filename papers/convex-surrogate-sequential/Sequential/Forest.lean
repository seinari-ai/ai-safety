import Sequential.Layers

/-!
# A sharp extra coordinate at every positive height

At the critical rank the first positive-width observation sees no private
signal. On the section of the two private copies the remaining observations
must be injective. This argument allows arbitrary queries and slot widths.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential.Tower

variable {V Q X J : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [Fintype X] [Nonempty X] [Fintype J] {C : Q → V →ₗ[ℝ] Vector X}
    {D : V →ₗ[ℝ] Vector J} {U : Vector J →ₗ[ℝ] V} {ss : List (Slot Q)}

def score (D : V →ₗ[ℝ] Vector J) : Scores V (Option J)
  | none => 0
  | some j => (LinearMap.proj j).comp D

omit [FiniteDimensional ℝ V] [Fintype J] in
theorem tied (v : V) : Rewards.tied (score D) v ↔ D v = 0 := by
  constructor
  · exact fun h => funext fun i => h (some i) none
  · intro h i j
    cases i <;> cases j <;> simp [score,h]

theorem Section.rank_eq (h : Section D U) : rank (score D) none = Fintype.card J := by
  have hs : Function.Surjective D := fun z => ⟨U z,(h z).1⟩
  rw [rank_from_kernel none _ tied,LinearMap.range_eq_top.mpr hs,finrank_top,finrank_pi]

@[simp] theorem total_slots (Q : Type) (k : ℕ) : total (slots Q k) = k := by simp [slots,total]

omit [Fintype J] in
theorem Rigid.lower (h : Rigid C D) (hr : Resolves (binary C) ss (score D)) :
    finrank ℝ V ≤ total ss := by
  obtain ⟨F,hF,he⟩ := hr
  have hi : Function.Injective F := (injective_iff_map_eq_zero _).mpr
    (h F.ker (closed hF) (fun x hx => (tied x).mp (he x hx)))
  simpa only [dim_coord] using LinearMap.finrank_le_finrank_of_injective hi

omit [Fintype J] in
theorem Exact.upper (h : Exact C) (D : V →ₗ[ℝ] Vector J) :
    Resolves (binary C) (slots Q (finrank ℝ V)) (score D) := by
  obtain ⟨l,hl,he⟩ := h
  rw [← hl]
  obtain ⟨F,hF,hk⟩ := read C l
  exact ⟨F,hF,fun x hx => (tied x).mpr (by rw [he _ (hk x hx),map_zero])⟩

theorem Limit.approaches (h : Limit C D) :
    Approaches (binary C) (slots Q (Fintype.card J)) (score D) := by
  intro ε he
  obtain ⟨l,hl,hh⟩ := h _ (half_pos he)
  obtain ⟨F,hF,hk⟩ := read C l
  rw [← hl]
  refine ⟨_,hF,fun x hx i j => ?_⟩
  have hb : ‖D x.val‖ ≤ ε/2 := (hh _ (hk _ hx)).trans (mul_le_of_le_one_right (half_pos he).le x.property)
  have hg (k : Option J) : |score D k x.val| ≤ ε/2 := by
    cases k with
    | none => simpa [score] using (half_pos he).le
    | some i => exact (norm_le_pi_norm _ i).trans hb
  linarith [(abs_le.mp (hg i)).2,(abs_le.mp (hg j)).1]

omit [Fintype X] [Nonempty X] [FiniteDimensional ℝ V] in
theorem small {E : Type} [AddCommGroup E] [Module ℝ E] (F : V →ₗ[ℝ] E)
    (h : ∀ v : Ball V, F v.val = 0 → ∀ i j, score D i v.val ≤ score D j v.val + 1/2)
    {v : V} (hv : F v = 0) (hc : ‖v‖ ≤ ‖D v‖) : v = 0 := by
  have hb (u : Ball F.ker) : ‖(D.comp F.ker.subtype) u.val‖ ≤ 1/2 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)).mpr fun i => ?_
    have he := h ⟨u.val,u.property⟩ u.val.property
    have hu : D u.val.val i ≤ 0 + 1/2 := he (some i) none
    have hl : 0 ≤ D u.val.val i + 1/2 := he none (some i)
    change |D u.val.val i| ≤ _
    rw [abs_le]; constructor <;> linarith
  have hh : ‖D v‖ ≤ 1/2 * ‖v‖ := homogeneous _ hb (⟨v,hv⟩ : F.ker)
  exact norm_le_zero_iff.mp (by linarith)

theorem blind {q : Bool × Q} {d : ℕ} (B : Vector ((X ⊕ J) × Bool) →ₗ[ℝ] Coord d)
    (hb : ∀ v, Rewards.tied (score (plus D)) v → B ((binary (pair C J)).gain q v) = 0)
    (u v : V) : B ((binary (pair C J)).gain q ((u,v),0)) = 0 := by
  rcases q with ⟨b,q⟩
  have h (u : V) := hb ((u,-u),0) ((tied _).mpr ((plus_zero ..).mpr
    ⟨by rw [add_neg_cancel,map_zero],rfl⟩))
  change B (Feedback.tilt _ (pair C J (b,q) ((u,v),0))) = 0
  cases b
  · rw [pair_eq (C := C) q false (u := u) (v := v) (u' := u) (v' := -u) _ rfl]; exact h u
  · rw [pair_eq (C := C) q true (u := u) (v := v) (u' := -v) (v' := -(-v)) _ (by simp)]; exact h (-v)

omit [FiniteDimensional ℝ V] in
theorem Section.norm (hs : Section D U) (z : Vector J) (u v : V)
    (he : u+v = U z) (hu : ‖u‖ ≤ ‖z‖) (hv : ‖v‖ ≤ ‖z‖) :
    ‖((u,v),(0 : Vector J))‖ ≤ ‖plus D ((u,v),0)‖ := by
  rw [Prod.norm_def,Prod.norm_def,norm_zero,max_eq_left (le_max_of_le_left (norm_nonneg _))]
  refine (max_le hu hv).trans ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
  have hh := norm_le_pi_norm (plus D ((u,v),0)) (.inl i)
  change ‖D (u+v) i‖ ≤ _ at hh
  rwa [he,(hs z).1] at hh

variable {s : Slot (Bool × Q)} {tail : List (Slot (Bool × Q))}

theorem Section.tail_lower (hs : Section D U)
    {p : Plan (binary (Tower.pair C J)).law (Option (J ⊕ J)) (s::tail)}
    (hp : p.uniform (score (plus D))) (hd : total (s::tail) ≤ Fintype.card J + Fintype.card J) :
    Fintype.card J + Fintype.card J ≤ total tail := by
  obtain ⟨q,hq,B,hB⟩ := hp.first
  have hh := hB.saturated none hq (hd.trans_eq (by rw [hs.pair.rank_eq,Fintype.card_sum]))
  obtain ⟨G,hG,he⟩ := hB (1/2) (by norm_num)
  let L := pack (B.comp ((binary (Tower.pair C J)).gain q)) G
  have hl : Reads (binary (Tower.pair C J)) (s::tail) L := .step hq B hG
  have hm (v : Ball (Twin V J)) (hv : L v.val = 0) :=
    he v ((pack_zero _ _ _).mp hv).1 ((pack_zero _ _ _).mp hv).2
  let T : Vector J × Vector J →ₗ[ℝ] Twin V J := (U.prodMap U).prod 0
  have hi : Function.Injective (G.comp T) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨u,v⟩ hz
    have hz' : L ((U u,U v),0) = 0 := (pack_zero _ _ _).mpr ⟨blind B hh _ _,hz⟩
    obtain ⟨hu,hv⟩ := cut (closed hl) hz'
    have ha := small L hm hu (hs.norm u _ _ (add_zero _) (hs u).2 (by simp))
    have hb := small L hm hv (hs.norm v _ _ (zero_add _) (by simp) (hs v).2)
    have h₁ : U u = 0 := (Prod.mk_eq_zero.mp (Prod.mk_eq_zero.mp ha).1).1
    have h₂ : U v = 0 := (Prod.mk_eq_zero.mp (Prod.mk_eq_zero.mp hb).1).2
    exact Prod.mk_eq_zero.mpr ⟨(hs u).1.symm.trans (by rw [h₁,map_zero]),
      (hs v).1.symm.trans (by rw [h₂,map_zero])⟩
  simpa only [finrank_prod,finrank_pi,Fintype.card_fin] using LinearMap.finrank_le_finrank_of_injective hi

theorem Section.lower [Nonempty J] (hs : Section D U)
    {p : Plan (binary (Tower.pair C J)).law (Option (J ⊕ J)) tail}
    (hp : p.uniform (score (plus D))) : Fintype.card (J ⊕ J) + 1 ≤ total tail := by
  induction tail with
  | nil =>
    have h := hp.approaches.rank_le none
    rw [hs.pair.rank_eq,total_nil] at h
    exact False.elim (Nat.not_le_of_lt Fintype.card_pos h)
  | cons s ss ih =>
    by_cases hz : s.width = 0
    · obtain ⟨k,hk⟩ := hp.drop_zero hz
      simpa [hz] using ih hk
    rw [Fintype.card_sum]
    by_contra! hd
    have ht := hs.tail_lower hp (Nat.le_of_lt_succ hd)
    rw [total_cons] at hd
    omega

end Sequential.Tower
