import Sequential.Factory

/-!
# Horizon law without channel restrictions

Only the sum of the widths matters when every slot can observe every linear
functional. The lower bound does not require that access. It even applies to
a limit of schedules, with no compactness assumption on the menu of queries.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential

variable {Q Y V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Y]
    {S : Survey V Q Y} {ss : List (Slot Q)} {W : Scores V A}

def Full (S : Survey V Q Y) (ss : List (Slot Q)) :=
  ∀ s ∈ ss, ∃ q ∈ s.menu, Function.Injective (S.gain q)

theorem Resolves.approaches (h : Resolves S ss W) : Approaches S ss W := by
  obtain ⟨F,hF,he⟩ := h
  exact fun _ hε => ⟨F,hF,fun x hx i j => (he _ hx i j).le.trans (le_add_of_nonneg_right hε.le)⟩

/-- With full observations even different report widths can be packed exactly. -/
theorem Full.reads (h : Full S ss) (F : V →ₗ[ℝ] Coord (total ss)) : Reads S ss F := by
  induction ss with
  | nil =>
    have he : F = 0 := by ext x i; exact Fin.elim0 i
    rw [he]; exact .nil
  | cons s ss ih =>
    obtain ⟨q,hq,hf⟩ := h s (List.mem_cons_self ..)
    obtain ⟨U,hU⟩ := (S.gain q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hf)
    let e := join s.width (total ss)
    let D := e.symm.toLinearMap.comp F
    let L := (LinearMap.fst ℝ _ _).comp D
    let R := (LinearMap.snd ℝ _ _).comp D
    have hr := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) R
    have hl : (L.comp U).comp (S.gain q) = L := by rw [LinearMap.comp_assoc,hU]; rfl
    have he : pack ((L.comp U).comp (S.gain q)) R = F := by
      rw [hl]
      apply LinearMap.ext
      intro x
      exact e.apply_symm_apply (F x)
    exact he ▸ (Reads.step hq (L.comp U) hr)

variable [Fintype A]

def rank (W : Scores V A) (a : A) := finrank ℝ (Rewards.diff W a).range

/-- A fixed complement of the common-tie kernel witnesses all schedules,
including changing menus and decoders of unbounded norm. -/
theorem Approaches.rank_le (h : Approaches S ss W) (a : A) : rank W a ≤ total ss := by
  let D := Rewards.diff W a
  obtain ⟨U,hU⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  have hu (x : D.range) : D (U x) = x.val := congrArg Subtype.val (LinearMap.congr_fun hU x)
  obtain ⟨C,hC,hb⟩ := U.toContinuousLinearMap.bound
  let ε := (1/2:ℝ)/C
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨F,_,hF⟩ := h _ he
  have hh (x : Ball F.ker) : ‖(D.comp F.ker.subtype) x.val‖ ≤ ε := by
    apply (pi_norm_le_iff_of_nonneg he.le).mpr
    intro i
    have hw := hF ⟨x.val,x.property⟩ x.val.property
    change ‖W i x.val.val - W a x.val.val‖ ≤ ε
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> linarith [hw i a,hw a i]
  have hinj : Function.Injective (F.comp U) := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have ht : ‖D (U x)‖ ≤ ε * ‖U x‖ := homogeneous _ hh (⟨U x,hx⟩ : F.ker)
    rw [hu] at ht
    have hle : ‖x‖ ≤ ε * (C * ‖x‖) := ht.trans (mul_le_mul_of_nonneg_left (hb x) he.le)
    rw [← mul_assoc,show ε * C = 1 / 2 from div_mul_cancel₀ _ hC.ne'] at hle
    exact norm_le_zero_iff.mp (by linarith)
  simpa only [rank,D,dim_coord] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Embed the difference image, padding if there are surplus coordinates. -/
theorem rank_code (a : A) {d : ℕ} (h : rank W a ≤ d) :
    ∃ F : V →ₗ[ℝ] Coord d, ∀ x, F x = 0 → Rewards.tied W x := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  let D := Rewards.diff W a
  let e := (finBasis ℝ D.range).equivFun
  refine ⟨pack (e.toLinearMap.comp D.rangeRestrict) (0 : V →ₗ[ℝ] Coord m),fun x hx => ?_⟩
  have he : e (D.rangeRestrict x) = 0 := ((pack_zero _ _ _).mp hx).1
  exact (Rewards.zero_iff a x).mp (congrArg Subtype.val (e.map_eq_zero_iff.mp he))

theorem Full.resolves_iff (h : Full S ss) (a : A) : Resolves S ss W ↔ rank W a ≤ total ss := by
  refine ⟨fun he => he.approaches.rank_le a,fun hd => ?_⟩
  obtain ⟨F,hF⟩ := rank_code a hd
  exact ⟨F,h.reads _,hF⟩

theorem Full.uniform_iff (h : Full S ss) (a : A) :
    (∃ p : Plan S.law A ss, p.uniform W) ↔ rank W a ≤ total ss := by
  have : Nonempty A := ⟨a⟩
  constructor
  · rintro ⟨p,hp⟩; exact hp.approaches.rank_le a
  · intro hd
    obtain ⟨p,_,hp⟩ := ((h.resolves_iff a).mpr hd).protocol
    exact ⟨p,hp⟩

/-- An exact dimension statement in both senses, including arbitrary budgets
and arbitrary menus. -/
structure Cost (W : Scores V A) (d : ℕ) : Prop where
  lower : ∀ {Y Q : Type} [Fintype Y] {S : Survey V Q Y} {ss : List (Slot Q)},
    Approaches S ss W → d ≤ total ss
  upper : ∀ {Y Q : Type} [Fintype Y] {S : Survey V Q Y} {ss : List (Slot Q)},
    Full S ss → d ≤ total ss → ∃ p : Plan S.law A ss, (∀ i, p.attained i) ∧ p.uniform W

theorem cost (W : Scores V A) (a : A) : Cost W (rank W a) := by
  have : Nonempty A := ⟨a⟩
  exact ⟨fun h => h.rank_le a,fun h hd => ((h.resolves_iff a).mpr hd).protocol⟩

omit [Fintype A] in
theorem Cost.uniform_iff {d : ℕ} (h : Cost W d) (hf : Full S ss) :
    (∃ p : Plan S.law A ss, p.uniform W) ↔ d ≤ total ss := by
  constructor
  · rintro ⟨p,hp⟩; exact h.lower hp.approaches
  · intro hd; obtain ⟨p,_,hp⟩ := h.upper hf hd; exact ⟨p,hp⟩

omit [Fintype A] in
theorem Cost.width {d : ℕ} (h : Cost W d) {H : ℕ} {s : Slot Q}
    (hf : Full S (List.replicate H s)) :
    (∃ p : Plan S.law A (List.replicate H s), p.uniform W) ↔ d ≤ H * s.width := by
  rw [h.uniform_iff hf]
  simp [total]

end Sequential
