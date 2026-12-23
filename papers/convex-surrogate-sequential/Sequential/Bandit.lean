import Sequential.Feedback
import Sequential.Examples

/-!
# A delayed bandit: exactly one binary arm per query

For arbitrary menus the critical columns of the score matrix must have a
matching into positive-width slots. A finite set of test environments proves
necessity even under pointwise calibration without attainment.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential.Bandit

variable {J A : Type} [Fintype J] {ss : List (Slot J)} {s : Slot J} {r : Finset J}

def arm (j : J) : Vector J →ₗ[ℝ] Vector Unit := LinearMap.pi fun _ => LinearMap.proj j

def seen (s : Slot J) (j : J) (r : Finset J) := if s.width = 0 then r else insert j r

inductive Picks : List (Slot J) → Finset J → Prop
  | nil : Picks [] ∅
  | step {s : Slot J} {ss : List (Slot J)} {r : Finset J} {j : J}
      (hj : j ∈ s.menu) (hr : Picks ss r) : Picks (s::ss) (seen s j r)

omit [Fintype J] in
theorem Picks.size (h : Picks ss r) : r.card ≤ ss.length ∧ r.card ≤ total ss := by
  induction h with
  | nil => simp
  | @step s ss r j _ _ ih =>
    have hh := Finset.card_insert_le j r
    simp only [seen,List.length_cons,total_cons]
    split <;> omega

def spike (j : J) : Vector J := Pi.single j 1

section Scalar

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {C : J → V →ₗ[ℝ] Vector Unit} {W : Scores V A}

omit [Fintype J] in
/-- A fixed schedule cannot see a direction missed by its raw observations. -/
theorem misses {F : V →ₗ[ℝ] Coord (total ss)} (h : Reads (binary C) ss F) :
    ∃ r, Picks ss r ∧ ∀ x, (∀ j ∈ r, C j x () = 0) → F x = 0 := by
  induction ss with
  | nil => exact ⟨∅,.nil,fun _ _ => funext fun i => Fin.elim0 i⟩
  | cons s ss ih =>
    obtain ⟨j,hj,B,G,hG,he⟩ := h.binary_head
    obtain ⟨r,hr,hh⟩ := ih hG
    refine ⟨_,.step hj hr,fun x h => (he _).mpr ?_⟩
    unfold seen at h
    split at h
    next hz => exact ⟨funext fun i => by have := i.isLt; omega,hh x h⟩
    next =>
      have hv : C j x = 0 := funext fun _ => h j (Finset.mem_insert_self _ _)
      exact ⟨by rw [hv,map_zero],hh x (fun k hk => h k (Finset.mem_insert_of_mem hk))⟩

omit [Fintype J] in
/-- A fixed query list is realized by copying the one mean into each
coordinate of its slot. -/
theorem Picks.reads (C : J → V →ₗ[ℝ] Vector Unit) (h : Picks ss r) : ∃ F, Reads (binary C) ss F ∧
    ∀ x, F x = 0 → ∀ j ∈ r, C j x () = 0 := by
  induction h with
  | nil => exact ⟨_,.nil,by simp⟩
  | @step s ss r j hj _ ih =>
    obtain ⟨G,hG,he⟩ := ih
    let B : Vector Unit →ₗ[ℝ] Coord s.width := LinearMap.pi fun _ => LinearMap.proj ()
    refine ⟨_,hG.signal hj B,fun x hx k hk => ?_⟩
    obtain ⟨hl,hr⟩ := (pack_zero _ _ _).mp hx
    unfold seen at hk
    split at hk
    · exact he x hr k hk
    next hz =>
      rcases Finset.mem_insert.mp hk with rfl|h
      · exact congrFun hl ⟨0,Nat.pos_of_ne_zero hz⟩
      exact he x hr k h

/-- Pick one bad direction for each possible query set. The minimum of the
finitely many tolerances at these directions and their negatives suffices. -/
theorem finite_menu {p : Plan (binary C).law A ss} (h : p.calibrates (target W)) :
    ∃ r, Picks ss r ∧ ∀ x, (∀ j ∈ r, C j x () = 0) → Rewards.tied W x := by
  by_contra! hn
  let R := {r : Finset J // Picks ss r}
  have bad (r : R) : ∃ x : Ball V, (∀ j ∈ r.val, C j x.val () = 0) ∧ ¬ Rewards.tied W x.val := by
    obtain ⟨x,hx,hb⟩ := hn _ r.property
    have hz : x ≠ 0 := fun he => hb (fun i j => by simp [he])
    have hp := norm_pos_iff.mpr hz
    refine ⟨⟨‖x‖⁻¹ • x,by simp [norm_smul,inv_mul_cancel₀ hp.ne']⟩,fun j hj => ?_,fun ht => hb ?_⟩
    · simp [hx j hj]
    · intro i j
      have he := ht i j
      simp only [map_smul,smul_eq_mul] at he
      exact mul_left_cancel₀ (inv_ne_zero hp.ne') he
  choose v hv ht using bad
  let opp (r : R) : Ball V := ⟨-(v r).val,by simpa using (v r).property⟩
  choose d hd hh using h
  let c (r : R) := min (d (v r)) (d (opp r))
  obtain ⟨ε,hε,he⟩ := (finite_range c).isCompact.exists_forall_le' continuous_id.continuousOn
    (a := (0 : ℝ)) (by rintro _ ⟨r,rfl⟩; exact lt_min (hd _) (hd _))
  obtain ⟨F,hF,a,ha⟩ := p.path (.inl hε)
  obtain ⟨t,hr,hm⟩ := misses hF
  let r : R := ⟨t,hr⟩
  have hz := hm _ (hv r)
  have hl : ε ≤ c r := he _ (mem_range_self r)
  have hp := hh (v r) a (p.reaches_mono (hl.trans (min_le_left _ _)) (ha _ hz))
  have hq := hh (opp r) a (p.reaches_mono (hl.trans (min_le_right _ _))
    (ha _ (by simp [opp,hz])))
  have same (b) : W b (v r).val = W a (v r).val := by
    have hb := hq b
    simp only [opp,map_neg,neg_le_neg_iff] at hb
    exact le_antisymm (hp b) hb
  exact ht r fun b e => (same b).trans (same e).symm

theorem scalar_iff [Fintype A] [Nonempty A] :
    (∃ p : Plan (binary C).law A ss, p.calibrates (target W)) ↔
    ∃ r, Picks ss r ∧ ∀ x, (∀ j ∈ r, C j x () = 0) → Rewards.tied W x := by
  constructor
  · rintro ⟨p,h⟩; exact finite_menu h
  · rintro ⟨r,hr,he⟩
    obtain ⟨F,hF,h⟩ := hr.reads C
    have hs : Resolves (binary C) ss W := ⟨F,hF,fun x hx => he x (h x hx)⟩
    obtain ⟨p,_,hp⟩ := hs.protocol
    exact ⟨p,hp.calibrates⟩

end Scalar

variable {W : Scores (Vector J) A}

def critical (W : Scores (Vector J) A) := Finset.univ.filter fun j => ¬Rewards.tied W (spike j)

def Covered (ss : List (Slot J)) (W : Scores (Vector J) A) :=
  ∃ r, Picks ss r ∧ critical W ⊆ r

theorem Covered.resolves (h : Covered ss W) : Resolves (binary arm) ss W := by
  obtain ⟨r,hr,hc⟩ := h
  obtain ⟨F,hF,hh⟩ := hr.reads arm
  refine ⟨F,hF,fun x hx a b => ?_⟩
  have he : ∑ j, x j • spike j = x := by
    simp only [spike,← Pi.single_smul,smul_eq_mul,mul_one,Finset.univ_sum_single]
  calc
    W a x = W a (∑ j, x j • spike j) := congrArg _ he.symm
    _ = W b (∑ j, x j • spike j) := by
      rw [map_sum,map_sum]
      apply Finset.sum_congr rfl
      intro j _
      by_cases ht : Rewards.tied W (spike j)
      · rw [map_smul,map_smul,ht a b]
      have hm : j ∈ critical W := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
      rw [show x j = 0 from hh x hx j (hc hm),zero_smul,map_zero,map_zero]
    _ = W b x := congrArg _ he

theorem cover_of_calibrated {p : Plan (binary arm).law A ss} (h : p.calibrates (target W)) :
    Covered ss W := by
  obtain ⟨r,hr,he⟩ := finite_menu h
  refine ⟨r,hr,fun j hj => ?_⟩
  by_contra hn
  refine (Finset.mem_filter.mp hj).2 (he _ fun k hk => ?_)
  have hkj : k ≠ j := fun e => hn (e ▸ hk)
  simp [arm,spike,hkj]

variable [Fintype A] [Nonempty A]

theorem pointwise_iff :
    (∃ p : Plan (binary arm).law A ss, p.calibrates (target W)) ↔ Covered ss W := by
  constructor
  · rintro ⟨p,h⟩; exact cover_of_calibrated h
  · intro h
    obtain ⟨p,_,hp⟩ := h.resolves.protocol
    exact ⟨p,hp.calibrates⟩

theorem uniform_iff : (∃ p : Plan (binary arm).law A ss, p.uniform W) ↔ Covered ss W := by
  constructor
  · rintro ⟨p,h⟩; exact cover_of_calibrated h.calibrates
  · intro h
    obtain ⟨p,_,hp⟩ := h.resolves.protocol
    exact ⟨p,hp⟩

abbrev free (J : Type) : Slot J := ⟨1,univ⟩

variable [Nonempty J]

omit [Fintype J] in
theorem free_cover (H : ℕ) : ∀ t : Finset J, t.card ≤ H →
    ∃ r, Picks (List.replicate H (free J)) r ∧ t ⊆ r := by
    induction H with
    | zero =>
      intro t ht
      have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero ht)
      exact ⟨∅,.nil,by simp [he]⟩
    | succ h ih =>
      intro t ht
      obtain ⟨j,hj⟩ : ∃ j : J, (t.erase j).card ≤ h := by
        rcases t.eq_empty_or_nonempty with he|⟨j,hj⟩
        · exact ⟨Classical.arbitrary J,by simp [he]⟩
        exact ⟨j,by rw [Finset.card_erase_of_mem hj];omega⟩
      obtain ⟨r,hr,hc⟩ := ih _ hj
      rw [List.replicate_succ]
      refine ⟨_,Picks.step (s := free J) (mem_univ j) hr,fun i hi => ?_⟩
      change i ∈ insert j r
      exact Finset.mem_insert.mpr ((eq_or_ne i j).imp_right fun h' => hc (Finset.mem_erase.mpr ⟨h',hi⟩))

omit [Fintype A] [Nonempty A] in
theorem free_iff (H : ℕ) : Covered (List.replicate H (free J)) W ↔ (critical W).card ≤ H := by
  constructor
  · rintro ⟨r,hr,hc⟩
    simpa using (Finset.card_le_card hc).trans hr.size.1
  · exact free_cover H _

/-- One free reward per context-arm pair. A policy acts independently in
each context; every pair is a critical observation. -/
theorem contextual (C : Type) [Fintype C] [Nonempty C] [Nontrivial A] (H : ℕ) :
    let W : Scores (Vector (C × A)) (C → A) := additive fun c a => LinearMap.proj (c,a)
    (∃ p : Plan (binary arm).law (C → A) (List.replicate H (free (C × A))),
      p.calibrates (target W)) ↔ Fintype.card C * Fintype.card A ≤ H := by
  intro W
  rw [pointwise_iff,free_iff]
  have he : critical W = Finset.univ := by
    refine Finset.eq_univ_of_forall fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => ?_⟩
    obtain ⟨b,hb⟩ := exists_ne j.2
    have hh := (additive_tie _ _).mp h j.1 b j.2
    change spike j (j.1,b) = spike j (j.1,j.2) at hh
    simp [spike,Pi.single_apply] at hh
    exact hb (congrArg Prod.snd hh)
  simp [he]

end Sequential.Bandit
