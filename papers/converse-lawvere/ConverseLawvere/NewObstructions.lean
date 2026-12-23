import ConverseLawvere.Defs

/-!
New obstructions, equivalences, and sharpness witnesses for Scott Garrabrant's Converse Lawvere
Problem (`ConverseLawvere.MainConjecture` / `HasLawvereDomain unitInterval`):

1. `hasLawvereDomain_iff_nonempty_model`: `HasLawvereDomain unitInterval` in `Top` is equivalent
   to the existence of a centered filter-probe `Model A` (the topology constructed on `m.test` is
   T₀ and non-T₁ whenever a non-principal probe exists).
2. `not_clopenSep_diag` and concrete space-class corollaries under `ContinuousDiag`:
   `not_extremallyDisconnected`, `not_pSpace`, `not_stronglyZeroDimensional`,
   `not_lindelof_clopenBasis`, `not_baireSpace` (`ℕ → ℕ`), and `not_cantorCube` (`ι → Bool`).
3. `not_countablyCompact`: No countably compact space (no separation axiom assumed, and assuming
   only separate continuity of `f`) admits a surjection onto `C(X, I)`.
4. `not_paracompact_t2`, `not_metricSpace`, and `not_lindelof_regular_t2`: No paracompact
   Hausdorff space — in particular no metric space of any cardinality and no Lindelöf regular
   Hausdorff space — admits even a diagonally jointly continuous (`JointlyContinuousDiag f`)
   surjection onto `C(X, I)`.
5. `not_cStar_embed_unitInterval` and `not_retract_prod_unitInterval`: No space `X` admitting a
   continuous map `s : X × I → X` with `s* : C(X, I) → C(X × I, I)` surjective (in particular,
   no space having `X × I` as a retract) admits a Lawvere domain for `[0, 1]`.
6. `exists_jointlyContinuousDiag`: Sharpness witness for (4) — there exists a (non-Hausdorff)
   space `X = C(I, I)` with `f : X → X → I` satisfying `JointlyContinuousDiag f`,
   `∀ x, Continuous (f x)`, `ContinuousDiag f`, and `SurjectivityCondition f`.
-/

set_option linter.style.longLine false

namespace ConverseLawvere

open Topology Filter Set unitInterval

/-! ### 1. Equivalence of `Top` and filter-probe / convergence-space models -/

/-- A centered filter probe on a carrier set `A`. -/
structure Probe (A : Type) where
  pt : A
  lim : Filter A
  centered : pure pt ≤ lim

def principalProbe {A : Type} (a : A) : Probe A := ⟨a, pure a, le_rfl⟩

/-- A filter-probe (convergence-space) witness for `HasLawvereDomain unitInterval`. -/
structure Model (A : Type) where
  test : Set (Probe A)
  principal : ∀ a, principalProbe a ∈ test
  eval : A → A → I
  joint : ∀ p ∈ test, ∀ q ∈ test,
    Tendsto eval.uncurry (p.lim ×ˢ q.lim) (𝓝 (eval p.pt q.pt))
  cover : ∀ h : A → I, (∀ p ∈ test, Tendsto h p.lim (𝓝 (h p.pt))) → ∃ a, eval a = h

namespace Model

variable {A : Type} (m : Model A)

def embed (a : A) : m.test := ⟨principalProbe a, m.principal a⟩

@[instance_reducible] def top : TopologicalSpace m.test where
  IsOpen U := ∀ p ∈ U, m.embed ⁻¹' U ∈ p.val.lim
  isOpen_univ _ _ := univ_mem
  isOpen_inter _ _ hu hv p hp := inter_mem (hu p hp.1) (hv p hp.2)
  isOpen_sUnion _ hS p hp := by
    obtain ⟨U, hU, hp⟩ := hp
    exact mem_of_superset (hS U hU p hp) (preimage_mono <| subset_sUnion_of_mem hU)

attribute [local instance] top

def forget (p : m.test) : A := p.val.pt

lemma embed_lim (p : m.test) : Tendsto m.embed p.val.lim (𝓝 p) := by
  intro s hs
  obtain ⟨t, hts, ht, hp⟩ := mem_nhds_iff.mp hs
  exact mem_of_superset (ht p hp) (Set.preimage_mono hts)

lemma forget_lim (p : m.test) : Tendsto m.forget (𝓝 p) p.val.lim := by
  intro s hs
  let t : Set m.test := insert p (m.embed '' s)
  refine mem_nhds_iff.mpr ⟨t, ?_, ?_, mem_insert _ _⟩
  · rintro q (rfl | ⟨a, ha, rfl⟩)
    · exact q.val.centered hs
    · exact ha
  · intro q hq
    rcases hq with rfl | ⟨a, ha, rfl⟩
    · exact mem_of_superset hs (fun a ha => Or.inr ⟨a, ha, rfl⟩)
    · exact show m.embed a ∈ t from Or.inr ⟨a, ha, rfl⟩

include m in
theorem realize : MainConjecture := by
  refine ⟨m.test, m.top, fun p q => m.eval (m.forget p) (m.forget q), ?_, ?_⟩
  · apply continuous_iff_continuousAt.mpr
    rintro ⟨p, q⟩
    rw [ContinuousAt, nhds_prod_eq]
    exact (m.joint _ p.property _ q.property).comp ((m.forget_lim p).prodMap (m.forget_lim q))
  · intro h
    have hh (p : m.test) := (h.continuous.tendsto p).comp (m.embed_lim p)
    have he (p : m.test) : h (m.embed (m.forget p)) = h p := by
      have ht := (hh p).mono_left p.val.centered
      exact tendsto_nhds_unique (tendsto_pure_nhds _ _) ht
    obtain ⟨a, ha⟩ := m.cover (h ∘ m.embed) (by
      intro p hp
      change Tendsto _ _ (𝓝 (h (m.embed (m.forget ⟨p, hp⟩))))
      rw [he]
      exact hh _)
    refine ⟨m.embed a, funext fun q => ?_⟩
    exact (congrFun ha (m.forget q)).trans (he q)

end Model

theorem hasLawvereDomain_iff_nonempty_model :
    MainConjecture ↔ ∃ A : Type, Nonempty (Model A) := by
  constructor
  · rintro ⟨X, _, f, hf, hcov⟩
    let nhdsProbe (x : X) : Probe X := ⟨x, 𝓝 x, pure_le_nhds x⟩
    refine ⟨X, ⟨{
      test := { p | (∃ x, p = principalProbe x) ∨ (∃ x, p = nhdsProbe x) }
      principal := fun x => Or.inl ⟨x, rfl⟩
      eval := f
      joint := by
        intro p hp q hq
        have hp_le : p.lim ≤ 𝓝 p.pt := by
          rcases hp with ⟨x, rfl⟩ | ⟨x, rfl⟩
          · exact pure_le_nhds x
          · exact le_rfl
        have hq_le : q.lim ≤ 𝓝 q.pt := by
          rcases hq with ⟨y, rfl⟩ | ⟨y, rfl⟩
          · exact pure_le_nhds y
          · exact le_rfl
        have hcont : Tendsto f.uncurry (𝓝 p.pt ×ˢ 𝓝 q.pt) (𝓝 (f p.pt q.pt)) := by
          rw [← nhds_prod_eq]
          exact hf.continuousAt
        exact hcont.mono_left (Filter.prod_mono hp_le hq_le)
      cover := by
        intro h hh
        have hcont : Continuous h := continuous_iff_continuousAt.mpr fun x =>
          hh (nhdsProbe x) (Or.inr ⟨x, rfl⟩)
        exact hcov ⟨h, hcont⟩
    }⟩⟩
  · rintro ⟨A, ⟨m⟩⟩
    exact m.realize

/-! ### 2. Clopen-separation obstruction (strongly zero-dimensional / extremally disconnected) -/

/-- If `{x | f x x ≤ 1/3}` and `{x | f x x ≥ 2/3}` can be separated by a clopen set,
then `f` cannot satisfy `SurjectivityCondition`. -/
theorem not_clopenSep_diag {X : Type} [TopologicalSpace X]
    (f : X → X → I) (hcov : SurjectivityCondition f)
    (hsep : ∃ C : Set X, IsClopen C ∧
      (∀ x, (f x x : ℝ) ≤ 1 / 3 → x ∈ C) ∧
      (∀ x, (2 / 3 : ℝ) ≤ f x x → x ∉ C)) : False := by
  classical
  obtain ⟨C, hC, hC0, hC1⟩ := hsep
  let hfun : X → I := fun x => if x ∈ C then 1 else 0
  have hcont : Continuous hfun := by
    refine continuous_def.mpr fun U _ => ?_
    by_cases h1 : (1 : I) ∈ U <;> by_cases h0 : (0 : I) ∈ U
    · convert isOpen_univ
      ext x; simp only [mem_preimage, mem_univ, iff_true, hfun]; split_ifs <;> assumption
    · convert hC.isOpen
      ext x; simp only [mem_preimage, hfun]; split_ifs with hx <;> simp [hx, h1, h0]
    · convert hC.isClosed.isOpen_compl
      ext x; simp only [mem_preimage, mem_compl_iff, hfun]; split_ifs with hx <;> simp [hx, h1, h0]
    · convert isOpen_empty
      ext x; simp only [mem_preimage, mem_empty_iff_false, iff_false, hfun]
      split_ifs <;> assumption
  obtain ⟨x, hx⟩ := hcov ⟨hfun, hcont⟩
  have hxx : f x x = hfun x := congrFun hx x
  by_cases hxC : x ∈ C
  · have h1 : (f x x : ℝ) = 1 := by simp [hxx, hfun, hxC]
    exact hC1 x (by linarith) hxC
  · have h0 : (f x x : ℝ) = 0 := by simp [hxx, hfun, hxC]
    exact hxC (hC0 x (by linarith))

/-- No extremally disconnected space admits even a diagonally continuous Lawvere witness. -/
theorem not_extremallyDisconnected {X : Type} [TopologicalSpace X] [ExtremallyDisconnected X]
    (f : X → X → I) (hdiag : ContinuousDiag f) (hcov : SurjectivityCondition f) : False := by
  have hd : Continuous (fun x : X => (f x x : ℝ)) := continuous_subtype_val.comp hdiag
  let U : Set X := { x | (f x x : ℝ) < 1 / 2 }
  have hUo : IsOpen U := isOpen_lt hd continuous_const
  refine not_clopenSep_diag f hcov ⟨closure U,
    ⟨isClosed_closure, ExtremallyDisconnected.open_closure U hUo⟩, ?_, ?_⟩
  · intro x hx
    exact subset_closure (show (f x x : ℝ) < 1 / 2 by linarith)
  · intro x hx hxcl
    have hVo : IsOpen { y : X | (1 / 2 : ℝ) < f y y } := isOpen_lt continuous_const hd
    obtain ⟨y, hyV, hyU⟩ := mem_closure_iff.mp hxcl _ hVo (show (1 / 2 : ℝ) < f x x by linarith)
    linarith [show (1 / 2 : ℝ) < f y y from hyV, show (f y y : ℝ) < 1 / 2 from hyU]

/-- No P-space (every countable intersection of open sets is open) admits even a diagonally
continuous Lawvere witness. -/
theorem not_pSpace {X : Type} [TopologicalSpace X]
    (hp : ∀ s : ℕ → Set X, (∀ n, IsOpen (s n)) → IsOpen (⋂ n, s n))
    (f : X → X → I) (hdiag : ContinuousDiag f) (hcov : SurjectivityCondition f) : False := by
  have hd : Continuous (fun x : X => (f x x : ℝ)) := continuous_subtype_val.comp hdiag
  let C : Set X := { x | (f x x : ℝ) ≤ 1 / 3 }
  have hCc : IsClosed C := isClosed_le hd continuous_const
  have hCeq : C = ⋂ n : ℕ, { x : X | (f x x : ℝ) < 1 / 3 + 1 / ((n : ℝ) + 1) } := by
    ext x
    simp only [C, Set.mem_ofPred_eq, mem_iInter]
    constructor
    · intro hx n
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · intro hall
      by_contra hgt
      push Not at hgt
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
      have hlt := hall n
      linarith
  have hCo : IsOpen C := by
    rw [hCeq]
    exact hp _ fun n => isOpen_lt hd continuous_const
  refine not_clopenSep_diag f hcov ⟨C, ⟨hCc, hCo⟩, fun _ hx => hx, fun x hx hxC => ?_⟩
  linarith [show (f x x : ℝ) ≤ 1 / 3 from hxC]

/-- No strongly zero-dimensional space (every pair of disjoint zero-sets of `C(X, I)` is
separated by a clopen set) admits even a diagonally continuous Lawvere witness. -/
theorem not_stronglyZeroDimensional {X : Type} [TopologicalSpace X]
    (hszd : ∀ g : C(X, I), ∃ C : Set X, IsClopen C ∧
      (∀ x, g x = 0 → x ∈ C) ∧ (∀ x, g x = 1 → x ∉ C))
    (f : X → X → I) (hdiag : ContinuousDiag f) (hcov : SurjectivityCondition f) : False := by
  have hd : Continuous (fun x : X => (f x x : ℝ)) := continuous_subtype_val.comp hdiag
  let gr (x : X) : ℝ := max 0 (min 1 (3 * (f x x : ℝ) - 1))
  have hgr_cont : Continuous gr := by fun_prop
  have hgr_mem (x : X) : gr x ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  let g : C(X, I) := ⟨fun x => ⟨gr x, hgr_mem x⟩, hgr_cont.subtype_mk _⟩
  obtain ⟨C, hC, hC0, hC1⟩ := hszd g
  refine not_clopenSep_diag f hcov ⟨C, hC, ?_, ?_⟩
  · intro x hx
    apply hC0 x
    apply Subtype.ext
    change max 0 (min 1 (3 * (f x x : ℝ) - 1)) = 0
    have hle : 3 * (f x x : ℝ) - 1 ≤ 0 := by linarith
    exact max_eq_left (le_trans (min_le_right _ _) hle)
  · intro x hx
    apply hC1 x
    apply Subtype.ext
    change max 0 (min 1 (3 * (f x x : ℝ) - 1)) = 1
    have hge : 1 ≤ 3 * (f x x : ℝ) - 1 := by linarith
    simp only [min_eq_left hge, max_eq_right zero_le_one]

/-- No Lindelöf space with a basis of clopen sets admits even a diagonally continuous Lawvere
witness. -/
theorem not_lindelof_clopenBasis {X : Type} [TopologicalSpace X] [LindelofSpace X]
    (B : Set (Set X)) (hB_basis : TopologicalSpace.IsTopologicalBasis B)
    (hB_clopen : ∀ U ∈ B, IsClopen U)
    (f : X → X → I) (hdiag : ContinuousDiag f) (hcov : SurjectivityCondition f) : False := by
  classical
  have : Nonempty X := ⟨(hcov (ContinuousMap.const X 0)).choose⟩
  have hd : Continuous (fun x : X => (f x x : ℝ)) := continuous_subtype_val.comp hdiag
  let F₀ : Set X := { x | (f x x : ℝ) ≤ 1 / 3 }
  let F₁ : Set X := { x | (2 / 3 : ℝ) ≤ f x x }
  have hF₀c : IsClosed F₀ := isClosed_le hd continuous_const
  have hF₁c : IsClosed F₁ := isClosed_le continuous_const hd
  have hF_disj : Disjoint F₀ F₁ := Set.disjoint_left.mpr fun x h0 h1 => by
    linarith [show (f x x : ℝ) ≤ 1 / 3 from h0, show (2 / 3 : ℝ) ≤ f x x from h1]
  have hcov_ex (x : X) : ∃ U ∈ B, x ∈ U ∧ (Disjoint U F₀ ∨ Disjoint U F₁) := by
    by_cases hx1 : x ∈ F₁
    · have hx0 : x ∈ F₀ᶜ := fun h0 => Set.disjoint_left.mp hF_disj h0 hx1
      obtain ⟨U, hUB, hxU, hUsub⟩ := hB_basis.mem_nhds_iff.mp (hF₀c.isOpen_compl.mem_nhds hx0)
      exact ⟨U, hUB, hxU, Or.inl (Set.subset_compl_iff_disjoint_right.mp hUsub)⟩
    · obtain ⟨U, hUB, hxU, hUsub⟩ := hB_basis.mem_nhds_iff.mp (hF₁c.isOpen_compl.mem_nhds hx1)
      exact ⟨U, hUB, hxU, Or.inr (Set.subset_compl_iff_disjoint_right.mp hUsub)⟩
  choose Ux hUxB hxUx hUx_disj using hcov_ex
  obtain ⟨idx, hidx_cov⟩ := isLindelof_univ.indexed_countable_subcover Ux
    (fun x => (hB_clopen _ (hUxB x)).isOpen)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxUx x⟩)
  let W (n : ℕ) : Set X := Ux (idx n)
  have hW_clopen (n : ℕ) : IsClopen (W n) := hB_clopen _ (hUxB (idx n))
  have hW_disj (n : ℕ) : Disjoint (W n) F₀ ∨ Disjoint (W n) F₁ := hUx_disj (idx n)
  let W' (n : ℕ) : Set X := W n \ ⋃ k ∈ Finset.range n, W k
  have hW'_clopen (n : ℕ) : IsClopen (W' n) := by
    have hprev_clopen : IsClopen (⋃ k ∈ Finset.range n, W k) :=
      (Finset.range n).finite_toSet.isClopen_biUnion fun k _ => hW_clopen k
    exact (hW_clopen n).diff hprev_clopen
  have hW'_cov (x : X) : ∃ n, x ∈ W' n := by
    have hex : ∃ n, x ∈ W n := Set.mem_iUnion.mp (hidx_cov (Set.mem_univ x))
    let n := Nat.find hex
    refine ⟨n, Nat.find_spec hex, ?_⟩
    simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
    intro k hk hxk
    exact Nat.find_min hex hk hxk
  have hW'_disj (m n : ℕ) (hmn : m ≠ n) : Disjoint (W' m) (W' n) := by
    rw [Set.disjoint_left]
    intro x hxm hxn
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · exact hxn.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) hxm.1)
    · exact hxm.2 (Set.mem_biUnion (Finset.mem_range.mpr hgt) hxn.1)
  let C : Set X := ⋃ (n : ℕ) (_ : Disjoint (W' n) F₁), W' n
  let D : Set X := ⋃ (n : ℕ) (_ : ¬ Disjoint (W' n) F₁), W' n
  have hCo : IsOpen C := isOpen_iUnion fun n => isOpen_iUnion fun _ => (hW'_clopen n).isOpen
  have hDo : IsOpen D := isOpen_iUnion fun n => isOpen_iUnion fun _ => (hW'_clopen n).isOpen
  have hCD_compl : Cᶜ = D := by
    ext x
    simp only [mem_compl_iff, C, D, Set.mem_iUnion, not_exists]
    constructor
    · intro hnot
      obtain ⟨n, hxn⟩ := hW'_cov x
      exact ⟨n, fun hdisj => hnot n hdisj hxn, hxn⟩
    · rintro ⟨n, hndisj, hxn⟩ m hmdisj hxm
      have hmn : m = n := by
        by_contra hne
        exact Set.disjoint_left.mp (hW'_disj m n hne) hxm hxn
      exact hndisj (hmn ▸ hmdisj)
  have hCc : IsClosed C := by
    rw [← isOpen_compl_iff, hCD_compl]
    exact hDo
  refine not_clopenSep_diag f hcov ⟨C, ⟨hCc, hCo⟩, ?_, ?_⟩
  · intro x hx0
    obtain ⟨n, hxn⟩ := hW'_cov x
    have hdisj1 : Disjoint (W' n) F₁ := by
      rcases hW_disj n with h0 | h1
      · exfalso; exact Set.disjoint_left.mp h0 hxn.1 hx0
      · exact h1.mono_left Set.sdiff_subset
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨hdisj1, hxn⟩⟩
  · intro x hx1 hxC
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hxC
    obtain ⟨hdisj1, hxn⟩ := Set.mem_iUnion.mp hn
    exact Set.disjoint_left.mp hdisj1 hxn hx1

/-- Corollary: Baire space `ℕ → ℕ` admits no diagonally continuous Lawvere witness. -/
theorem not_baireSpace (f : (ℕ → ℕ) → (ℕ → ℕ) → I)
    (hdiag : ContinuousDiag f) (hcov : SurjectivityCondition f) : False := by
  have hB := isTopologicalBasis_pi (ι := ℕ) (X := fun _ => ℕ)
    (T := fun _ => Set.univ) (fun _ => TopologicalSpace.isTopologicalBasis_opens)
  refine not_lindelof_clopenBasis _ hB ?_ f hdiag hcov
  rintro S ⟨U, F, -, rfl⟩
  rw [Set.pi_def]
  exact F.finite_toSet.isClopen_biInter fun i _ =>
    ⟨(isClosed_discrete (U i)).preimage (continuous_apply i),
     (isOpen_discrete (U i)).preimage (continuous_apply i)⟩

/-- Corollary: Every Cantor cube `ι → Bool` admits no diagonally continuous Lawvere witness. -/
theorem not_cantorCube {ι : Type} (f : (ι → Bool) → (ι → Bool) → I)
    (hdiag : ContinuousDiag f) (hcov : SurjectivityCondition f) : False := by
  have hB := isTopologicalBasis_pi (ι := ι) (X := fun _ => Bool)
    (T := fun _ => Set.univ) (fun _ => TopologicalSpace.isTopologicalBasis_opens)
  refine not_lindelof_clopenBasis _ hB ?_ f hdiag hcov
  rintro S ⟨U, F, -, rfl⟩
  rw [Set.pi_def]
  exact F.finite_toSet.isClopen_biInter fun i _ =>
    ⟨(isClosed_discrete (U i)).preimage (continuous_apply i),
     (isOpen_discrete (U i)).preimage (continuous_apply i)⟩

/-! ### 3. Countably compact obstruction (requires only separate continuity) -/

/-- No countably compact space admits even a separately continuous surjection onto `C(X, I)`. -/
theorem not_countablyCompact {X : Type} [TopologicalSpace X]
    (hcc : IsCountablyCompact (Set.univ : Set X))
    (f : X → X → I)
    (hsep₁ : ∀ y, Continuous (fun x => f x y))
    (hsep₂ : ∀ x, Continuous (fun y => f x y))
    (hcov : SurjectivityCondition f) : False := by
  obtain ⟨y₀⟩ : Nonempty X := ⟨(hcov (ContinuousMap.const X 0)).choose⟩
  let g : C(X, I) := ⟨fun x => f x y₀, hsep₁ y₀⟩
  have hg_surj : Function.Surjective g := fun c => by
    obtain ⟨x, hx⟩ := hcov (ContinuousMap.const X c)
    exact ⟨x, congrFun hx y₀⟩
  -- Pick `y n` with `g (y n) = 1 / (n + 2)`
  have hy_ex (n : ℕ) : ∃ y : X, (g y : ℝ) = 1 / ((n : ℝ) + 2) := by
    have hmem : (1 / ((n : ℝ) + 2)) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith
    obtain ⟨y, hy⟩ := hg_surj ⟨1 / ((n : ℝ) + 2), hmem⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  choose y hy using hy_ex
  -- For each `m`, build `ψ m : I → I` with `ψ m t = 0` for `t ≤ 1/(m+2)` and `1` for `t ≥ 1/(m+1)`
  let ψr (m : ℕ) (t : ℝ) : ℝ :=
    max 0 (min 1 (((m : ℝ) + 1) * ((m : ℝ) + 2) * (t - 1 / ((m : ℝ) + 2))))
  have hψ_cont (m : ℕ) : Continuous (ψr m) := by fun_prop
  have hψ_mem (m : ℕ) (t : ℝ) : ψr m t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hψ_zero (m : ℕ) : ψr m 0 = 0 := by
    have hneg : ((m : ℝ) + 1) * ((m : ℝ) + 2) * (0 - 1 / ((m : ℝ) + 2)) ≤ 0 := by
      have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
      have hm12 : (0 : ℝ) < ((m : ℝ) + 1) * ((m : ℝ) + 2) := mul_pos hm1 hm2
      have hinv : (0 : ℝ) < 1 / ((m : ℝ) + 2) := div_pos one_pos hm2
      nlinarith
    exact max_eq_left (le_trans (min_le_right _ _) hneg)
  have hψ_one (m n : ℕ) (hmn : n + 1 ≤ m) : ψr m (1 / ((n : ℝ) + 2)) = 1 := by
    have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hm2 : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hle : (n : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast (show n + 2 ≤ m + 1 by omega)
    have hge : 1 ≤ ((m : ℝ) + 1) * ((m : ℝ) + 2) * (1 / ((n : ℝ) + 2) - 1 / ((m : ℝ) + 2)) := by
      have hsub : 1 / ((n : ℝ) + 2) - 1 / ((m : ℝ) + 2) =
          (((m : ℝ) + 2) - ((n : ℝ) + 2)) / (((n : ℝ) + 2) * ((m : ℝ) + 2)) := by
        field_simp
      rw [hsub]
      have hnum : 1 ≤ ((m : ℝ) + 2) - ((n : ℝ) + 2) := by linarith
      have hmul : ((m : ℝ) + 1) * ((m : ℝ) + 2) *
          ((((m : ℝ) + 2) - ((n : ℝ) + 2)) / (((n : ℝ) + 2) * ((m : ℝ) + 2))) =
          ((m : ℝ) + 1) * (((m : ℝ) + 2) - ((n : ℝ) + 2)) / ((n : ℝ) + 2) := by
        field_simp
      rw [hmul, one_le_div hn2]
      nlinarith
    simp only [ψr, min_eq_left hge, max_eq_right zero_le_one]
  -- Pick codes `x m` for `ψ m ∘ g`
  have hx_ex (m : ℕ) : ∃ x : X, ∀ z : X, (f x z : ℝ) = ψr m (g z) := by
    let hm : C(X, I) := ⟨fun z => ⟨ψr m (g z), hψ_mem m _⟩,
      ((hψ_cont m).comp (continuous_subtype_val.comp g.continuous)).subtype_mk _⟩
    obtain ⟨x, hx⟩ := hcov hm
    exact ⟨x, fun z => congrArg Subtype.val (congrFun hx z)⟩
  choose x hx using hx_ex
  -- Extract cluster points `x*` of `x` and `y*` of `y`
  obtain ⟨xStar, -, hxStar⟩ := hcc (f := Filter.map x Filter.atTop) (by simp)
  obtain ⟨yStar, -, hyStar⟩ := hcc (f := Filter.map y Filter.atTop) (by simp)
  -- Helper: a cluster point of a convergent sequence in ℝ equals its limit
  have eq_of_cluster {a b : ℝ} {u : ℕ → ℝ} (hcl : MapClusterPt a Filter.atTop u)
      (ht : Tendsto u Filter.atTop (𝓝 b)) : a = b := by
    by_contra hne
    obtain ⟨U, V, hUo, hVo, haU, hbV, hdisj⟩ := t2_separation hne
    have hUV : U ∩ V ∈ 𝓝 a ⊓ Filter.map u Filter.atTop :=
      Filter.inter_mem_inf (hUo.mem_nhds haU) (ht (hVo.mem_nhds hbV))
    obtain ⟨z, hzU, hzV⟩ := hcl.nonempty_of_mem hUV
    exact Set.disjoint_left.mp hdisj hzU hzV
  -- Step 1: `g yStar = 0` since `g (y n) = 1 / (n + 2) → 0`
  have hgyStar : (g yStar : ℝ) = 0 := by
    have hcl : MapClusterPt (g yStar : ℝ) Filter.atTop (fun n => (g (y n) : ℝ)) :=
      hyStar.map (continuous_subtype_val.comp g.continuous).continuousAt tendsto_map
    have htend : Tendsto (fun n : ℕ => (g (y n) : ℝ)) Filter.atTop (𝓝 (0 : ℝ)) := by
      have : (fun n : ℕ => (g (y n) : ℝ)) = fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        ext n; rw [hy n]; push_cast; ring
      rw [this]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    exact eq_of_cluster hcl htend
  -- Step 2: `f xStar yStar = 0` since `f (x m) yStar = ψr m 0 = 0`
  have hf0 : (f xStar yStar : ℝ) = 0 := by
    have hcl : MapClusterPt (f xStar yStar : ℝ) Filter.atTop (fun m => (f (x m) yStar : ℝ)) :=
      hxStar.map (continuous_subtype_val.comp (hsep₁ yStar)).continuousAt tendsto_map
    have heq : (fun m : ℕ => (f (x m) yStar : ℝ)) = fun _ => (0 : ℝ) := funext fun m => by
      rw [hx m yStar, hgyStar, hψ_zero]
    rw [heq] at hcl
    exact eq_of_cluster hcl tendsto_const_nhds
  -- Step 3: For every `n`, `f xStar (y n) = 1`
  have hfn (n : ℕ) : (f xStar (y n) : ℝ) = 1 := by
    have hcl : MapClusterPt (f xStar (y n) : ℝ) Filter.atTop (fun m => (f (x m) (y n) : ℝ)) :=
      hxStar.map (continuous_subtype_val.comp (hsep₁ (y n))).continuousAt tendsto_map
    have htend : Tendsto (fun m : ℕ => (f (x m) (y n) : ℝ)) Filter.atTop (𝓝 (1 : ℝ)) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Filter.eventually_ge_atTop (n + 1)] with m hm
      rw [hx m (y n), hy n, hψ_one m n hm]
    exact eq_of_cluster hcl htend
  -- Step 4: `f xStar yStar = 1` since `f xStar (y n) = 1` for all `n`
  have hf1 : (f xStar yStar : ℝ) = 1 := by
    have hcl : MapClusterPt (f xStar yStar : ℝ) Filter.atTop (fun n => (f xStar (y n) : ℝ)) :=
      hyStar.map (continuous_subtype_val.comp (hsep₂ xStar)).continuousAt tendsto_map
    have heq : (fun n : ℕ => (f xStar (y n) : ℝ)) = fun _ => (1 : ℝ) := funext hfn
    rw [heq] at hcl
    exact eq_of_cluster hcl tendsto_const_nhds
  linarith

/-! ### 4. Paracompact Hausdorff (and general Metric) obstruction -/

/-- Combinatorial SDR lemma: any point-finite family of infinite sets admits an injective choice
of representatives. -/
lemma exists_injective_mem_of_pointFinite_infinite {ι X : Type*}
    (V : ι → Set X) (hinf : ∀ i, (V i).Infinite)
    (hpf : ∀ x : X, { i : ι | x ∈ V i }.Finite) :
    ∃ p : ι → X, Function.Injective p ∧ ∀ i, p i ∈ V i := by
  classical
  -- Shrink each `V i` to a countably infinite range `range (e i) ⊆ V i`
  let eSub (i : ι) : ℕ ↪ V i := (hinf i).natEmbedding
  let e (i : ι) : ℕ ↪ X := (eSub i).trans (Function.Embedding.subtype _)
  let C (i : ι) : Set X := Set.range (e i)
  have hC_sub (i : ι) : C i ⊆ V i := fun x ⟨n, hn⟩ => hn ▸ (eSub i n).property
  have hC_inf (i : ι) : (C i).Infinite := Set.infinite_range_of_injective (e i).injective
  -- Overlap graph on `ι`
  let adj (i j : ι) : Prop := ∃ x, x ∈ C i ∧ x ∈ C j
  have hadj_countable (i : ι) : { j : ι | adj i j }.Countable := by
    have hsub : { j : ι | adj i j } ⊆ ⋃ n : ℕ, { j : ι | (e i n : X) ∈ V j } := by
      rintro j ⟨x, ⟨n, rfl⟩, hx⟩
      exact Set.mem_iUnion.mpr ⟨n, hC_sub j hx⟩
    exact (Set.countable_iUnion fun n => (hpf (e i n : X)).countable).mono hsub
  let r := Relation.EqvGen adj
  let st : Setoid ι := Relation.EqvGen.setoid adj
  -- Each connected component is countable (by BFS layers)
  have hcomp_countable (i₀ : ι) : { j : ι | r i₀ j }.Countable := by
    let layer : ℕ → Set ι := Nat.rec {i₀} fun _ S => S ∪ ⋃ i ∈ S, { j | adj i j }
    have hlayer_cnt : ∀ k, (layer k).Countable := by
      intro k
      induction k with
      | zero => exact Set.countable_singleton i₀
      | succ k ih =>
        exact ih.union (ih.biUnion fun i _ => hadj_countable i)
    have hsub : { j : ι | r i₀ j } ⊆ ⋃ k : ℕ, layer k := by
      intro j hj
      change Relation.EqvGen adj i₀ j at hj
      have hsymm : ∀ a b, adj a b → adj b a := fun a b ⟨x, ha, hb⟩ => ⟨x, hb, ha⟩
      -- Prove for any `a b`, if `a ∈ ⋃ k, layer k` and `r a b` then `b ∈ ⋃ k, layer k`
      suffices ∀ a b, Relation.EqvGen adj a b →
          (a ∈ ⋃ k, layer k ↔ b ∈ ⋃ k, layer k) by
        exact (this i₀ j hj).mp (Set.mem_iUnion.mpr ⟨0, Set.mem_singleton i₀⟩)
      intro a b hab
      induction hab with
      | rel x y hxy =>
        constructor
        · intro hx
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
          exact Set.mem_iUnion.mpr ⟨k + 1, Or.inr (Set.mem_biUnion hk hxy)⟩
        · intro hy
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hy
          exact Set.mem_iUnion.mpr ⟨k + 1, Or.inr (Set.mem_biUnion hk (hsymm x y hxy))⟩
      | refl _ => rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (Set.countable_iUnion hlayer_cnt).mono hsub
  -- For each component `c`, choose an injective map on the component
  have hcomp_choice (c : Quotient st) :
      ∃ f : { i : ι // Quotient.mk st i = c } → X,
        Function.Injective f ∧ ∀ i, f i ∈ C i.val := by
    rcases Quotient.exists_rep c with ⟨i₀, rfl⟩
    have hcnt : Countable { i : ι // Quotient.mk st i = Quotient.mk st i₀ } := by
      have hsub : Set.Countable { j : ι | r i₀ j } := hcomp_countable i₀
      have heq : { i : ι // Quotient.mk st i = Quotient.mk st i₀ } ≃ { j : ι // r i₀ j } :=
        { toFun := fun ⟨i, hi⟩ => ⟨i, (Quotient.eq.mp hi).symm⟩
          invFun := fun ⟨i, hi⟩ => ⟨i, Quotient.sound hi.symm⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact heq.countable_iff.mpr hsub.to_subtype
    -- Use an injection `enc : Comp ↪ ℕ`
    obtain ⟨enc, henc⟩ := Countable.exists_injective_nat
      { i : ι // Quotient.mk st i = Quotient.mk st i₀ }
    -- Recursively pick `seq : ℕ → Option X` so `seq n = some x` with `x ∈ C i` when `enc i = n`
    let inv (n : ℕ) : Option { i : ι // Quotient.mk st i = Quotient.mk st i₀ } :=
      if h : ∃ i, enc i = n then some h.choose else none
    let step : ∀ n : ℕ, (Fin n → Option X) → Option X := fun n prev =>
      match inv n with
      | none => none
      | some i =>
        let used : Finset X := (Finset.univ : Finset (Fin n)).biUnion fun k =>
          match prev k with | none => ∅ | some x => {x}
        some ((hC_inf i.val).exists_notMem_finset used).choose
    let prefs : ∀ n : ℕ, Fin n → Option X := Nat.rec Fin.elim0 fun n prev =>
      Fin.snoc prev (step n prev)
    let seq (n : ℕ) : Option X := step n (prefs n)
    have hprefs_eq : ∀ n (k : Fin n), prefs n k = seq k.val := by
      intro n
      induction n with
      | zero => intro k; exact k.elim0
      | succ n ih =>
        intro k
        refine Fin.lastCases ?_ (fun j => ?_) k
        · simp only [prefs, Fin.snoc_last, seq, Fin.val_last]
        · simp only [prefs, Fin.snoc_castSucc, Fin.val_castSucc]
          exact ih j
    have hseq_eq (n : ℕ) : seq n = step n (fun k : Fin n => seq k.val) := by
      change step n (prefs n) = step n (fun k : Fin n => seq k.val)
      congr 1; exact funext (hprefs_eq n)
    have hseq_some (i : { i : ι // Quotient.mk st i = Quotient.mk st i₀ }) :
        ∃ x, seq (enc i) = some x ∧ x ∈ C i.val ∧
          ∀ k : Fin (enc i), seq k.val ≠ some x := by
      rw [hseq_eq]
      have hinv : inv (enc i) = some i := by
        have hex : ∃ j, enc j = enc i := ⟨i, rfl⟩
        simp only [inv, hex, ↓reduceDIte]
        congr 1
        exact henc hex.choose_spec
      simp only [step, hinv]
      set used : Finset X := (Finset.univ : Finset (Fin (enc i))).biUnion fun k =>
        match seq k.val with | none => ∅ | some x => {x}
      refine ⟨((hC_inf i.val).exists_notMem_finset used).choose, rfl,
        ((hC_inf i.val).exists_notMem_finset used).choose_spec.1, ?_⟩
      intro k hk
      have hmem : ((hC_inf i.val).exists_notMem_finset used).choose ∈ used := by
        refine Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, ?_⟩
        rw [hk]; simp
      exact ((hC_inf i.val).exists_notMem_finset used).choose_spec.2 hmem
    choose f hf_seq hf_mem hf_ne using hseq_some
    refine ⟨f, ?_, hf_mem⟩
    intro i j hij
    by_contra hne
    have hne_enc : enc i ≠ enc j := fun h => hne (henc h)
    rcases lt_or_gt_of_ne hne_enc with hlt | hgt
    · exact hf_ne j ⟨enc i, hlt⟩ ((hf_seq i).trans (congrArg some hij))
    · exact hf_ne i ⟨enc j, hgt⟩ ((hf_seq j).trans (congrArg some hij.symm))
  choose compF hcompF_inj hcompF_mem using hcomp_choice
  refine ⟨fun i => compF (Quotient.mk st i) ⟨i, rfl⟩, ?_,
    fun i => hC_sub i (hcompF_mem (Quotient.mk st i) ⟨i, rfl⟩)⟩
  intro i j hij
  dsimp only at hij
  by_cases hsame : Quotient.mk st i = Quotient.mk st j
  · have hcast : ∀ (c : Quotient st) (hc : Quotient.mk st j = c),
        compF (Quotient.mk st j) ⟨j, rfl⟩ = compF c ⟨j, hc⟩ := fun _ hc => by cases hc; rfl
    exact congrArg Subtype.val (hcompF_inj (Quotient.mk st i) (hij.trans (hcast _ hsame.symm)))
  · exfalso
    have hi := hcompF_mem (Quotient.mk st i) ⟨i, rfl⟩
    have hj := hcompF_mem (Quotient.mk st j) ⟨j, rfl⟩
    rw [← hij] at hj
    exact hsame (Quotient.sound (Relation.EqvGen.rel i j ⟨_, hi, hj⟩))

/-- Joint continuity of `f : X → X → D` at every point `(x, x)` of the diagonal. -/
def JointlyContinuousDiag {X D : Type} [TopologicalSpace X] [TopologicalSpace D]
    (f : X → X → D) : Prop := ∀ x, ContinuousAt f.uncurry (x, x)

lemma jointlyContinuousDiag_of_jointlyContinuous {X D : Type} [TopologicalSpace X]
    [TopologicalSpace D] {f : X → X → D} (hf : JointlyContinuous f) :
    JointlyContinuousDiag f := fun _ => hf.continuousAt

/-- No paracompact Hausdorff space admits even a diagonally jointly continuous surjection onto
`C(X, I)` (and hence no Lawvere domain for `[0, 1]`). -/
theorem not_paracompact_t2 {X : Type} [TopologicalSpace X] [T2Space X] [ParacompactSpace X]
    (f : X → X → I) (hf : JointlyContinuousDiag f) (hcov : SurjectivityCondition f) : False := by
  classical
  -- Step 1: Open cover by diagonal oscillation < 1/4
  have hcover_ex (x : X) :
      ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ((∀ u ∈ U, ∀ v ∈ U, (f u v : ℝ) < 3 / 4) ∨
         (∀ u ∈ U, ∀ v ∈ U, (1 / 4 : ℝ) < f u v)) := by
    have hcont : ContinuousAt (fun p : X × X => (f p.1 p.2 : ℝ)) (x, x) :=
      continuous_subtype_val.continuousAt.comp (hf x)
    by_cases hle : (f x x : ℝ) ≤ 1 / 2
    · have hmem : { p : X × X | (f p.1 p.2 : ℝ) < 3 / 4 } ∈ 𝓝 (x, x) :=
        hcont.eventually (Iio_mem_nhds (by linarith))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hmem
      obtain ⟨W₁, hW₁s, hW₁o, hxW₁⟩ := mem_nhds_iff.mp hU₁
      obtain ⟨W₂, hW₂s, hW₂o, hxW₂⟩ := mem_nhds_iff.mp hU₂
      refine ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨hxW₁, hxW₂⟩, Or.inl fun u hu v hv => ?_⟩
      exact hsub (Set.mk_mem_prod (hW₁s hu.1) (hW₂s hv.2))
    · have hmem : { p : X × X | (1 / 4 : ℝ) < f p.1 p.2 } ∈ 𝓝 (x, x) :=
        hcont.eventually (Ioi_mem_nhds (by linarith))
      rw [nhds_prod_eq, Filter.mem_prod_iff] at hmem
      obtain ⟨U₁, hU₁, U₂, hU₂, hsub⟩ := hmem
      obtain ⟨W₁, hW₁s, hW₁o, hxW₁⟩ := mem_nhds_iff.mp hU₁
      obtain ⟨W₂, hW₂s, hW₂o, hxW₂⟩ := mem_nhds_iff.mp hU₂
      refine ⟨W₁ ∩ W₂, hW₁o.inter hW₂o, ⟨hxW₁, hxW₂⟩, Or.inr fun u hu v hv => ?_⟩
      exact hsub (Set.mk_mem_prod (hW₁s hu.1) (hW₂s hv.2))
  choose U hUo hxU hUosc using hcover_ex
  have hUcov : ⋃ x, U x = Set.univ := Set.eq_univ_of_forall fun x => Set.mem_iUnion.mpr ⟨x, hxU x⟩
  -- Step 2: Precise locally finite open refinement `V`
  obtain ⟨V, hVo, hVcov, hVlf, hVsub⟩ := precise_refinement U hUo hUcov
  -- Classify indices into `I₀` (f < 3/4 on V×V) and `I₁` (f > 1/4 on V×V)
  let isZero (x : X) : Prop := ∀ u ∈ V x, ∀ v ∈ V x, (f u v : ℝ) < 3 / 4
  have hI_alt (x : X) : isZero x ∨ (∀ u ∈ V x, ∀ v ∈ V x, (1 / 4 : ℝ) < f u v) := by
    rcases hUosc x with h0 | h1
    · exact Or.inl fun u hu v hv => h0 u (hVsub x hu) v (hVsub x hv)
    · exact Or.inr fun u hu v hv => h1 u (hVsub x hu) v (hVsub x hv)
  -- Step 3: Finite-set part `S` (locally finite union of finite sets => every subset is closed)
  let S : Set X := ⋃ (x : X) (_ : (V x).Finite), V x
  have hS_sub_closed : ∀ T ⊆ S, IsClosed T := by
    intro T hTS
    have hTeq : T = ⋃ x : X, if (V x).Finite then T ∩ V x else ∅ := by
      ext y; constructor
      · intro hy
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp (hTS hy)
        obtain ⟨hfin, hyV⟩ := Set.mem_iUnion.mp hx
        exact Set.mem_iUnion.mpr ⟨x, by simp [hfin, hy, hyV]⟩
      · intro hy
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
        split_ifs at hx with hfin
        · exact hx.1
        · exact hx.elim
    rw [hTeq]
    refine (hVlf.subset fun x => ?_).isClosed_iUnion fun x => ?_
    · split_ifs
      · exact Set.inter_subset_right
      · exact Set.empty_subset _
    · split_ifs with hfin
      · exact (hfin.subset Set.inter_subset_right).isClosed
      · exact isClosed_empty
  let S₀ : Set X := { y ∈ S | (f y y : ℝ) ≤ 1 / 4 }
  let S₁ : Set X := { y ∈ S | (3 / 4 : ℝ) ≤ f y y }
  let Smid : Set X := { y ∈ S | 1 / 4 < (f y y : ℝ) ∧ (f y y : ℝ) < 3 / 4 }
  -- Step 4: Remaining infinite `V x` not already satisfied by `S₀`/`S₁`
  let ι' := { x : X // (V x).Infinite ∧
    (isZero x → Disjoint (V x) S₀) ∧ (¬ isZero x → Disjoint (V x) S₁) }
  let W (i : ι') : Set X := V i.val \ (S₀ ∪ S₁)
  have hW_inf (i : ι') : (W i).Infinite := by
    have hdisj : Disjoint (V i.val) (S₀ ∪ S₁) := by
      rw [Set.disjoint_union_right]
      by_cases h0 : isZero i.val
      · refine ⟨i.property.2.1 h0, Set.disjoint_left.mpr fun y hyV hyS₁ => ?_⟩
        have hlt : (f y y : ℝ) < 3 / 4 := h0 y hyV y hyV
        linarith [hyS₁.2]
      · refine ⟨Set.disjoint_left.mpr fun y hyV hyS₀ => ?_, i.property.2.2 h0⟩
        have hgt : (1 / 4 : ℝ) < f y y := (hI_alt i.val).resolve_left h0 y hyV y hyV
        linarith [hyS₀.2]
    dsimp only [W]
    rw [hdisj.sdiff_eq_left]
    exact i.property.1
  have hW_pf (y : X) : { i : ι' | y ∈ W i }.Finite := by
    have hVpf : { x : X | y ∈ V x }.Finite := by
      obtain ⟨U, hU, hfin⟩ := hVlf y
      exact hfin.subset fun x hx => ⟨y, hx, mem_of_mem_nhds hU⟩
    have hsub : Subtype.val '' { i : ι' | y ∈ W i } ⊆ { x : X | y ∈ V x } := by
      rintro x ⟨i, hi, rfl⟩; exact hi.1
    exact (hVpf.subset hsub).of_finite_image (Subtype.val_injective.injOn)
  obtain ⟨p, hp_inj, hp_mem⟩ := exists_injective_mem_of_pointFinite_infinite W hW_inf hW_pf
  -- Step 5: Build closed disjoint sets `A` (value 1) and `B` (value 0)
  let P₀ : Set X := { y | ∃ i : ι', isZero i.val ∧ p i = y }
  let P₁ : Set X := { y | ∃ i : ι', ¬ isZero i.val ∧ p i = y }
  have hP_closed (Q : Set ι') : IsClosed (p '' Q) := by
    have hEq : p '' Q = ⋃ x : X, if h : ∃ i : ι', i.val = x ∧ i ∈ Q then {p h.choose} else ∅ := by
      ext y; constructor
      · rintro ⟨i, hiQ, rfl⟩
        refine Set.mem_iUnion.mpr ⟨i.val, ?_⟩
        have hex : ∃ j : ι', j.val = i.val ∧ j ∈ Q := ⟨i, rfl, hiQ⟩
        simp only [hex, ↓reduceDIte]
        have heq : hex.choose = i := Subtype.ext hex.choose_spec.1
        simp [heq]
      · intro hy
        obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hy
        split_ifs at hx with hex
        · rw [Set.mem_singleton_iff] at hx
          exact ⟨hex.choose, hex.choose_spec.2, hx.symm⟩
        · exact hx.elim
    rw [hEq]
    refine (hVlf.subset fun x => ?_).isClosed_iUnion fun x => ?_
    · split_ifs with hex
      · rw [Set.singleton_subset_iff]
        have hmem := (hp_mem hex.choose).1
        rwa [hex.choose_spec.1] at hmem
      · exact Set.empty_subset _
    · split_ifs
      · exact isClosed_singleton
      · exact isClosed_empty
  have hP₀_closed : IsClosed P₀ := by
    have : P₀ = p '' { i : ι' | isZero i.val } := by ext y; simp [P₀]
    rw [this]; exact hP_closed _
  have hP₁_closed : IsClosed P₁ := by
    have : P₁ = p '' { i : ι' | ¬ isZero i.val } := by ext y; simp [P₁]
    rw [this]; exact hP_closed _
  let A : Set X := S₀ ∪ P₀ ∪ (Smid \ P₁)
  let B : Set X := S₁ ∪ P₁
  have hA_closed : IsClosed A :=
    ((hS_sub_closed S₀ fun _ h => h.1).union hP₀_closed).union
      (hS_sub_closed (Smid \ P₁) fun _ h => h.1.1)
  have hB_closed : IsClosed B :=
    (hS_sub_closed S₁ fun _ h => h.1).union hP₁_closed
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro y hyA hyB
    rcases hyA with (hyS₀ | ⟨i, hi0, rfl⟩) | ⟨hyMid, hyNotP₁⟩
    · rcases hyB with hyS₁ | ⟨j, _, rfl⟩
      · linarith [hyS₀.2, hyS₁.2]
      · exact (hp_mem j).2 (Or.inl hyS₀)
    · rcases hyB with hyS₁ | ⟨j, hj1, hij⟩
      · exact (hp_mem i).2 (Or.inr hyS₁)
      · exact hj1 (hp_inj hij ▸ hi0)
    · rcases hyB with hyS₁ | hyP₁
      · linarith [hyMid.2.2, hyS₁.2]
      · exact hyNotP₁ hyP₁
  -- Step 6: Urysohn's lemma produces `h : C(X, I)` with `h = 0` on `B` and `h = 1` on `A`
  obtain ⟨hr, hrB, hrA, hr01⟩ := exists_continuous_zero_one_of_isClosed hB_closed hA_closed hAB_disj.symm
  let h : C(X, I) := ⟨fun y => ⟨hr y, hr01 y⟩, hr.continuous.subtype_mk _⟩
  obtain ⟨x, hx⟩ := hcov h
  have hfx (y : X) : (f x y : ℝ) = hr y := congrArg Subtype.val (congrFun hx y)
  -- Step 7: Contradiction for `x`
  by_cases hxS : x ∈ S
  · by_cases h1 : (f x x : ℝ) ≤ 1 / 4
    · have hA : x ∈ A := Or.inl (Or.inl ⟨hxS, h1⟩)
      have hval : hr x = 1 := hrA hA
      rw [← hfx x] at hval
      linarith
    · by_cases h2 : (3 / 4 : ℝ) ≤ f x x
      · have hB : x ∈ B := Or.inl ⟨hxS, h2⟩
        have hval : hr x = 0 := hrB hB
        rw [← hfx x] at hval
        linarith
      · have hMid : x ∈ Smid := ⟨hxS, lt_of_not_ge h1, lt_of_not_ge h2⟩
        by_cases hxP₁ : x ∈ P₁
        · have hval : hr x = 0 := hrB (Or.inr hxP₁)
          rw [← hfx x] at hval
          linarith [hMid.2.1]
        · have hval : hr x = 1 := hrA (Or.inr ⟨hMid, hxP₁⟩)
          rw [← hfx x] at hval
          linarith [hMid.2.2]
  · obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp (hVcov.symm ▸ Set.mem_univ x)
    have hVk_inf : (V k).Infinite := fun hfin => hxS (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨hfin, hxk⟩⟩)
    by_cases hk0 : isZero k
    · by_cases hdisj : Disjoint (V k) S₀
      · let i : ι' := ⟨k, hVk_inf, fun _ => hdisj, fun h => (h hk0).elim⟩
        have hyV : p i ∈ V k := (hp_mem i).1
        have hyA : p i ∈ A := Or.inl (Or.inr ⟨i, hk0, rfl⟩)
        have h1 : hr (p i) = 1 := hrA hyA
        have hlt : (f x (p i) : ℝ) < 3 / 4 := hk0 x hxk (p i) hyV
        rw [hfx (p i), h1] at hlt
        linarith
      · rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨y, hyV, hyS₀⟩ := hdisj
        have h1 : hr y = 1 := hrA (Or.inl (Or.inl hyS₀))
        have hlt : (f x y : ℝ) < 3 / 4 := hk0 x hxk y hyV
        rw [hfx y, h1] at hlt
        linarith
    · have hk1 : ∀ u ∈ V k, ∀ v ∈ V k, (1 / 4 : ℝ) < f u v := (hI_alt k).resolve_left hk0
      by_cases hdisj : Disjoint (V k) S₁
      · let i : ι' := ⟨k, hVk_inf, fun h => (hk0 h).elim, fun _ => hdisj⟩
        have hyV : p i ∈ V k := (hp_mem i).1
        have hyB : p i ∈ B := Or.inr ⟨i, hk0, rfl⟩
        have h0 : hr (p i) = 0 := hrB hyB
        have hgt : (1 / 4 : ℝ) < f x (p i) := hk1 x hxk (p i) hyV
        rw [hfx (p i), h0] at hgt
        linarith
      · rw [Set.not_disjoint_iff] at hdisj
        obtain ⟨y, hyV, hyS₁⟩ := hdisj
        have h0 : hr y = 0 := hrB (Or.inl hyS₁)
        have hgt : (1 / 4 : ℝ) < f x y := hk1 x hxk y hyV
        rw [hfx y, h0] at hgt
        linarith

/-- Corollary: No metric space of any cardinality admits even a diagonally jointly continuous
surjection onto `C(X, I)`. -/
theorem not_metricSpace {X : Type} [MetricSpace X]
    (f : X → X → I) (hf : JointlyContinuousDiag f) (hcov : SurjectivityCondition f) : False :=
  not_paracompact_t2 f hf hcov

/-- Every Lindelöf regular space is paracompact (Morita's theorem). -/
lemma paracompactSpace_of_lindelof_regular {X : Type} [TopologicalSpace X]
    [LindelofSpace X] [RegularSpace X] : ParacompactSpace X where
  locallyFinite_refinement α s hso hscov := by
    classical
    by_cases hne : Nonempty X
    · have hreg (x : X) : ∃ a : α, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧ closure W ⊆ s a := by
        obtain ⟨a, hxa⟩ := Set.mem_iUnion.mp (hscov.symm ▸ Set.mem_univ x)
        obtain ⟨V, hVnhds, hVc, hVsub⟩ := exists_mem_nhds_isClosed_subset ((hso a).mem_nhds hxa)
        obtain ⟨W, hWsub, hWo, hxW⟩ := mem_nhds_iff.mp hVnhds
        exact ⟨a, W, hWo, hxW, (closure_minimal hWsub hVc).trans hVsub⟩
      choose ax Wx hWxo hxWx hWxcl using hreg
      obtain ⟨idx, hidx_cov⟩ := isLindelof_univ.indexed_countable_subcover Wx hWxo
        (fun x _ => Set.mem_iUnion.mpr ⟨x, hxWx x⟩)
      let t (n : ℕ) : Set X := s (ax (idx n)) \ ⋃ k ∈ Finset.range n, closure (Wx (idx k))
      refine ⟨ℕ, t, ?_, ?_, ?_, ?_⟩
      · intro n
        exact (hso _).sdiff ((Finset.range n).finite_toSet.isClosed_biUnion fun _ _ => isClosed_closure)
      · refine Set.eq_univ_of_forall fun x => ?_
        have hex : ∃ n, x ∈ closure (Wx (idx n)) := by
          obtain ⟨n, hxn⟩ := Set.mem_iUnion.mp (hidx_cov (Set.mem_univ x))
          exact ⟨n, subset_closure hxn⟩
        let n := Nat.find hex
        refine Set.mem_iUnion.mpr ⟨n, hWxcl (idx n) (Nat.find_spec hex), ?_⟩
        simp only [Set.mem_iUnion, Finset.mem_range, not_exists]
        intro k hk hxk
        exact Nat.find_min hex hk hxk
      · intro x
        obtain ⟨m, hxm⟩ := Set.mem_iUnion.mp (hidx_cov (Set.mem_univ x))
        refine ⟨Wx (idx m), (hWxo (idx m)).mem_nhds hxm, ?_⟩
        refine (Set.finite_le_nat m).subset fun n hn => ?_
        by_contra hgt
        have hlt : m < n := Nat.lt_of_not_le hgt
        obtain ⟨y, hy1, hy2⟩ := hn
        exact hy1.2 (Set.mem_biUnion (Finset.mem_range.mpr hlt) (subset_closure hy2))
      · intro n
        exact ⟨ax (idx n), Set.sdiff_subset⟩
    · refine ⟨Empty, Empty.elim, fun e => e.elim, ?_, fun x => (hne ⟨x⟩).elim, fun e => e.elim⟩
      ext x; exact (hne ⟨x⟩).elim

/-- Corollary: No Lindelöf regular Hausdorff space admits even a diagonally jointly continuous
surjection onto `C(X, I)`. -/
theorem not_lindelof_regular_t2 {X : Type} [TopologicalSpace X]
    [LindelofSpace X] [RegularSpace X] [T2Space X]
    (f : X → X → I) (hf : JointlyContinuousDiag f) (hcov : SurjectivityCondition f) : False := by
  have : ParacompactSpace X := paracompactSpace_of_lindelof_regular
  exact not_paracompact_t2 f hf hcov

/-! ### 5. Product / retract obstruction via explicit fixed-point-free self-map of `C(I, I)` -/

/-- Explicit continuous self-map of `C(I, I)` with no fixed point:
retract onto `{h | h 0 = 0 ∧ h 1 = 1}` and precompose with `t ↦ t ^ 2`. -/
def shiftNoFix (h : C(I, I)) : C(I, I) where
  toFun t :=
    let s : ℝ := (t : ℝ) ^ 2
    let v : ℝ := (h ⟨s, ⟨sq_nonneg _, by nlinarith [t.2.1, t.2.2]⟩⟩ : ℝ)
      - (1 - s) * (h 0 : ℝ) + s * (1 - (h 1 : ℝ))
    ⟨max 0 (min 1 v), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  continuous_toFun := by
    have hsq : Continuous (fun t : I => (⟨(t : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [t.2.1, t.2.2]⟩⟩ : I)) :=
      (continuous_subtype_val.pow 2).subtype_mk _
    have hval : Continuous (fun t : I =>
        (h ⟨(t : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [t.2.1, t.2.2]⟩⟩ : ℝ)
        - (1 - (t : ℝ) ^ 2) * (h 0 : ℝ) + (t : ℝ) ^ 2 * (1 - (h 1 : ℝ))) := by
      have h1 : Continuous (fun t : I => (h ⟨(t : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [t.2.1, t.2.2]⟩⟩ : ℝ)) :=
        continuous_subtype_val.comp (h.continuous.comp hsq)
      have h2 : Continuous (fun t : I => (1 - (t : ℝ) ^ 2) * (h 0 : ℝ)) := by fun_prop
      have h3 : Continuous (fun t : I => (t : ℝ) ^ 2 * (1 - (h 1 : ℝ))) := by fun_prop
      exact (h1.sub h2).add h3
    exact (continuous_const.max (continuous_const.min hval)).subtype_mk _

lemma continuous_shiftNoFix : Continuous shiftNoFix := by
  refine ContinuousMap.continuous_of_continuous_uncurry shiftNoFix ?_
  have hsq : Continuous (fun p : C(I, I) × I =>
      (p.1, (⟨(p.2 : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [p.2.2.1, p.2.2.2]⟩⟩ : I))) :=
    continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd |>.pow 2).subtype_mk _)
  have hev1 : Continuous (fun p : C(I, I) × I =>
      (p.1 ⟨(p.2 : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [p.2.2.1, p.2.2.2]⟩⟩ : ℝ)) :=
    continuous_subtype_val.comp (continuous_eval.comp hsq)
  have hev0 : Continuous (fun p : C(I, I) × I => (p.1 0 : ℝ)) :=
    continuous_subtype_val.comp ((continuous_eval_const (0 : I)).comp continuous_fst)
  have hev1c : Continuous (fun p : C(I, I) × I => (p.1 1 : ℝ)) :=
    continuous_subtype_val.comp ((continuous_eval_const (1 : I)).comp continuous_fst)
  have hs : Continuous (fun p : C(I, I) × I => (p.2 : ℝ) ^ 2) :=
    (continuous_subtype_val.comp continuous_snd).pow 2
  have hval : Continuous (fun p : C(I, I) × I =>
      (p.1 ⟨(p.2 : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [p.2.2.1, p.2.2.2]⟩⟩ : ℝ)
      - (1 - (p.2 : ℝ) ^ 2) * (p.1 0 : ℝ) + (p.2 : ℝ) ^ 2 * (1 - (p.1 1 : ℝ))) :=
    (hev1.sub ((continuous_const.sub hs).mul hev0)).add (hs.mul (continuous_const.sub hev1c))
  exact (continuous_const.max (continuous_const.min hval)).subtype_mk _

lemma shiftNoFix_ne (h : C(I, I)) : shiftNoFix h ≠ h := by
  intro hfix
  have h0 : (h 0 : ℝ) = 0 := by
    have := congrArg Subtype.val (congrFun (congrArg DFunLike.coe hfix) (0 : I))
    simpa [shiftNoFix] using this.symm
  have h1 : (h 1 : ℝ) = 1 := by
    have := congrArg Subtype.val (congrFun (congrArg DFunLike.coe hfix) (1 : I))
    simpa [shiftNoFix] using this.symm
  have hsq_eq (t : I) :
      (h ⟨(t : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [t.property.1, t.property.2]⟩⟩ : ℝ) = (h t : ℝ) := by
    have := congrArg Subtype.val (congrFun (congrArg DFunLike.coe hfix) t)
    simp only [shiftNoFix, ContinuousMap.coe_mk, h0, h1, mul_zero, sub_self, sub_zero, add_zero] at this
    rw [min_eq_right (h _).property.2, max_eq_right (h _).property.1] at this
    exact this
  -- By induction, `h (t ^ (2 ^ n)) = h t` for all `t : I` and `n : ℕ`
  have hpow (t : I) (n : ℕ) :
      (h ⟨(t : ℝ) ^ (2 ^ n), ⟨pow_nonneg t.2.1 _, pow_le_one₀ t.2.1 t.2.2⟩⟩ : ℝ) = (h t : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hpow_eq : (t : ℝ) ^ (2 ^ (n + 1)) = ((t : ℝ) ^ (2 ^ n)) ^ 2 := by
        rw [pow_succ, pow_mul]
      let u : I := ⟨(t : ℝ) ^ (2 ^ n), ⟨pow_nonneg t.2.1 _, pow_le_one₀ t.2.1 t.2.2⟩⟩
      have hu := hsq_eq u
      have harg : (⟨(t : ℝ) ^ (2 ^ (n + 1)),
          ⟨pow_nonneg t.2.1 _, pow_le_one₀ t.2.1 t.2.2⟩⟩ : I) =
          ⟨(u : ℝ) ^ 2, ⟨sq_nonneg _, by nlinarith [u.2.1, u.2.2]⟩⟩ := Subtype.ext hpow_eq
      rw [harg, hu, ih]
  -- For any `t < 1`, `t ^ (2 ^ n) → 0`, hence `h t = h 0 = 0`
  have hlt_zero (t : I) (ht : (t : ℝ) < 1) : (h t : ℝ) = 0 := by
    have htend_pow : Tendsto (fun n : ℕ => (t : ℝ) ^ (2 ^ n)) Filter.atTop (𝓝 (0 : ℝ)) := by
      have hsub : Tendsto (fun n : ℕ => (t : ℝ) ^ n) Filter.atTop (𝓝 (0 : ℝ)) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one t.2.1 ht
      have h2pow : Tendsto (fun n : ℕ => 2 ^ n) Filter.atTop Filter.atTop :=
        tendsto_atTop_atTop.mpr fun N => ⟨N, fun n hn => le_trans hn (Nat.le_of_lt Nat.lt_two_pow_self)⟩
      exact hsub.comp h2pow
    have htend_I : Tendsto (fun n : ℕ => (⟨(t : ℝ) ^ (2 ^ n),
        ⟨pow_nonneg t.2.1 _, pow_le_one₀ t.2.1 t.2.2⟩⟩ : I)) Filter.atTop (𝓝 (0 : I)) := by
      rw [tendsto_subtype_rng]
      exact htend_pow
    have hcont : Tendsto (fun n : ℕ => (h ⟨(t : ℝ) ^ (2 ^ n),
        ⟨pow_nonneg t.2.1 _, pow_le_one₀ t.2.1 t.2.2⟩⟩ : ℝ)) Filter.atTop (𝓝 (h 0 : ℝ)) :=
      (continuous_subtype_val.comp h.continuous).continuousAt.tendsto.comp htend_I
    have hconst : (fun n : ℕ => (h ⟨(t : ℝ) ^ (2 ^ n),
        ⟨pow_nonneg t.2.1 _, pow_le_one₀ t.2.1 t.2.2⟩⟩ : ℝ)) = fun _ => (h t : ℝ) :=
      funext (hpow t)
    rw [hconst] at hcont
    exact (tendsto_nhds_unique tendsto_const_nhds hcont).trans h0
  -- Take `t_n = 1 - 1 / (n + 2) → 1` to contradict `h 1 = 1`
  let seq (n : ℕ) : I := ⟨1 - 1 / ((n : ℝ) + 2), by
    constructor
    · have : 1 / ((n : ℝ) + 2) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    · have : (0 : ℝ) ≤ 1 / ((n : ℝ) + 2) := by positivity
      linarith⟩
  have hseq_lt (n : ℕ) : (seq n : ℝ) < 1 := by
    have : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
    change 1 - 1 / ((n : ℝ) + 2) < 1
    linarith
  have hseq_tend : Tendsto seq Filter.atTop (𝓝 (1 : I)) := by
    rw [tendsto_subtype_rng]
    have h0' : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 (0 : ℝ)) := by
      have : (fun n : ℕ => 1 / ((n : ℝ) + 2)) = fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ) + 1) := by
        ext n; push_cast; ring
      rw [this]
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h1' : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) Filter.atTop (𝓝 ((1 : ℝ) - 0)) :=
      tendsto_const_nhds.sub h0'
    rw [sub_zero] at h1'
    exact h1'
  have hcont1 : Tendsto (fun n : ℕ => (h (seq n) : ℝ)) Filter.atTop (𝓝 (h 1 : ℝ)) :=
    (continuous_subtype_val.comp h.continuous).continuousAt.tendsto.comp hseq_tend
  have hzero : (fun n : ℕ => (h (seq n) : ℝ)) = fun _ => (0 : ℝ) :=
    funext fun n => hlt_zero (seq n) (hseq_lt n)
  rw [hzero, h1] at hcont1
  have := tendsto_nhds_unique tendsto_const_nhds hcont1
  norm_num at this

/-- No Lawvere domain `X` for `[0, 1]` admits a continuous map `s : X × I → X` such that every
continuous `k : X × I → I` factors through `s`. -/
theorem not_cStar_embed_unitInterval {X : Type} [TopologicalSpace X]
    (f : X → X → I) (hf : JointlyContinuous f) (hcov : SurjectivityCondition f)
    (s : X × I → X) (hs : Continuous s)
    (hsurj : ∀ k : C(X × I, I), ∃ k' : C(X, I), ∀ p, k' (s p) = k p) : False := by
  -- Build jointly continuous `F : X × X → C(I, I)` by `F(x, y)(t) = f x (s (y, t))`
  let F : X → X → C(I, I) := fun x y =>
    ⟨fun t => f x (s (y, t)),
      hf.comp (continuous_const.prodMk (hs.comp (continuous_const.prodMk continuous_id)))⟩
  have hF_joint : Continuous F.uncurry := by
    refine ContinuousMap.continuous_of_continuous_uncurry F.uncurry ?_
    change Continuous (fun p : (X × X) × I => f p.1.1 (s (p.1.2, p.2)))
    exact hf.comp ((continuous_fst.comp continuous_fst).prodMk
      (hs.comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
  have hF_diag : Continuous (fun x => shiftNoFix (F x x)) :=
    continuous_shiftNoFix.comp (hF_joint.comp (continuous_id.prodMk continuous_id))
  -- Uncurry `x ↦ shiftNoFix (F x x)` to `k : C(X × I, I)`
  let k : C(X × I, I) :=
    ⟨fun p => shiftNoFix (F p.1 p.1) p.2,
      continuous_eval.comp ((hF_diag.comp continuous_fst).prodMk continuous_snd)⟩
  obtain ⟨k', hk'⟩ := hsurj k
  obtain ⟨x₀, hx₀⟩ := hcov k'
  have hfix : shiftNoFix (F x₀ x₀) = F x₀ x₀ := by
    ext t
    have h1 := hk' (x₀, t)
    have h2 := congrFun hx₀ (s (x₀, t))
    exact congrArg Subtype.val (h2.trans h1).symm
  exact shiftNoFix_ne (F x₀ x₀) hfix

/-- Corollary: No Lawvere domain `X` for `[0, 1]` has `X × I` as a retract. -/
theorem not_retract_prod_unitInterval {X : Type} [TopologicalSpace X]
    (f : X → X → I) (hf : JointlyContinuous f) (hcov : SurjectivityCondition f)
    (s : X × I → X) (r : X → X × I) (hs : Continuous s) (hr : Continuous r)
    (hrs : ∀ p, r (s p) = p) : False :=
  not_cStar_embed_unitInterval f hf hcov s hs fun k =>
    ⟨⟨fun x => k (r x), k.continuous.comp hr⟩, fun p => by simp [hrs]⟩

/-! ### 6. Sharpness of `not_paracompact_t2`: diagonal joint continuity holds without Hausdorff -/

/-- Sharpness witness for `not_paracompact_t2`: dropping the paracompact Hausdorff hypothesis
allows diagonal joint continuity (`JointlyContinuousDiag f`), right-factor continuity
(`∀ x, Continuous (f x)`), `ContinuousDiag f`, and `SurjectivityCondition f` simultaneously on a
non-T₁ topology on `X = C(I, I)`. -/
theorem exists_jointlyContinuousDiag :
    ∃ (X : Type) (_ : TopologicalSpace X) (f : X → X → I),
      JointlyContinuousDiag f ∧ (∀ x, Continuous (f x)) ∧ ContinuousDiag f ∧
        SurjectivityCondition f ∧ ¬ T1Space X := by
  classical
  -- Choose a fixed point `fp h` for every `h : C(I, I)` using `hasFixedPoints_unitInterval`
  choose fp hfp using hasFixedPoints_unitInterval
  -- Subbasis sets `U h₀ δ ε`: constrains `fp k` near `fp h₀` and `k t` near `fp h₀` for `t` near `fp h₀`
  let U (h₀ : C(I, I)) (δ ε : ℝ) : Set C(I, I) :=
    { k | |(fp k : ℝ) - fp h₀| < δ ∧ ∀ t : I, |(t : ℝ) - fp h₀| < δ → |(k t : ℝ) - fp h₀| < ε }
  let S : Set (Set C(I, I)) := { A | ∃ (h₀ : C(I, I)) (δ ε : ℝ), 0 < δ ∧ 0 < ε ∧ A = U h₀ δ ε }
  let topX : TopologicalSpace C(I, I) := TopologicalSpace.generateFrom S
  let f : C(I, I) → C(I, I) → I := fun h k => h (fp k)
  let c : I → C(I, I) := fun t => ContinuousMap.const I t
  have hfp_const (t : I) : fp (c t) = t := (hfp (c t)).symm
  -- Step 1: Every `U h₀ δ ε` with `δ, ε > 0` is open in `topX`
  have hU_open (h₀ : C(I, I)) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) : IsOpen (U h₀ δ ε) :=
    TopologicalSpace.isOpen_generateFrom_of_mem ⟨h₀, δ, ε, hδ, hε, rfl⟩
  -- Step 2: `fp : C(I, I) → I` is continuous
  have hfp_cont : Continuous fp := continuous_iff_continuousAt.mpr fun k => by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro δ hδ
    have hkU : k ∈ U k δ 2 := by
      refine ⟨by simpa using hδ, fun t _ => ?_⟩
      have h1 : (k t : ℝ) - fp k ≤ 1 := by linarith [(k t).2.2, (fp k).2.1]
      have h2 : -1 ≤ (k t : ℝ) - fp k := by linarith [(k t).2.1, (fp k).2.2]
      rw [abs_lt]; constructor <;> linarith
    refine Filter.mem_of_superset ((hU_open k hδ (by norm_num)).mem_nhds hkU) fun k' hk' => ?_
    simpa [Subtype.dist_eq, Real.dist_eq] using hk'.1
  -- Step 3: `JointlyContinuousDiag f`
  have hdiag_joint : JointlyContinuousDiag f := fun h => by
    rw [ContinuousAt, Metric.tendsto_nhds]
    intro ε hε
    have hh_cont : ContinuousAt (fun t : I => (h t : ℝ)) (fp h) :=
      (continuous_subtype_val.comp h.continuous).continuousAt
    obtain ⟨δ, hδ, hδ_bound⟩ := Metric.continuousAt_iff.mp hh_cont ε hε
    have hhU : h ∈ U h δ ε := by
      refine ⟨by simpa using hδ, fun t ht => ?_⟩
      have ht' : dist t (fp h) < δ := by simpa [Subtype.dist_eq, Real.dist_eq] using ht
      have := hδ_bound ht'
      simpa [Real.dist_eq, hfp h] using this
    have hU_nhds : U h δ ε ∈ 𝓝 h := (hU_open h hδ hε).mem_nhds hhU
    have hprod_nhds : U h δ ε ×ˢ U h δ ε ∈ 𝓝 (h, h) := by
      rw [nhds_prod_eq]
      exact Filter.prod_mem_prod hU_nhds hU_nhds
    refine Filter.mem_of_superset hprod_nhds ?_
    rintro ⟨h', k'⟩ ⟨hh', hk'⟩
    have hval : |(h' (fp k') : ℝ) - fp h| < ε := hh'.2 (fp k') hk'.1
    simpa [f, Subtype.dist_eq, Real.dist_eq, hfp h] using hval
  -- Step 4: `c : I → C(I, I)` is continuous
  have hc_cont : Continuous c := by
    refine continuous_generateFrom_iff.mpr ?_
    rintro _ ⟨h₀, δ, ε, hδ, hε, rfl⟩
    have hpre : c ⁻¹' U h₀ δ ε = Metric.ball (fp h₀) (min δ ε) := by
      ext t
      simp only [mem_preimage, U, Set.mem_ofPred_eq, hfp_const, c, ContinuousMap.const_apply,
        Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, lt_min_iff]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, h2 (fp h₀) (by simpa using hδ)⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, fun _ _ => h2⟩
    rw [hpre]
    exact Metric.isOpen_ball
  -- Step 5: Every open set containing `h` also contains `c (fp h)`
  have hopen_const : ∀ A : Set C(I, I), IsOpen A → ∀ h ∈ A, c (fp h) ∈ A := by
    intro A hA
    induction hA with
    | basic A hAS =>
      rcases hAS with ⟨h₀, δ, ε, hδ, hε, rfl⟩
      intro h hh
      refine ⟨by simpa [hfp_const] using hh.1, fun t _ => ?_⟩
      have hself := hh.2 (fp h) hh.1
      simpa [c, ContinuousMap.const_apply, hfp h] using hself
    | univ => intro _ _; trivial
    | inter s t _ _ ihs iht => intro h hh; exact ⟨ihs h hh.1, iht h hh.2⟩
    | sUnion T _ ih =>
      intro h hh
      obtain ⟨s, hsT, hhs⟩ := hh
      exact ⟨s, hsT, ih s hsT h hhs⟩
  -- Step 6: `SurjectivityCondition f`
  have hcov : SurjectivityCondition f := by
    intro g
    let k' : C(I, I) := g.comp ⟨c, hc_cont⟩
    refine ⟨k', funext fun h => ?_⟩
    change g (c (fp h)) = g h
    by_contra hne
    obtain ⟨V₁, V₂, hV₁o, hV₂o, hgh, hgc, hdisj⟩ := t2_separation (Ne.symm hne)
    have hmem : c (fp h) ∈ g ⁻¹' V₁ :=
      hopen_const (g ⁻¹' V₁) (hV₁o.preimage g.continuous) h hgh
    exact Set.disjoint_left.mp hdisj hmem hgc
  -- Step 7: `X` is not `T1Space` (`c (fp id)` lies in every open neighborhood of `id`, yet `id ≠ c (fp id)`)
  have hnotT1 : ¬ T1Space C(I, I) := by
    intro hT1
    let idI : C(I, I) := ContinuousMap.id I
    have hne : c (fp idI) ≠ idI := by
      intro heq
      have h0 : (fp idI : ℝ) = 0 := congrArg (fun k : C(I, I) => (k 0 : ℝ)) heq
      have h1 : (fp idI : ℝ) = 1 := congrArg (fun k : C(I, I) => (k 1 : ℝ)) heq
      linarith
    have ho : IsOpen ({c (fp idI)}ᶜ : Set C(I, I)) := isClosed_singleton.isOpen_compl
    have hid_mem : idI ∈ ({c (fp idI)}ᶜ : Set C(I, I)) := Ne.symm hne
    exact hopen_const _ ho idI hid_mem rfl
  refine ⟨C(I, I), topX, f, hdiag_joint, ?_, ?_, hcov, hnotT1⟩
  · intro h
    exact h.continuous.comp hfp_cont
  · change Continuous (fun h : C(I, I) => h (fp h))
    have heq : (fun h : C(I, I) => h (fp h)) = fp := funext hfp
    rw [heq]
    exact hfp_cont

end ConverseLawvere
