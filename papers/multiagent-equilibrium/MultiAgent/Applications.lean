import MultiAgent.Equilibrium

/-! Two sharp specializations: the entire one-agent reflective frontier, and
an N-agent linear public good with distinct private benefits and costs. -/
namespace MultiAgent
open Machine Compiler

section Alone
variable (G : EmbeddedGame 1) (O : ReflectiveOracle)

theorem solo_iff (σ : ProgramProfile G O) : ReflectivelyStable G O σ ↔
    ∀ y : G.Play, G.u y 0 ≤ G.u (outcome σ) 0 := by
  constructor
  · intro hr y
    have h := hr 0 (install y (fun _ => y))
      ((descendant_iff ..).mpr (fun j hj => (hj (Subsingleton.elim j 0)).elim))
    rwa [installed_play] at h
  · intro h i q _
    rw [Subsingleton.elim i 0]
    exact h _

theorem solo_exists : ∃ σ : ProgramProfile G O, ParetoEfficient G σ ∧
    ReflectivelyStable G O σ ∧ JointResistance G σ ∧ ExposureFree G σ := by
  obtain ⟨x, _, hx⟩ := Finset.exists_max_image Finset.univ (fun y => G.u y 0) Finset.univ_nonempty
  have hm (y : G.Play) (i : Fin 1) : G.u y i ≤ G.u x i := by
    rw [Subsingleton.elim i 0]
    exact hx y (Finset.mem_univ _)
  apply (master_iff G O).mpr
  refine ⟨x, ?_, ?_⟩
  · rintro y ⟨_,i,hi⟩
    exact (hm y i).not_gt hi
  · intro S hs
    obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
    exact ⟨x, fun _ => ⟨fun _ hg => (hm _ i).not_gt (hg i hi),
      fun _ j hj => (hj (Subsingleton.elim i j ▸ hi)).elim⟩⟩
end Alone

/-- One unit of each contribution benefits i by `benefit i`. The contributor
pays their own `cost`. Move zero contributes. -/
structure Fund (N : ℕ) where
  benefit : Fin N → ℤ
  cost : Fin N → ℤ
  positive : ∀ i, 0 < benefit i

namespace Fund
variable {N : ℕ} (F : Fund N)

def contributors (y : Fin N → Fin 2) : Group N := Finset.univ.filter fun i => y i = 0

def game : EmbeddedGame N where
  width := 1
  u y i := (contributors y).card * F.benefit i - if y i = 0 then F.cost i else 0

def backers (y : F.game.Play) : Group N := Finset.univ.filter fun i => y i = 0

theorem member (y : F.game.Play) (i : Fin N) : i ∈ F.backers y ↔ y i = 0 := by
  simp [backers]

def full : F.game.Play := fun _ => 0

def withdraw : F.game.Play := fun _ => 1

def feasible : Prop := ∀ i, F.cost i ≤ N * F.benefit i

theorem utility (y : F.game.Play) (i : Fin N) : F.game.u y i =
    (F.backers y).card * F.benefit i - if y i = 0 then F.cost i else 0 := rfl

theorem at_full (i : Fin N) : F.game.u F.full i = N * F.benefit i - F.cost i := by
  have he : F.backers F.full = Finset.univ := by ext j; simp [member, full]
  rw [F.utility, he, Finset.card_fin, if_pos (show F.full i = 0 from rfl)]

private theorem count_empty {y : F.game.Play} (h : ∀ i, y i ≠ 0) : F.backers y = ∅ := by
  ext i
  simp [member, h]

private theorem contributed {y : F.game.Play} {i : Fin N} (h : y i = 0) :
    F.game.u y i ≤ F.game.u F.full i := by
  have hc : ((F.backers y).card : ℤ) ≤ N := by
    exact Int.ofNat_le.mpr (by simpa using (F.backers y).card_le_univ)
  rw [F.utility, F.at_full, if_pos h]
  have := mul_le_mul_of_nonneg_right hc (F.positive i).le
  omega

theorem efficient (h : F.feasible) : Efficient F.game F.full := by
  rintro y ⟨hle,i,hi⟩
  by_cases e : y = F.full
  · subst y; exact lt_irrefl _ hi
  obtain ⟨j,hj⟩ := Function.ne_iff.mp e
  have hm : j ∉ F.backers y := fun hm => hj ((F.member ..).mp hm)
  have hc : ((F.backers y).card : ℤ) < N := by
    exact Int.ofNat_lt.mpr (by simpa using Finset.card_lt_univ_of_notMem hm)
  have hn : ∀ k, y k ≠ 0 := by
    intro k hk
    have hl := hle k
    rw [F.at_full, F.utility, if_pos hk] at hl
    have := mul_lt_mul_of_pos_right hc (F.positive k)
    omega
  rw [F.at_full, F.utility, F.count_empty hn, if_neg (hn i)] at hi
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero] at hi
  exact (sub_nonneg.mpr (h i)).not_gt hi

/-- No potential issuer benefits from another player's withholding when the
alternative is contributing. This rules out even off-equilibrium exposure. -/
private theorem safe (S : Group N) (hn : S ≠ ∅) (a : F.game.Play) :
    Safe F.game F.full S (fill F.game S a F.withdraw) := by
  let y := fill F.game S a F.withdraw
  intro i hi r c h
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  have hne : j ≠ i := by rintro rfl; contradiction
  have hy : y i ≠ 0 := by simp [y, fill, hi, withdraw, show F.game.width = 1 from rfl]
  have sub : F.backers y ⊆ F.backers (Function.update y i r) := by
    intro k hk
    rw [F.member] at hk ⊢
    have hn : k ≠ i := by intro e; exact hy (e ▸ hk)
    exact (Function.update_of_ne hn r y).trans hk
  have hl : ((F.backers y).card : ℤ) ≤ (F.backers (Function.update y i r)).card :=
    Int.ofNat_le.mpr (Finset.card_le_card sub)
  have hg : F.game.u (Function.update y i r) j < F.game.u y j := (h.2.2.2 j hj).1
  rw [F.utility, F.utility, Function.update_of_ne hne] at hg
  have hh := mul_le_mul_of_nonneg_right hl (F.positive j).le
  omega

theorem secure (h : F.feasible) : Secure F.game (fun _ => True) (fun _ => True) F.full := by
  intro S hn
  refine ⟨F.withdraw, fun a => ⟨?_, fun _ => F.safe S hn a⟩⟩
  let y := fill F.game S a F.withdraw
  intro _ hg
  have hnone : ∀ i, y i ≠ 0 := by
    intro i hi
    by_cases hs : i ∈ S
    · exact (F.contributed hi).not_gt (hg i hs)
    · simp [y, fill, hs, withdraw, show F.game.width = 1 from rfl] at hi
  obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  have hgt : F.game.u F.full i < F.game.u y i := hg i hi
  rw [F.at_full, F.utility, F.count_empty hnone, if_neg (hnone i)] at hgt
  simp only [Finset.card_empty, Nat.cast_zero, zero_mul, sub_zero] at hgt
  exact (sub_nonneg.mpr (h i)).not_gt hgt

/-- Sharp, heterogeneous participation threshold. An agent whose full return
is negative can unconditionally withdraw, whatever other programs do. -/
theorem full_iff (O : ReflectiveOracle) :
    (∃ σ : ProgramProfile F.game O, outcome σ = F.full ∧ ParetoEfficient F.game σ ∧
      ReflectivelyStable F.game O σ ∧ JointResistance F.game σ ∧ ExposureFree F.game σ) ↔
    ∀ i, F.cost i ≤ N * F.benefit i := by
  constructor
  · rintro ⟨σ,he,_,hr,hc,_⟩ i
    have hs := (attainable_iff O (fun _ => True) (fun _ => False) F.full).mp
      ⟨σ,he,(resists_iff σ).mpr ⟨hr,hc⟩,fun _ _ hh => hh.elim⟩
    obtain ⟨b,hb⟩ := hs {i} (Finset.singleton_ne_empty _)
    let y := fill F.game {i} F.withdraw b
    have hle : F.game.u y i ≤ F.game.u F.full i := by
      apply le_of_not_gt
      intro hg
      apply (hb F.withdraw).1 trivial
      intro j hj
      rwa [Finset.mem_singleton.mp hj]
    have hn : y i ≠ 0 := by simp [y, fill, withdraw, show F.game.width = 1 from rfl]
    rw [F.utility, if_neg hn, sub_zero, F.at_full] at hle
    have hnon := mul_nonneg (Int.natCast_nonneg (F.backers y).card) (F.positive i).le
    exact sub_nonneg.mp (hnon.trans hle)
  · intro h
    obtain ⟨σ,he,hr,hi⟩ := (attainable_iff O _ _ _).mpr (F.secure h)
    obtain ⟨h1,h2⟩ := (resists_iff σ).mp hr
    exact ⟨σ,he,(efficient_iff _ σ).mpr (he.symm ▸ F.efficient h),h1,h2,hi⟩

end Fund
end MultiAgent
