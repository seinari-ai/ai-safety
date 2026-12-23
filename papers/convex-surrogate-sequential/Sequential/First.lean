import Sequential.Feedback

/-!
# The first observation is fixed across precisions

Later questions can depend on a diverging or boundary-approaching sequence
of first reports. The first support at the tied law is fixed before choosing
a precision. At the rank budget this forces every one of its rows into the
span of value differences.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential

variable {V Q Y A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Y]
    {S : Survey V Q Y} {ss : List (Slot Q)} {s : Slot Q} {W : Scores V A}

/-- A limiting transcript with the first observation held fixed. -/
def Locked (S : Survey V Q Y) (ss : List (Slot Q)) (W : Scores V A) {d : ℕ}
    (L : V →ₗ[ℝ] Coord d) :=
  ∀ ε : ℝ, 0 < ε → ∃ G, Reads S ss G ∧ ∀ x : Ball V, L x.val = 0 → G x.val = 0 →
    ∀ i j, W i x.val ≤ W j x.val + ε

theorem Plan.uniform.first {p : Plan S.law A (s::ss)} (hp : p.uniform W) :
    ∃ q ∈ s.menu, ∃ B : Vector Y →ₗ[ℝ] Coord s.width, Locked S ss W (B.comp (S.gain q)) := by
  cases p with
  | ask t k =>
    obtain ⟨B,hpos,_⟩ := t.section
    refine ⟨t.query,t.available,B,fun ε hε => ?_⟩
    obtain ⟨δ,hd,hv⟩ := hp _ (half_pos hε)
    obtain ⟨u,hu⟩ := hpos _ hd
    obtain ⟨G,hG,a,ha⟩ := (k u).path (.inl hd)
    refine ⟨G,hG,fun x hx hg i j => ?_⟩
    have h (x : Ball V) (hl : (B.comp (S.gain t.query)) x.val = 0) (hr : G x.val = 0) :=
      hv x a ⟨u,hu _ hl,ha _ hr⟩
    have hh := h ⟨-x.val,by simpa using x.property⟩ (by rw [map_neg,hx,neg_zero])
      (by simp [hg]) j
    simp only [map_neg] at hh
    linarith [h x hx hg i]

theorem Plan.uniform.drop_zero {p : Plan S.law A (s::ss)} (hp : p.uniform W) (hz : s.width = 0) :
    ∃ k : Plan S.law A ss, k.uniform W := by
  cases p with
  | ask t k =>
    obtain ⟨u,hu⟩ := t.convex.inhabited
    let v : t.domain := ⟨u,hu⟩
    refine ⟨k v,fun ε hε => ?_⟩
    obtain ⟨δ,hd,hv⟩ := hp _ hε
    refine ⟨δ,hd,fun i a ha => hv i a ⟨v,fun w => ?_,ha⟩⟩
    have he : v = w := Subtype.ext (funext fun j => by have := j.isLt; omega)
    rw [he]
    exact le_add_of_nonneg_right hd.le

variable {q : Q} {B : Vector Y →ₗ[ℝ] Coord s.width} [Fintype A] [FiniteDimensional ℝ V]

/-- At the critical total budget the first support kills every common-tie
direction, even when there is no optimal first report at the center. -/
theorem Locked.saturated (a : A) (hq : q ∈ s.menu)
    (h : Locked S ss W (B.comp (S.gain q))) (hd : total (s::ss) ≤ rank W a) :
    ∀ x, Rewards.tied W x → B (S.gain q x) = 0 := by
  let L := B.comp (S.gain q)
  let R : Scores V (A ⊕ Fin s.width) := Sum.elim W (fun i => (LinearMap.proj i).comp L + W a)
  let decode : A ⊕ Fin s.width → A := Sum.elim id (fun _ => a)
  have he (x) (hx : L x = 0) (b) : R b x = W (decode b) x := by
    cases b <;> simp [R,decode,hx]
  have hr : Approaches S (s::ss) R := by
    intro ε hε
    obtain ⟨G,hG,hg⟩ := h ε hε
    refine ⟨_,.step hq B hG,fun x hx i j => ?_⟩
    obtain ⟨hl,ht⟩ := (pack_zero _ _ _).mp hx
    rw [he _ hl,he _ hl]
    exact hg _ hl ht _ _
  have hk : (Rewards.diff R (.inl a)).ker ≤ (Rewards.diff W a).ker := by
    intro x hx
    have ht := (Rewards.zero_iff _ _).mp hx
    exact (Rewards.zero_iff _ _).mpr (fun i j => ht (.inl i) (.inl j))
  have hn : finrank ℝ (Rewards.diff R (.inl a)).range ≤ finrank ℝ (Rewards.diff W a).range :=
    (hr.rank_le _).trans hd
  have hker := Submodule.eq_of_le_of_finrank_le hk (by
    have h₁ := (Rewards.diff R (.inl a)).finrank_range_add_finrank_ker
    have h₂ := (Rewards.diff W a).finrank_range_add_finrank_ker
    omega)
  intro x hx
  have hh : x ∈ (Rewards.diff R (.inl a)).ker := hker.symm ▸
    (show x ∈ (Rewards.diff W a).ker from (Rewards.zero_iff _ _).mpr hx)
  have ht := (Rewards.zero_iff _ _).mp hh
  ext i
  have hl : L x i + W a x = W a x := ht (.inr i) (.inl a)
  exact add_eq_right.mp hl

end Sequential
