import Universal.Sites

/-! # Descriptive boundary data
On a compact interval, Fσ is the same as σ-compact. Two Fσ sides of a partition
produce a sequence of closed, monochrome pieces. Assign increasing levels to
the pieces and leave room on each level for a strictly convex price curve.
-/
noncomputable section
open Set Filter Topology TopologicalSpace
open scoped Classical
namespace Universal.Cylinder
open Sites

abbrev I := UnitSeg

def zero : I := ⟨0, le_rfl, zero_le_one⟩
def one : I := ⟨1, zero_le_one, le_rfl⟩
def half : I := ⟨1/2, by constructor <;> norm_num⟩

theorem square (x : I) : x.val^2 ≤ 1 := pow_le_one₀ x.property.1 x.property.2

theorem open_sigma {K : Set I} (h : IsClosed K) : IsSigmaCompact Kᶜ := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · rw [compl_empty]; exact isCompact_univ.isSigmaCompact
  let F (n : ℕ) := {x : I | 1 / ((n:ℝ)+1) ≤ Metric.infDist x K}
  refine ⟨F,fun _ => (isClosed_le continuous_const (Metric.continuous_infDist_pt K)).isCompact,?_⟩
  ext x
  rw [mem_iUnion,mem_compl_iff,h.notMem_iff_infDist_pos hn]
  exact ⟨fun ⟨n,hn⟩ => lt_of_lt_of_le (by positivity : 0 < 1 / ((n:ℝ)+1)) hn,
    fun h => (exists_nat_one_div_lt h).imp fun _ ht => ht.le⟩

/-- The same dense sequence gives examples of both types of failure. -/
def dust := range (denseSeq I)

theorem dust_sigma : IsSigmaCompact dust := by
  refine ⟨fun n => {denseSeq I n}, fun _ => isCompact_singleton, ?_⟩
  ext x
  simp [dust,eq_comm]

theorem dust_compl : ¬ IsSigmaCompact dustᶜ := by
  rintro ⟨K,hK,he⟩
  let M : ℕ ⊕ ℕ → Set I := Sum.elim (fun n => {denseSeq I n}) K
  have hc : ∀ n, IsClosed (M n) := by
    rintro (n | n)
    · exact isClosed_singleton
    · exact (hK n).isClosed
  have hu : ⋃ n, M n = univ := by
    apply eq_univ_of_forall
    intro x
    by_cases hx : x ∈ dust
    · obtain ⟨n,rfl⟩ := hx
      exact mem_iUnion.mpr ⟨.inl n,rfl⟩
    · have hx' : x ∈ ⋃ n, K n := he.symm ▸ (show x ∈ dustᶜ from hx)
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
      exact mem_iUnion.mpr ⟨.inr n,hn⟩
  obtain ⟨n,hn⟩ := nonempty_interior_of_iUnion_of_closed hc hu
  cases n with
  | inl n =>
    change (interior {denseSeq I n}).Nonempty at hn
    rw [interior_singleton] at hn
    exact not_nonempty_empty hn
  | inr n =>
    obtain ⟨j,hj⟩ := (denseRange_denseSeq I).exists_mem_open isOpen_interior hn
    have ht : denseSeq I j ∈ ⋃ n, K n := mem_iUnion.mpr ⟨n,interior_subset hj⟩
    rw [he] at ht
    exact ht (mem_range_self j)

structure Layers (S : Set I) where
  K : ℕ → Set I
  closed : ∀ n, IsClosed (K n)
  covers : ∀ x, ∃ n, x ∈ K n
  mono : ∀ n, ∀ x ∈ K n, ∀ u ∈ K n, x ∈ S ↔ u ∈ S

namespace Layers
variable {S : Set I}

theorem exists_of_sigma (h : IsSigmaCompact S) (hc : IsSigmaCompact Sᶜ) : Nonempty (Layers S) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hb,hB⟩ := hc
  let K (n : ℕ) := if (Nat.unpair n).1 = 0 then A (Nat.unpair n).2 else B (Nat.unpair n).2
  refine ⟨K,?_,?_,?_⟩
  · intro n; unfold K; split; exact (ha _).isClosed; exact (hb _).isClosed
  · intro x
    by_cases hx : x ∈ S
    · rw [← hA] at hx
      obtain ⟨n,hn⟩ := mem_iUnion.mp hx
      exact ⟨Nat.pair 0 n, by simpa [K] using hn⟩
    · have hn : x ∈ ⋃ n, B n := hB.symm ▸ (show x ∈ Sᶜ from hx)
      obtain ⟨n,hn⟩ := mem_iUnion.mp hn
      exact ⟨Nat.pair 1 n, by simpa [K] using hn⟩
  · intro n
    unfold K
    split
    · exact fun _ hx _ hu => iff_of_true (((subset_iUnion A _).trans hA.le) hx)
        (((subset_iUnion A _).trans hA.le) hu)
    · exact fun _ hx _ hu => iff_of_false (((subset_iUnion B _).trans hB.le) hx)
        (((subset_iUnion B _).trans hB.le) hu)

variable (L : Layers S)

def rank (x : I) := Nat.find (L.covers x)

theorem at_rank (x : I) : x ∈ L.K (L.rank x) := Nat.find_spec (L.covers x)

theorem same {u x : I} (h : L.rank x = L.rank u) : x ∈ S ↔ u ∈ S :=
  L.mono _ x (L.at_rank x) u (by rw [h]; exact L.at_rank u)

/-- Every point can suppress all earlier strata by one finite normal coefficient. -/
theorem suppress (u : I) : ∃ r : ℝ, 0 ≤ r ∧ ∀ x : I, L.rank x < L.rank u →
    1 ≤ r * (x.val-u.val)^2 := by
  let C := ⋃ n ∈ Finset.range (L.rank u), L.K n
  have hc : IsCompact C := (isClosed_biUnion_finset fun i _ => L.closed i).isCompact
  have pos : ∀ x ∈ C, 0 < (x.val-u.val)^2 := by
    intro x hx
    apply sq_pos_of_ne_zero
    intro he
    have e : x = u := Subtype.ext (sub_eq_zero.mp he)
    subst x
    obtain ⟨n,hn,hu⟩ := mem_iUnion₂.mp hx
    exact (Finset.mem_range.mp hn).not_ge (Nat.find_min' (L.covers u) hu)
  obtain ⟨d,hd,h⟩ := hc.exists_forall_le' (by fun_prop) pos
  refine ⟨d⁻¹,(inv_pos.mpr hd).le,fun x hx => ?_⟩
  have hx' : x ∈ C := mem_iUnion₂.mpr ⟨L.rank x,Finset.mem_range.mpr hx,L.at_rank x⟩
  simpa only [inv_mul_cancel₀ hd.ne'] using mul_le_mul_of_nonneg_left (h x hx') (inv_pos.mpr hd).le

def low (x : I) := 1 - dy (L.rank x)
def scale (x : I) := if x ∈ S then dy (L.rank x) / 4 else 0
def target (x y : I) := L.low x + L.scale x * y.val^2

theorem scale_bounds (x : I) : 0 ≤ L.scale x ∧ L.scale x ≤ dy (L.rank x) / 4 := by
  have := dy_pos (L.rank x)
  unfold scale; split <;> constructor <;> linarith

theorem scale_pos {x : I} (hx : x ∈ S) : 0 < L.scale x := by
  rw [scale,if_pos hx]
  exact div_pos (dy_pos _) (by norm_num)

theorem target_low (x y : I) : L.low x ≤ L.target x y :=
  le_add_of_nonneg_right (mul_nonneg (L.scale_bounds x).1 (sq_nonneg _))

theorem target_high (x y : I) : L.target x y ≤ L.low x + dy (L.rank x) / 4 :=
  add_le_add_right ((mul_le_of_le_one_right (L.scale_bounds x).1 (square y)).trans
    (L.scale_bounds x).2) _

theorem target_nonneg (x y : I) : 0 ≤ L.target x y :=
  (sub_nonneg.mpr (dy_le _)).trans (L.target_low x y)

theorem target_le (x y : I) : L.target x y ≤ 1 := by
  refine (L.target_high x y).trans ?_
  unfold low
  linarith [dy_pos (L.rank x)]

theorem ordered {u x : I} (h : L.rank u ≤ L.rank x) (y : I) : L.target u y ≤ L.target x y := by
  rcases h.eq_or_lt with he | hl
  · simp only [target,low,scale,he,L.same he]
    exact le_rfl
  · have he : dy (L.rank x) ≤ dy (L.rank u+1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.succ_le_iff.mpr hl)
    rw [dy_step] at he
    refine (L.target_high u y).trans (le_trans ?_ (L.target_low x y))
    unfold low
    linarith [dy_pos (L.rank u)]

end Layers
end Universal.Cylinder
