import Sequential.Protocol

/-!
# Linear measurements along one path

At each tolerance every adaptive plan has a fixed query schedule and a
block-linear observation of the assigned widths. A single transcript works
throughout the observation kernel. No regularity in the history is required.
-/

noncomputable section
open ConvexReports ConvexReports.Domain Set Module
open scoped Classical
namespace Sequential

abbrev Ball (V : Type) [Norm V] := {x : V // ‖x‖ ≤ 1}

def origin (V : Type) [NormedAddCommGroup V] : Ball V := ⟨0,by simp⟩

structure Survey (V Q Y : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Y] where
  base : Q → Vector Y
  gain : Q → V →ₗ[ℝ] Vector Y
  positive : ∀ q y, 0 < base q y
  allowed : ∀ q (x : Ball V) y, 0 ≤ (base q + gain q x.val) y
  mass : ∀ q, 0 < ∑ y, base q y
  fixed : ∀ q (x : Ball V), ∑ y, (base q + gain q x.val) y = ∑ y, base q y

variable {Q Y V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Y]
    {s : Slot Q} {ss : List (Slot Q)}

namespace Survey

variable (S : Survey V Q Y)

def law (q : Q) (x : Ball V) := S.base q + S.gain q x.val

@[simp] theorem at_origin (q : Q) : S.law q (origin V) = S.base q := by simp [law,origin]

theorem cap (q : Q) (x : Ball V) (y : Y) : S.law q x y ≤ 2 * S.base q y := by
  have h := S.allowed q ⟨-x.val,by simpa using x.property⟩ y
  simp only [law,Pi.add_apply,map_neg,Pi.neg_apply] at *
  linarith

end Survey

/-- Bundle blocks without assigning significance to their coordinate basis. -/
def join (n m : ℕ) : (Coord n × Coord m) ≃ₗ[ℝ] Coord (n+m) :=
  LinearEquiv.ofFinrankEq _ _ (by rw [finrank_prod,dim_coord,dim_coord,dim_coord])

def pack {n m : ℕ} (L : V →ₗ[ℝ] Coord n) (R : V →ₗ[ℝ] Coord m) :=
  (join n m).toLinearMap.comp (L.prod R)

@[simp] theorem pack_zero {n m : ℕ} (L : V →ₗ[ℝ] Coord n) (R : V →ₗ[ℝ] Coord m) (x : V) :
    pack L R x = 0 ↔ L x = 0 ∧ R x = 0 := by
  simp [pack,Prod.mk_eq_zero]

variable {S : Survey V Q Y}

/-- One allowed experiment per slot, followed by a linear compression. -/
inductive Reads (S : Survey V Q Y) : (ss : List (Slot Q)) → (V →ₗ[ℝ] Coord (total ss)) → Prop
  | nil : Reads S [] 0
  | step {s : Slot Q} {ss : List (Slot Q)} {q : Q} (hq : q ∈ s.menu)
      (B : Vector Y →ₗ[ℝ] Coord s.width) {F : V →ₗ[ℝ] Coord (total ss)} (tail : Reads S ss F) :
      Reads S (s::ss) (pack (B.comp (S.gain q)) F)

/-- Any positive tolerance transfers through a common affine support. Zero
works for every true minimum at the center. -/
theorem Test.section (t : Test S.law s) :
    ∃ B : Vector Y →ₗ[ℝ] Coord s.width,
      (∀ δ : ℝ, 0 < δ → ∃ u, ∀ x : Ball V, B (S.gain t.query x.val) = 0 → t.near x δ u) ∧
      (∀ u, t.near (origin V) 0 u →
        ∀ x : Ball V, B (S.gain t.query x.val) = 0 → t.near x 0 u) := by
  let q := t.query
  have hb : FiniteRisk (within t.domain t.loss) (S.base q) := by
    simpa [q] using t.bounded (origin V)
  obtain ⟨D,hD,hz,hc⟩ := Domain.support t.convex (S.positive q) hb
  let F : Flat (Subtype.val : t.domain → Coord s.width) (within t.domain t.loss) (S.base q) :=
    ⟨D,hD,hz,hc⟩
  let e : Dual ℝ (Coord s.width) ≃ₗ[ℝ] Coord s.width :=
    LinearEquiv.ofFinrankEq _ _ Subspace.dual_finrank_eq
  have balanced (x : Ball V) (hx : e (F.plane.price (S.gain q x.val)) = 0) :
      F.plane.price (S.law q x) = 0 := by
    rw [Survey.law,map_add,F.balance,zero_add]
    exact e.injective (hx.trans e.map_zero.symm)
  have transfer (δ : ℝ) (u : t.domain)
      (hu : risk (within t.domain t.loss) (S.base q) u ≤ F.plane.value (S.base q) + δ/2)
      (x : Ball V) (hx : e (F.plane.price (S.gain q x.val)) = 0) : t.near x δ u := by
    intro v
    have hl := F.lower (q := S.law q x) (S.allowed q x) (balanced x hx) v
    have hh := F.compare (S.cap q x) (balanced x hx) F.balance u
    change risk (within t.domain t.loss) (S.law q x) u ≤
      risk (within t.domain t.loss) (S.law q x) v + δ
    linarith
  refine ⟨e.toLinearMap.comp F.plane.price,fun δ hd => ?_,fun u hu => ?_⟩
  · obtain ⟨u,hu⟩ := F.contact _ (half_pos hd)
    exact ⟨u,transfer δ u hu.le⟩
  · refine transfer 0 u ?_
    have best (v : t.domain) : risk (within t.domain t.loss) (S.base q) u ≤
        risk (within t.domain t.loss) (S.base q) v := by
      have hv := hu v
      rw [S.at_origin,add_zero] at hv
      exact hv
    simp only [zero_div,add_zero]
    by_contra! hlt
    obtain ⟨v,hv⟩ := F.contact _ (sub_pos.mpr hlt)
    linarith [best v]

/-- A deterministic path through a potentially continuum-branching tree. -/
theorem Plan.path (p : Plan S.law A ss) {δ : ℝ}
    (h : 0 < δ ∨ (δ = 0 ∧ p.attainedOnPath (origin V))) :
    ∃ F, Reads S ss F ∧ ∃ a, ∀ x : Ball V, F x.val = 0 → p.reaches x δ a := by
  induction p with
  | done a => exact ⟨_,.nil,a,fun _ _ => rfl⟩
  | @ask s ss t k ih =>
    obtain ⟨B,hpos,hzero⟩ := t.section
    have step : ∃ u, (∀ x : Ball V, B (S.gain t.query x.val) = 0 → t.near x δ u) ∧
        (0 < δ ∨ (δ = 0 ∧ (k u).attainedOnPath (origin V))) := by
      rcases h with hd | ⟨rfl,u,hu,hk⟩
      · obtain ⟨u,hu⟩ := hpos δ hd
        exact ⟨u,hu,.inl hd⟩
      · exact ⟨u,hzero u hu,.inr ⟨rfl,hk⟩⟩
    obtain ⟨u,hu,h'⟩ := step
    obtain ⟨F,hF,a,ha⟩ := ih u h'
    refine ⟨_,.step t.available B hF,a,fun x hx => ?_⟩
    obtain ⟨hl,hr⟩ := (pack_zero _ _ _).mp hx
    exact ⟨u,hu x hl,ha x hr⟩

abbrev Scores (V A : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] := A → V →ₗ[ℝ] ℝ

def target (W : Scores V A) (x : Ball V) := Rewards.optimal W x.val

def Plan.uniform (p : Plan S.law A ss) (W : Scores V A) :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ (x : Ball V) a, p.reaches x δ a →
    ∀ b, W b x.val ≤ W a x.val + ε

/-- A fixed readout whose exact fibers preserve all value differences. -/
def Resolves (S : Survey V Q Y) (ss : List (Slot Q)) (W : Scores V A) :=
  ∃ F, Reads S ss F ∧ ∀ x, F x = 0 → Rewards.tied W x

/-- A limit of fixed readouts. At each precision the entire schedule may change. -/
def Approaches (S : Survey V Q Y) (ss : List (Slot Q)) (W : Scores V A) :=
  ∀ ε : ℝ, 0 < ε → ∃ F, Reads S ss F ∧ ∀ x : Ball V, F x.val = 0 →
    ∀ i j, W i x.val ≤ W j x.val + ε

variable {W : Scores V A}

theorem Plan.uniform.calibrates {p : Plan S.law A ss} [Fintype A]
    (h : p.uniform W) : p.calibrates (target W) := by
  intro x
  let B := {ij : A × A // W ij.1 x.val < W ij.2 x.val}
  let gap (b : B) := W b.val.2 x.val - W b.val.1 x.val
  obtain ⟨ε,hε,he⟩ := (finite_range gap).isCompact.exists_forall_le'
    continuous_id.continuousOn (a := (0 : ℝ)) (by rintro _ ⟨b,rfl⟩; exact sub_pos.mpr b.property)
  obtain ⟨δ,hd,hu⟩ := h _ (half_pos hε)
  refine ⟨δ,hd,fun a ha b => le_of_not_gt fun hn => ?_⟩
  have hs : ε ≤ W b x.val - W a x.val := he _ (mem_range_self (⟨(a,b),hn⟩ : B))
  linarith [hu x a ha b]

theorem Plan.uniform.approaches {p : Plan S.law A ss} (h : p.uniform W) : Approaches S ss W := by
  intro ε hε
  obtain ⟨δ,hd,hc⟩ := h _ (half_pos hε)
  obtain ⟨F,hF,a,ha⟩ := p.path (.inl hd)
  refine ⟨F,hF,fun x hx i j => ?_⟩
  have hl := hc x a (ha x hx) i
  have hr := hc ⟨-x.val,by simpa using x.property⟩ a (ha _ (by simp [hx])) j
  simp only [map_neg] at hr
  linarith

/-- Pointwise path calibration suffices when a zero-tolerance path exists at the center. -/
theorem Plan.resolves_of_attained (p : Plan S.law A ss) (ht : p.attainedOnPath (origin V))
    (h : ∀ x a, p.reaches x 0 a → a ∈ target W x) : Resolves S ss W := by
  obtain ⟨F,hF,a,ha⟩ := p.path (.inr ⟨rfl,ht⟩)
  refine ⟨F,hF,fun x hx i j => ?_⟩
  have aux (y : Ball V) (hy : F y.val = 0) (b : A) : W b y.val = W a y.val := by
    have hl := h y a (ha y hy) b
    have hr := h ⟨-y.val,by simpa using y.property⟩ a (ha _ (by simp [hy])) b
    simp only [map_neg,neg_le_neg_iff] at hr
    exact le_antisymm hl hr
  by_cases he : x = 0
  · simp [he]
  have ht' : 0 < ‖x‖ := norm_pos_iff.mpr he
  let y : Ball V := ⟨‖x‖⁻¹ • x,by simp [norm_smul,inv_mul_cancel₀ ht'.ne']⟩
  have hy : F y.val = 0 := by simp [y,hx]
  have h' := (aux y hy i).trans (aux y hy j).symm
  simp only [y,map_smul,smul_eq_mul] at h'
  exact mul_left_cancel₀ (inv_ne_zero ht'.ne') h'

theorem Plan.calibrates.resolves {p : Plan S.law A ss} (hc : p.calibrates (target W))
    (ht : p.attainedOnPath (origin V)) : Resolves S ss W := by
  refine p.resolves_of_attained ht fun x a ha => ?_
  obtain ⟨δ,hd,h⟩ := hc x
  exact h a (p.reaches_mono hd.le ha)

end Sequential
