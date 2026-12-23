import TargetReports.Preferences

/-! # One policy, one ranking, or best of N at deployment

All decisions use one report. A slate is supplied after learning. The lower
bound holds for arbitrary links, whether they use a ranking or an unrelated
choice rule for each slate. Non-identification rules out all dimensions. -/

noncomputable section
open Set Module Filter Topology
open scoped Classical
namespace ConvexReports.Targets.Comparison

variable {B X V T K A Y I E : Type*} [Fintype B] [Fintype X] [Nonempty X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [Fintype K] [Nonempty K] [Fintype T]
  (M : Design B V)

/-- Incompatible decision fibers over identical observations are impossible
for either criterion, even for a nonconvex loss and an arbitrary report set. -/
theorem conflict [Fintype Y] {P : I → Vector Y} {G : I → Set A} {i j : I}
    (h : P i = P j) (hd : Disjoint (G i) (G j)) (L : Loss Y E) (ψ : E → A) :
    ¬ (Indirect P G L ψ ∨ Calibrated P G L ψ) := by
  intro hh
  obtain ⟨u,v,ε,hε,ha⟩ := Sphere.split hh i j i (by rw [h]; ext; simp; ring) hd
  rw [h] at ha
  linarith [ha u,ha v]

omit [FiniteDimensional ℝ V] in
theorem Design.impossible {M : Design B V} (hi : ¬ M.identifies) {G : V → Set A}
    (hd : ∀ x, x ≠ 0 → Disjoint (G x) (G (-x))) (L : Loss (B × Bool) E) (ψ : E → A) :
    ¬ (Indirect M.law G L ψ ∨ Calibrated M.law G L ψ) := by
  unfold Design.identifies at hi
  push Not at hi
  obtain ⟨x,z,h,hne⟩ := hi
  have he : M.law (x-z) = M.law (-(x-z)) := by
    ext ⟨b,q⟩; simp [Design.law,h]
  exact conflict he (hd _ (sub_ne_zero.mpr hne)) L ψ

/-- Finite action policies after observing the report, one menu per deployment context. -/
def decisions (R : T → K → V →ₗ[ℝ] ℝ) (x : V) : Set (T → K) :=
  {a | ∀ t, a t ∈ Rewards.optimal (R t) x}

def resolves (R : T → K → V →ₗ[ℝ] ℝ) := ∀ x, (∀ t, Rewards.tied (R t) x) → x = 0

omit [FiniteDimensional ℝ V] [Fintype K] [Nonempty K] [Fintype T] in
theorem disagree {R : T → K → V →ₗ[ℝ] ℝ} (hr : resolves R) (x : V) (hx : x ≠ 0) :
    Disjoint (decisions R x) (decisions R (-x)) := by
  refine disjoint_left.mpr fun a ha hb => hx (hr x fun t i j => ?_)
  have h (i) : R t i x = R t (a t) x := by
    have hneg := hb t i
    simp only [map_neg,neg_le_neg_iff] at hneg
    exact le_antisymm (ha t i) hneg
  exact (h i).trans (h j).symm

theorem menus (hi : M.identifies) (R : T → K → V →ₗ[ℝ] ℝ) (hr : resolves R) :
    Exact M.law (decisions R) (finrank ℝ V) := by
  choose f hf using fun t => choose_winner (fun z k => R t k z)
    (fun k => (R t k).continuous_of_finiteDimensional)
  exact M.exact hi (fun z t => f t z) (fun x => eventually_all.mpr fun t => hf t x) (disagree hr)

variable (r : X → V →ₗ[ℝ] ℝ)

/-- The features span reward differences: every nonzero parameter gives a strict pair. -/
def informative (r : X → V →ₗ[ℝ] ℝ) := ∀ x, Rewards.tied r x → x = 0

theorem policy (hi : M.identifies) (hr : informative r) :
    Exact M.law (Rewards.optimal r) (finrank ℝ V) := by
  obtain ⟨ψ,hψ⟩ := choose_winner (fun z k => r k z) (fun k => (r k).continuous_of_finiteDimensional)
  refine M.exact hi ψ hψ fun x hx => ?_
  have ht : Rewards.tied r 0 := fun i j => by simp
  simpa using Rewards.opposite ht (mt (hr x) hx) zero_lt_one zero_lt_one

/-- A general utility feature model, including nonlinear comparison probabilities.
Menus can repeat items, as in iid deployment sampling with full support. -/
def slate (r : X → V →ₗ[ℝ] ℝ) (t : K → X) (k : K) := r (t k)

omit [FiniteDimensional ℝ V] [Fintype K] [Nonempty K] [Fintype X] [Nonempty X] in
theorem resolves_slate [Nontrivial K] (hr : informative r) : resolves (slate (K := K) r) := by
  obtain ⟨i,j,hne⟩ := exists_pair_ne K
  intro x h
  refine hr x fun a b => ?_
  simpa [slate,hne.symm] using h (fun k => if k=i then a else b) i j

omit [Nonempty X] in
/-- One choice rule for all lists of length N. At N=2 this is a pairwise ranking. -/
theorem bestOf {N : ℕ} (hn : 2 ≤ N) (hi : M.identifies) (hr : informative r) :
    Exact M.law (decisions (slate (K := Fin N) r)) (finrank ℝ V) := by
  let _ : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  exact menus M hi _ (resolves_slate r hr)

omit [Nonempty X] in
theorem ranking (hi : M.identifies) (hr : informative r) :
    Exact M.law (decisions (slate (K := Bool) r)) (finrank ℝ V) :=
  menus M hi _ (resolves_slate r hr)

omit [Fintype X] [Nonempty X] [FiniteDimensional ℝ V] in
theorem singleton : Exact M.law (decisions (slate (K := Fin 1) r)) 0 := by
  refine ⟨zero (fun _ => 0) (fun x t k => ?_),fun _ _ => Nat.zero_le _⟩
  rw [Subsingleton.elim k 0]

/-- Center the item rewards to remove precisely one prompt baseline. -/
abbrev Centered (X : Type*) [Fintype X] := (Bands.total X).ker

def item (i : X) : Centered X →ₗ[ℝ] ℝ := (LinearMap.proj i).comp (Bands.total X).ker.subtype

theorem full : informative (item (X := X)) := by
  intro x h
  let a := Classical.arbitrary X
  have he (i : X) : x.val i = x.val a := h i a
  have hz := (Bands.total_apply _).symm.trans x.property
  simp_rw [he,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hz
  have h₀ := (mul_eq_zero.mp hz).resolve_left (by positivity)
  exact Subtype.ext (funext fun i => (he i).trans h₀)

variable (l u : B → X) (w : Vector B) (hw : ∀ b, 0 < w b) (g : B → Curve)

def graph : Design B (Centered X) := ⟨fun b => item (l b) - item (u b),w,hw,g⟩

/-- A real function constant on each comparison edge is constant globally. -/
def connected (l u : B → X) := ∀ f : X → ℝ, (∀ b, f (l b) = f (u b)) → ∀ i j, f i = f j

omit [Fintype B] in
theorem identifies_iff : (graph l u w hw g).identifies ↔ connected l u := by
  constructor
  · intro hi f h i j
    let a := (∑ k, f k) / Fintype.card X
    have ht : ∑ k, (f k - a) = 0 := by
      rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        mul_div_cancel₀ _ (by positivity : (Fintype.card X:ℝ) ≠ 0),sub_self]
    let x : Centered X := ⟨fun k => f k - a,(Bands.total_apply _).trans ht⟩
    have hx : x = 0 := hi x 0 (fun b => by simp [graph,item,x,h])
    have he (i) : f i = a := sub_eq_zero.mp (congrArg (fun z : Centered X => z.val i) hx)
    exact (he i).trans (he j).symm
  intro hc x z h
  refine sub_eq_zero.mp (full (x-z) (hc (x.val-z.val) (fun b => ?_)))
  have he := h b
  change x.val (l b)-x.val (u b)=z.val (l b)-z.val (u b) at he
  simp only [Pi.sub_apply]; linarith

theorem graph_policy (hc : connected l u) :
    Exact (graph l u w hw g).law (Rewards.optimal item) (Fintype.card X-1) := by
  rw [← Bands.dim (Y := X)]
  exact policy _ item ((identifies_iff _ _ _ _ _).mpr hc) full

theorem graph_ranking (hc : connected l u) :
    Exact (graph l u w hw g).law (decisions (slate (K := Bool) item)) (Fintype.card X-1) := by
  rw [← Bands.dim (Y := X)]
  exact ranking _ item ((identifies_iff _ _ _ _ _).mpr hc) full

theorem graph_bestOf {N : ℕ} (hn : 2 ≤ N) (hc : connected l u) :
    Exact (graph l u w hw g).law (decisions (slate (K := Fin N) item)) (Fintype.card X-1) := by
  rw [← Bands.dim (Y := X)]
  exact bestOf _ item hn ((identifies_iff _ _ _ _ _).mpr hc) full

theorem disconnected {N : ℕ} (hn : 2 ≤ N) (hc : ¬ connected l u)
    (L : Loss (B × Bool) E) (ψ : E → (Fin N → X) → Fin N) :
    ¬ (Indirect (graph l u w hw g).law (decisions (slate item)) L ψ ∨
      Calibrated (graph l u w hw g).law (decisions (slate item)) L ψ) := by
  let _ : Nontrivial (Fin N) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa)
  exact Design.impossible (mt (identifies_iff _ _ _ _ _).mp hc) (disagree (resolves_slate _ full)) L ψ

end ConvexReports.Targets.Comparison
