import ScalarDesign.Center
import ScalarDesign.Order

/-!
A full-rank tag tie annihilates the marker directions. A weighted mean
can nevertheless use them to change report scale on each far patch.
-/

open Set Module ConvexReports Filter Topology
open scoped Classical
noncomputable section
namespace ScalarDesign.Transfer
open Center

variable {Y I K X A : Type*} [Fintype Y] [Fintype K]
  {P : I → V Y} {Γ : I → Set A} {o : I}

/-- Each marker is tested with arbitrary tag displacements. A far law
adds a source displacement and a linear combination of markers. -/
structure Test (P : I → V Y) (Γ : I → Set A) (o : I) (p : V X) (S : Set (V X))
    (T : V K →ₗ[ℝ] V Y) (U : V X →ₗ[ℝ] V Y) (B : Set (V Y)) : Prop where
  center : ∀ y, 0 < P o y
  pos : ∀ i y, 0 ≤ P i y
  zero : 0 ∈ B
  near : ∀ b ∈ B, ∀ t : V K, t ≠ 0 → ∃ i j : I, ∃ a c : ℝ,
    P i = P o + a • (T t + b) ∧ P j = P o - c • (T t + b) ∧ Disjoint (Γ i) (Γ j)
  far : ∀ q ∈ S, ∃ i : I, ∃ b ∈ Submodule.span ℝ B,
    P i = P o + U (q - p) + b ∧ Disjoint (Γ o) (Γ i)

variable {p : V X} {S : Set (V X)} {T : V K →ₗ[ℝ] V Y} {U : V X →ₗ[ℝ] V Y} {B : Set (V Y)}

/-- This implication requires neither attained minima nor strictly positive far laws. -/
theorem extract (H : Test P Γ o p S T U B) (h : CalibratesVia P Γ (V K)) : Avoids p S K := by
  obtain ⟨L,f,hc,ha⟩ := h
  obtain ⟨D⟩ := flat_exists hc (H.pos o) (ha o).1
  let G := D.plane.price
  have bal : G (P o) = 0 := D.balance
  have pair (i j : I) (hi : G (P i) = 0) (hj : G (P j) = 0) : ¬ Disjoint (Γ i) (Γ j) := by
    obtain ⟨a,hh⟩ := D.compatible (H.pos o) H.pos ha {i,j}
      (fun _ _ y hy => ((H.center y).ne' hy).elim) (by
        change ∀ k ∈ ({i,j} : Finset I), G (P k) = 0
        simp [hi,hj])
    exact fun hd => disjoint_left.mp hd (hh i (by simp)) (hh j (by simp))
  have kill (b) (hb : b ∈ B) (t : V K) (he : G (T t + b) = 0) : t = 0 := by
    by_contra hn
    obtain ⟨i,j,a,c,hi,hj,hd⟩ := H.near b hb t hn
    exact pair i j (by rw [hi,map_add,bal,map_smul,he]; simp)
      (by rw [hj,map_sub,bal,map_smul,he]; simp) hd
  have inj : Function.Injective (G.comp T) := by
    rw [injective_iff_map_eq_zero]
    exact fun t ht => kill 0 H.zero t (by simpa using ht)
  have onto : Function.Surjective (G.comp T) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Subspace.dual_finrank_eq])).mp inj
  have zero : Submodule.span ℝ B ≤ LinearMap.ker G := by
    apply Submodule.span_le.mpr
    intro b hb
    obtain ⟨t,ht⟩ := onto (-G b)
    change G (T t) = -G b at ht
    have hz := kill b hb t (by rw [map_add,ht,neg_add_cancel])
    subst t
    simpa using ht.symm
  let e := (Pi.basisFun ℝ K).toDualEquiv.symm
  refine ⟨e.toLinearMap.comp (G.comp U),fun q hq he => ?_⟩
  obtain ⟨i,b,hb,hi,hd⟩ := H.far q hq
  have hg : G (U q) = G (U p) := e.injective he
  have hz : G b = 0 := zero hb
  exact pair o i bal (by simp [hi,bal,hg,hz]) hd

/-- Pull any calibration for tilted laws back to the original laws. -/
theorem tilt (w : V Y) (hw : ∀ y, 0 < w y) (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (Q : I → V Y) (he : ∀ i y, P i y * w y = m i * Q i y)
    (h : BothVia Q Γ (V K)) : BothVia P Γ (V K) := by
  obtain ⟨L,f,hc,hi,ha⟩ := h
  let R : Loss Y (V K) := fun y u => w y * L y u
  have hr (i u) : risk R (P i) u = m i * risk L (Q i) u := by
    unfold risk R
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ => by rw [← mul_assoc,he, mul_assoc]
  have best (i u) : Best R (P i) u ↔ Best L (Q i) u := by
    simp only [Best,hr,mul_le_mul_iff_right₀ (hm i)]
  have hc' : ConvexLoss R := by
    intro y
    exact (hc y).smul (hw y).le
  refine ⟨R,f,hc',fun i => ?_,fun i => ?_⟩
  · obtain ⟨⟨u,hu⟩,hf⟩ := hi i
    exact ⟨⟨u,(best i u).mpr hu⟩,fun v hv => hf v ((best i v).mp hv)⟩
  obtain ⟨u,hu⟩ := (hi i).1
  obtain ⟨_,v,ε,hε,hv⟩ := ha i
  refine ⟨((best i u).mpr hu).finiteRisk,v,m i * ε,mul_pos (hm i) hε,fun z hz => ?_⟩
  rw [hr,hr,← mul_add]
  exact mul_le_mul_of_nonneg_left (hv z hz) (hm i).le

/-- The decoder needs a correct open neighborhood at each weighted reading. -/
theorem weighted (w : V Y) (hw : ∀ y, 0 < w y) (m : I → ℝ) (hm : ∀ i, 0 < m i)
    (hs : ∀ i, ∑ y, P i y * w y = m i) (a : K → V Y →ₗ[ℝ] ℝ) (f : V K → A)
    (hf : ∀ i, ∀ᶠ u in 𝓝 (fun k => a k (fun y => P i y * w y / m i)), f u ∈ Γ i) :
    BothVia P Γ (V K) := by
  let Q (i : I) (y : Y) := P i y * w y / m i
  refine tilt w hw m hm Q (fun i y => (mul_div_cancel₀ _ (hm i).ne').symm) ?_
  exact linear_upper zero_lt_one (fun i => by
    simp only [Q,div_eq_mul_inv,← Finset.sum_mul,hs,mul_inv_cancel₀ (hm i).ne']) a f hf

/-- A full-domain binary property: outside the two forbidden sets both
answers are allowed. The two acceptable regions are relatively open. -/
def allowed (p : V Y) (S : Set (V Y)) (q : V Y) : Set Bool :=
  {a | (q = p → a = false) ∧ (q ∈ S → a = true)}

def simplex (Y : Type*) [Fintype Y] (m : ℝ) :=
  {q : V Y | (∀ y, 0 ≤ q y) ∧ ∑ y, q y = m}

theorem full {p : V Y} {S : Set (V Y)} {m : ℝ} (hm : 0 < m)
    (hp : ∀ y, 0 < p y) (he : ∑ y, p y = m)
    (hs : S ⊆ simplex Y m) (hc : IsCompact S) :
    CalibratesVia (fun i : simplex Y m => i.val) (fun i => allowed p S i.val) (V K) ↔
      Avoids p S K := by
  constructor
  · rintro ⟨L,f,hL,hf⟩
    apply Center.extract hp (fun q hq => (hs hq).1)
    refine ⟨L,f,hL,fun i => ?_⟩
    have hi : law p S i ∈ simplex Y m := by
      cases i with
      | none => exact ⟨fun y => (hp y).le,he⟩
      | some s => exact hs s.property
    obtain ⟨hb,v,ε,hε,hv⟩ := hf ⟨_,hi⟩
    refine ⟨hb,v,ε,hε,fun u hu => hv u (fun ha => hu ?_)⟩
    cases i with
    | none => exact ha.1 rfl
    | some q => exact ha.2 q.property
  rintro ⟨F,hF⟩
  obtain ⟨δ,hδ,hd⟩ := hc.exists_forall_le'
    (f := fun q => dist (F q) (F p))
    (F.continuous_of_finiteDimensional.dist continuous_const).continuousOn
    (a := (0 : ℝ)) (fun q hq => dist_pos.mpr (hF q hq))
  let f (u : V K) := if dist u (F p) < δ/2 then false else true
  apply BothVia.calibrate
  refine linear_upper hm (fun i => i.property.2) (fun k => (LinearMap.proj k).comp F) f (fun i => ?_)
  apply Metric.eventually_nhds_iff.mpr
  refine ⟨δ/2,by positivity,fun u hu => ?_⟩
  change dist u (F i.val) < δ/2 at hu
  constructor
  · intro h
    rw [h] at hu
    exact if_pos hu
  intro h
  have ht := dist_triangle (F i.val) u (F p)
  rw [dist_comm (F i.val) u] at ht
  exact if_neg (by linarith [hd i.val h] : ¬dist u (F p) < δ/2)

open Faces

/-- From the triangle parity, forbidden edges and the first-hit consequence
of convex fibers, recover a literal order solving all original triples. -/
theorem crossing {J : Type*} [Fintype A] (T : J → Triple A)
    (R hit : A → A → Prop) (time : A → A → ℝ)
    (pair : ∀ x y, x ≠ y → R x y ∨ R y x)
    (same : ∀ j, R (T j).b (T j).x ↔ R (T j).b (T j).z)
    (last : ∀ x, hit x x)
    (before : ∀ x b a, hit x b → R a b → hit x a ∧ time x a < time x b) :
    ∃ r, Orders T r := by
  have strict (x y : A) (h : R x y) : ¬ R y x := by
    intro h'
    obtain ⟨hh,ht⟩ := before y y x (last y) h
    exact ht.not_ge (before y x y hh h').2.le
  have irrefl (x : A) : ¬ R x x := fun h => strict x x h h
  have trans (a b c : A) (hab : R a b) (hbc : R b c) : R a c := by
    have hac : a ≠ c := by rintro rfl; exact strict a b hab hbc
    refine (pair a c hac).resolve_right (fun hca => ?_)
    obtain ⟨hb,tb⟩ := before c c b (last c) hbc
    obtain ⟨ha,ta⟩ := before c b a hb hab
    exact (ta.trans tb).not_ge (before c a c ha hca).2.le
  let pred (x : A) := Finset.univ.filter (fun y => R y x)
  let r (x : A) : ℝ := (pred x).card
  have lt (x y : A) (h : R x y) : r x < r y := by
    have sub : pred x ⊂ pred y := by
      refine ⟨fun z hz => ?_,fun hh => ?_⟩
      · simp only [pred,Finset.mem_filter,Finset.mem_univ,true_and] at hz ⊢
        exact trans z x y hz h
      · have hx := hh (show x ∈ pred y by simp [pred,h])
        exact irrefl x (Finset.mem_filter.mp hx).2
    exact Nat.cast_lt.mpr (Finset.card_lt_card sub)
  have cmp (x y : A) (h : x ≠ y) : r x < r y ↔ ¬ R y x := by
    exact ⟨fun hl hr => hl.not_ge (lt y x hr).le,fun hn => lt x y ((pair x y h).resolve_right hn)⟩
  refine ⟨r,fun x y he => by
    by_contra hn
    rcases pair x y hn with h|h
    · exact (lt x y h).ne he
    · exact (lt y x h).ne he.symm,fun j => ?_⟩
  rw [cmp _ _ (T j).xb,cmp _ _ (T j).zb,same j]

end ScalarDesign.Transfer
