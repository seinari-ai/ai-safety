import Universal.Basics

/-! # Extending a compact system of tests
Keep the closed convex hull of each joint label. Give all other points fresh labels.
The proof uses a finite sum of weak scores and two additional competing planes.
Neither continuity of the report choices nor continuity of a Bayes risk is assumed.
-/
noncomputable section
open Set Filter Topology
open scoped Classical
namespace Universal

variable {E M T : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The rows need unique optima on the compact test set, and attained maxima on the domain. -/
structure Menus (D S : Set E) (M T : Type*) where
  compact : IsCompact S
  sub : S ⊆ D
  row : M → T → Row E
  opt : E → M → T
  wins : ∀ x ∈ D, ∀ m r, row m r x ≤ row m (opt x m) x
  strict : ∀ x ∈ S, ∀ m r, opt x m ≠ r → row m r x < row m (opt x m) x

namespace Menus

variable {D S : Set E} (W : Menus D S M T)

def fiber (b : M → T) : Set E := {s | s ∈ S ∧ W.opt s = b}

def hull (b : M → T) := closure (convexHull ℝ (W.fiber b))

def label (x : E) : (M → T) ⊕ E := if x ∈ W.hull (W.opt x) then .inl (W.opt x) else .inr x

def decode : ((M → T) ⊕ E) → M → T := Sum.elim id W.opt

@[simp] theorem decode_label (x : E) : W.decode (W.label x) = W.opt x := by
  unfold label
  split <;> rfl

theorem label_on {x : E} (hx : x ∈ S) : W.label x = .inl (W.opt x) := by
  exact if_pos (subset_closure (subset_convexHull ℝ (W.fiber (W.opt x)) ⟨hx,rfl⟩))

variable [FiniteDimensional ℝ E]

theorem fiber_compact (b : M → T) : IsCompact (W.fiber b) := by
  have h : W.fiber b = S ∩ ⋂ m, ⋂ r, {s | W.row m r s ≤ W.row m (b m) s} := by
    ext s
    simp only [fiber, mem_ofPred_eq, mem_inter_iff, mem_iInter]
    constructor
    · rintro ⟨hs,rfl⟩
      exact ⟨hs, W.wins s (W.sub hs)⟩
    · rintro ⟨hs,hb⟩
      refine ⟨hs, funext fun m => by_contra fun ne => ?_⟩
      exact (W.strict s hs m _ ne).not_ge (hb m (W.opt s m))
  rw [h]
  exact W.compact.inter_right (isClosed_iInter fun m => isClosed_iInter fun r =>
    isClosed_le (W.row m r).continuous_of_finiteDimensional
      (W.row m (b m)).continuous_of_finiteDimensional)

/-- Strict domination of a fixed plane persists throughout a closed class hull. -/
theorem through_hull {b : M → T} {x : E} (hx : x ∈ W.hull b) (A B : Row E)
    (h : ∀ s ∈ W.fiber b, A s < B s) : A x < B x := by
  obtain ⟨d, hd, hbd⟩ := (W.fiber_compact b).exists_forall_le'
    (B - A).continuous_of_finiteDimensional.continuousOn (a := 0) (fun s hs => sub_pos.mpr (h s hs))
  have sub : W.fiber b ⊆ (B - A) ⁻¹' (Ici d) := hbd
  have hb : (B - A) x ∈ Ici d := closure_minimal
    (convexHull_min sub ((convex_Ici d).affine_preimage (B - A)))
    (isClosed_Ici.preimage (B - A).continuous_of_finiteDimensional) hx
  exact sub_pos.mp (hd.trans_le hb)

private def Base (F : (M → T) → Row E) : Prop :=
  ∀ x ∈ D, ∀ b, F b x ≤ F (W.opt x) x

/-- Compactness combines the gaps needed to put a plane under all classes while
lifting it at the new point. An induction over the compact cover avoids summing an
infinite family or taking a common bound on its coefficients. -/
private theorem aggregate {x : E} (L : Row E) (hl : ∀ s ∈ W.fiber (W.opt x), L s < 0) :
    ∃ F, W.Base F ∧ ∀ s ∈ S, F (W.opt x) s + L s < F (W.opt s) s := by
  let P (U : Set E) := ∃ F, W.Base F ∧ ∀ s ∈ U, s ∈ S → F (W.opt x) s + L s < F (W.opt s) s
  have h : P S := by
    refine W.compact.induction_on (p := P) ⟨0, fun _ _ _ => le_rfl, by simp⟩ ?_ ?_ ?_
    · rintro u v huv ⟨f,hf,ht⟩
      exact ⟨f,hf,fun s hs => ht s (huv hs)⟩
    · rintro u v ⟨f,hf,hu⟩ ⟨g,hg,hv⟩
      refine ⟨f + g, fun s hs b => add_le_add (hf s hs b) (hg s hs b), fun s hst hs => ?_⟩
      change f _ s + g _ s + L s < f _ s + g _ s
      rcases hst with hu' | hv'
      · linarith only [hu s hu' hs, hg s (W.sub hs) (W.opt x)]
      · linarith only [hv s hv' hs, hf s (W.sub hs) (W.opt x)]
    · intro s hs
      by_cases he : W.opt s = W.opt x
      · refine ⟨{z | L z < 0}, mem_nhdsWithin_of_mem_nhds
          ((isOpen_lt L.continuous_of_finiteDimensional continuous_const).mem_nhds
            (hl s ⟨hs,he⟩)), 0, fun _ _ _ => le_rfl, fun z hz _ => ?_⟩
        change 0 + L z < 0
        exact (zero_add _).trans_lt hz
      obtain ⟨m,hm⟩ := Function.ne_iff.mp he
      let A := W.row m (W.opt s m)
      let B := W.row m (W.opt x m)
      have pos : 0 < A s - B s := sub_pos.mpr (W.strict s hs m _ hm)
      obtain ⟨k,hk⟩ := exists_nat_gt (L s / (A s - B s))
      let V := {z | L z < (k : ℝ) * (A z - B z)}
      have ho : IsOpen V := isOpen_lt L.continuous_of_finiteDimensional
        (continuous_const.mul (A.continuous_of_finiteDimensional.sub B.continuous_of_finiteDimensional))
      have hn : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      refine ⟨V, mem_nhdsWithin_of_mem_nhds (ho.mem_nhds ((div_lt_iff₀ pos).mp hk)),
        fun b => (k : ℝ) • W.row m (b m),
        fun z hz b => mul_le_mul_of_nonneg_left (W.wins z hz m _) hn, fun z hz hzs => ?_⟩
      change L z < (k : ℝ) * (A z - B z) at hz
      change (k : ℝ) * B z + L z < (k : ℝ) * W.row m (W.opt z m) z
      have ha : A z ≤ W.row m (W.opt z m) z := W.wins z (W.sub hzs) m _
      linarith only [hz, mul_le_mul_of_nonneg_left ha hn]
  obtain ⟨F,hF,ht⟩ := h
  exact ⟨F,hF,fun s hs => ht s hs hs⟩

/-- Two tilted competitors give strict comparisons in both directions. -/
private theorem planes {x y : E} (hx : x ∉ W.hull (W.opt x)) (hne : x ≠ y) :
    ∃ F, ∃ A B : Row E, W.Base F ∧ (∀ s ∈ S, A s < F (W.opt s) s ∧ B s < F (W.opt s) s) ∧
      F (W.opt x) x < A x ∧ B x < A x ∧ A y < B y := by
  obtain ⟨f,u,hu,hux⟩ := geometric_hahn_banach_closed_point
    (convex_convexHull ℝ (W.fiber (W.opt x))).closure isClosed_closure hx
  let L : Row E := f.toLinearMap.toAffineMap - AffineMap.const ℝ E u
  have hl (s) (hs : s ∈ W.fiber (W.opt x)) : L s < 0 :=
    sub_neg.mpr (hu s (subset_closure (subset_convexHull ℝ _ hs)))
  obtain ⟨F,hF,hL⟩ := W.aggregate L hl
  obtain ⟨g,hg⟩ := geometric_hahn_banach_point_point hne
  let K : Row E := g.toLinearMap.toAffineMap - AffineMap.const ℝ E ((g x + g y) / 2)
  have kx : K x < 0 := sub_neg.mpr (show g x < (g x + g y) / 2 by linarith)
  have ky : 0 < K y := sub_pos.mpr (show (g x + g y) / 2 < g y by linarith)
  obtain ⟨d,hd,hd'⟩ := (W.fiber_compact (W.opt x)).exists_forall_le'
    (-L).continuous_of_finiteDimensional.continuousOn (a := 0) (fun s hs => neg_pos.mpr (hl s hs))
  obtain ⟨C,hC⟩ := W.compact.exists_bound_of_continuousOn K.continuous_of_finiteDimensional.continuousOn
  let e := d / (|C| + 1)
  have he : 0 < e := div_pos hd (by positivity)
  have heq : e * (|C| + 1) = d := div_mul_cancel₀ _ (by positivity)
  have hneg (s) (hs : s ∈ W.fiber (W.opt x)) : (L + e • K) s < 0 := by
    have hk := (le_abs_self (K s)).trans ((hC s hs.1).trans (le_abs_self C))
    have hls : d ≤ -L s := hd' s hs
    change L s + e * K s < 0
    linarith only [hls, mul_le_mul_of_nonneg_left hk he.le, he, heq]
  obtain ⟨H,hH,hB⟩ := W.aggregate (L + e • K) hneg
  let P : Row E := (F + H) (W.opt x) + L
  let Q : Row E := P + e • K
  refine ⟨F + H, P, Q, fun z hz b => add_le_add (hF z hz b) (hH z hz b),
    fun s hs => ?_, ?_, ?_, ?_⟩
  · change F _ s + H _ s + L s < F _ s + H _ s ∧ F _ s + H _ s + L s + e * K s < F _ s + H _ s
    have hbs : H (W.opt x) s + (L s + e * K s) < H (W.opt s) s := hB s hs
    constructor <;> linarith only [hL s hs, hbs, hF s (W.sub hs) (W.opt x), hH s (W.sub hs) (W.opt x)]
  · exact lt_add_of_pos_right _ (sub_pos.mpr hux)
  · exact add_lt_of_neg_right _ (mul_neg_of_pos_of_neg he kx)
  · exact lt_add_of_pos_right _ (mul_pos he ky)

private theorem outside {x y : E} (hx : x ∉ W.hull (W.opt x)) (hne : x ≠ y)
    (hdx : x ∈ D) :
    ∃ R : ((M → T) ⊕ E) → Row E, (∀ a ∈ D, ∀ b, R b a ≤ R (W.label a) a) ∧
      R (W.label y) x < R (W.label x) x ∧ R (W.label x) y < R (W.label y) y := by
  obtain ⟨F,A,B,hF,hs,hA,hB,hY⟩ := W.planes hx hne
  let pick (z : E) := if A z < B z then B else A
  let row (z : E) := if F (W.opt z) z < pick z z then pick z else F (W.opt z)
  let R : ((M → T) ⊕ E) → Row E := Sum.elim F row
  have hrow (z : E) : R (W.label z) = row z := by
    unfold label
    split
    · rename_i hz
      have w (s) (h : s ∈ W.fiber (W.opt z)) :
          A s < F (W.opt z) s ∧ B s < F (W.opt z) s := h.2 ▸ hs s h.1
      have ha := W.through_hull hz A (F (W.opt z)) fun s h => (w s h).1
      have hb := W.through_hull hz B (F (W.opt z)) fun s h => (w s h).2
      have hp : pick z z ≤ F (W.opt z) z := by unfold pick; split; exact hb.le; exact ha.le
      exact (if_neg (not_lt.mpr hp)).symm
    · rfl
  have hp (z) : A z ≤ pick z z ∧ B z ≤ pick z z := by
    unfold pick
    split <;> constructor <;> order
  have hr (z) : F (W.opt z) z ≤ row z z ∧ pick z z ≤ row z z := by
    unfold row
    split <;> constructor <;> order
  have rx : row x = A := by
    simp only [row, pick, if_neg (not_lt.mpr hB.le), if_pos hA]
  refine ⟨R, fun a ha b => ?_, ?_, ?_⟩
  · rw [hrow]
    have hf (u) := (hF a ha u).trans (hr a).1
    have pa := (hp a).1.trans (hr a).2
    have pb := (hp a).2.trans (hr a).2
    cases b with
    | inl b => exact hf b
    | inr z =>
      have choices : row z = F (W.opt z) ∨ row z = A ∨ row z = B := by
        unfold row pick
        split_ifs <;> simp
      change row z a ≤ _
      rcases choices with h | h | h
      · rw [h]; exact hf _
      · rw [h]; exact pa
      · rw [h]; exact pb
  · rw [hrow, hrow, rx]
    have lt := (hF x hdx (W.opt y)).trans_lt hA
    simp only [row, pick, if_pos hY]
    split <;> assumption
  · rw [hrow, hrow, rx]
    exact hY.trans_le ((hp y).2.trans (hr y).2)

/-- Every two distinct extended cells can be priced strictly at the given pair. -/
theorem separate {x y : E} (hdx : x ∈ D) (hdy : y ∈ D) (hne : W.label x ≠ W.label y) :
    ∃ R : ((M → T) ⊕ E) → Row E, (∀ a ∈ D, ∀ b, R b a ≤ R (W.label a) a) ∧
      R (W.label y) x < R (W.label x) x ∧ R (W.label x) y < R (W.label y) y := by
  have ne : x ≠ y := fun h => hne (congrArg W.label h)
  by_cases hx : x ∈ W.hull (W.opt x)
  · by_cases hy : y ∈ W.hull (W.opt y)
    · have diff : W.opt x ≠ W.opt y := by
        intro h
        exact hne (by rw [label, label, if_pos hx, if_pos hy, h])
      obtain ⟨m, hm⟩ := Function.ne_iff.mp diff
      refine ⟨fun b => W.row m (W.decode b m), ?_⟩
      simp only [decode_label]
      refine ⟨fun a ha _ => W.wins a ha _ _, W.through_hull hx _ _ ?_, W.through_hull hy _ _ ?_⟩
      · intro s hs
        have := W.strict s hs.1 m (W.opt y m) (by rw [hs.2]; exact hm)
        rwa [hs.2] at this
      · intro s hs
        have := W.strict s hs.1 m (W.opt x m) (by rw [hs.2]; exact hm.symm)
        rwa [hs.2] at this
    · obtain ⟨R,hR,hx',hy'⟩ := W.outside hy ne.symm hdy
      exact ⟨R,hR,hy',hx'⟩
  · exact W.outside hx ne hdx

theorem localPrice {X : Type*} (f : X → E) (hf : ∀ p, f p ∈ D) :
    LocalPrice f (W.label ∘ f) := by
  intro p q ne
  obtain ⟨R,hR,hp,_⟩ := W.separate (hf p) (hf q) ne
  exact ⟨R,fun a _ => hR _ (hf a) _,hp⟩

end Menus
end Universal
