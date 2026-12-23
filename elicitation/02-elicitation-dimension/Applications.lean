import Moving

/-! # Exact dimensions for twists and local certificates

The multiplier can depend arbitrarily on the entire selector, subject to
varying on each neighborhood. The joint score and equations may mix blocks.
-/
noncomputable section
open Set Module Filter Metric
open scoped Topology Classical
namespace EDim

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A B : Type*}
    {U V : Set E} {G : E → A} {k m : ℕ}

theorem Feasible.restrict (h : Feasible U G k) (sub : V ⊆ U) : Feasible V G k := by
  obtain ⟨s⟩ := h
  exact ⟨{ s with
    truth := fun x hx y hy => s.truth x (sub hx) y (sub hy)
    identify := fun x hx y hy => s.identify x (sub hx) y (sub hy)
    link := fun x hx y hy => s.link x (sub hx) y (sub hy) }⟩

theorem germ_of_cost (ho : IsOpen U) (hc : Convex ℝ U) {x : E} (hx : x ∈ U)
    [FiniteDimensional ℝ E] (localCost : ∀ W ⊆ U, IsOpen W → Convex ℝ W → x ∈ W → cost W G = k) :
    germ G x = k := by
  obtain ⟨W,hw,hwo,hwc,h⟩ := germ_works G x
  have lower := (h.restrict (inter_subset_right (s := U) (t := W))).bound
  rw [localCost _ inter_subset_left (ho.inter hwo) (hc.inter hwc) ⟨hx,hw⟩] at lower
  exact le_antisymm ((germ_le_cost ho hc hx).trans_eq (localCost U (Subset.refl _) ho hc hx)) lower

/-- One scalar observation per pair, with possibly coupled multipliers. -/
def probes (w : Vec m) : Vec m × Vec m →ₗ[ℝ] Vec m :=
  LinearMap.pi fun i => (LinearMap.proj i).coprod (w i • LinearMap.proj i)

lemma probes_apply (w : Vec m) (x y : Vec m) (i : Fin m) :
    probes w (x,y) i = x i + w i * y i := rfl

omit [NormedSpace ℝ E] in
/-- Each multiplier needs to vary on every selector patch. The changes need
not be independent or continuous. -/
theorem probes_null (w : E → Vec m) (z : E)
    (vary : ∀ i, ∃ᶠ a in 𝓝 z, w a i ≠ w z i) :
    localNull (fun a => (probes (w a)).ker) z = ⊥ := by
  apply (Submodule.eq_bot_iff _).mpr
  rintro ⟨x,y⟩ h
  change ∀ᶠ a in 𝓝 z, probes (w a) (x,y) = 0 at h
  have eq (i : Fin m) : x i + w z i * y i = 0 := congrFun h.self_of_nhds i
  have hy (i : Fin m) : y i = 0 := by
    obtain ⟨a,hne,ha⟩ := ((vary i).and_eventually h).exists
    have he : x i + w a i * y i = 0 := congrFun ha i
    exact (mul_eq_zero.mp (show (w a i-w z i)*y i = 0 by linarith [eq i])).resolve_left
      (sub_ne_zero.mpr hne)
  exact Prod.ext (funext fun i => by simpa [hy] using eq i) (funext hy)

theorem probes_cost [FiniteDimensional ℝ E] {W : Set (E × Vec m × Vec m)}
    (ho : IsOpen W) (hc : Convex ℝ W) (hn : W.Nonempty)
    (w : E → Vec m) (vary : ∀ x ∈ W, ∀ i, ∃ᶠ a in 𝓝 x.1, w a i ≠ w x.1 i) :
    cost W (moving (fun z => probes (w z))) = finrank ℝ E + 2*m := by
  rw [moving_cost ho hc hn _ ⊥ (fun x hx => probes_null w _ (vary _ hx)),finrank_bot,
    finrank_prod,finrank_pi,Fintype.card_fin]
  omega

abbrev Triple (m : ℕ) := Vec m × Vec m × Vec m

def twist (x : Triple m) : Vec m × Vec m := (fun i => x.2.1 i + x.1 i * x.2.2 i, x.1)

/-- `x` is stored as `(z,x,y)` and the result as `(x+z*y,z)`. -/
theorem twist_cost {W : Set (Triple m)} (ho : IsOpen W) (hc : Convex ℝ W) (hn : W.Nonempty) :
    cost W twist = 3*m := by
  have vary (x : Triple m) (_ : x ∈ W) (i : Fin m) : ∃ᶠ a in 𝓝 x.1, a i ≠ x.1 i := by
    apply frequently_iff.mpr
    intro S hS
    have ht : Tendsto (fun t : ℝ => x.1 + t • (1 : Vec m)) (𝓝 0) (𝓝 x.1) := by
      have c : Continuous (fun t : ℝ => x.1 + t • (1 : Vec m)) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using c.tendsto 0
    obtain ⟨t,hpos,h⟩ := (ht.eventually (eventually_mem_set.mpr hS)).exists_gt
    exact ⟨_,h,by simpa using hpos.ne'⟩
  change cost W (moving (fun z => probes z)) = 3*m
  rw [probes_cost ho hc hn (fun z => z) vary,finrank_pi,Fintype.card_fin]
  omega

theorem twist_germ (a : Triple m) : germ twist a = 3*m :=
  germ_of_cost isOpen_univ convex_univ (mem_univ a) fun _ _ ho hc hx => twist_cost ho hc ⟨_,hx⟩

/-- The full `3m` is added even against an unrelated target of unknown cost. -/
theorem twist_pair [FiniteDimensional ℝ E] {W : Set (Triple m)}
    (ho : IsOpen W) (hc : Convex ℝ W) (hn : W.Nonempty)
    (vo : IsOpen U) (vc : Convex ℝ U) (vn : U.Nonempty) (G : E → A) :
    cost (W ×ˢ U) (pair twist G) = 3*m + cost U G := by
  obtain ⟨a,ha⟩ := hn
  have h := twist_cost ho hc ⟨a,ha⟩
  rw [cost_pair ho hc vo vc vn ha ((twist_germ a).trans h.symm),h]

end EDim
