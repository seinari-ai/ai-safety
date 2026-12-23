import Sequential.Good

/-!
# Building calibrated protocols from fixed linear schedules

Regress each measurement on the available observation, subtracting the
known intercept in the decoder. A freely chosen positive error constant
lets each downstream loss account for its decoder's amplification.
-/

noncomputable section
open ConvexReports ConvexReports.Domain Set Module
open scoped Classical
namespace Sequential

variable {Q Y V A : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Y]
    {S : Survey V Q Y} {s : Slot Q} {ss : List (Slot Q)} {W : Scores V A}

/-- All coordinate blocks use finite convex sections on the full space. -/
theorem meter (S : Survey V Q Y) {q : Q} (hq : q ∈ s.menu)
    (B : Vector Y →ₗ[ℝ] Coord s.width) {c : ℝ} (hc : 0 < c) :
    ∃ t : Test S.law s, (∀ i, ∃ u, t.near i 0 u) ∧ ∃ decode : t.domain → Coord s.width,
      ∀ i δ u, t.near i δ u → ‖decode u - B (S.gain q i.val)‖ ≤ c * √δ := by
  let m := ∑ y, S.base q y
  let f (j : Fin s.width) := c⁻¹ • ((LinearMap.proj j).comp B)
  let L := squares m f
  let v (i : Ball V) : Coord s.width := fun j => f j (S.law q i)
  have bill (i : Ball V) (u : Coord s.width) :
      risk L (S.law q i) u - risk L (S.law q i) (v i) = ∑ j, (u j - v i j)^2 :=
    squares_regret (S.mass q) (S.fixed q i) f u
  have opt (i : Ball V) : Best (within univ L) (S.law q i) (⟨v i,mem_univ _⟩) := by
    intro u
    apply sub_nonneg.mp
    change 0 ≤ risk L (S.law q i) u.val - risk L (S.law q i) (v i)
    rw [bill]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  let t : Test S.law s := ⟨q,hq,univ,L,⟨univ_nonempty,convex_univ,squares_convex (S.mass q) f⟩,
    fun i => (opt i).finiteRisk⟩
  refine ⟨t,fun i => ⟨⟨v i,mem_univ _⟩,fun w => ?_⟩,
    fun u => c • u.val - B (S.base q),fun i δ u hu => ?_⟩
  · rw [add_zero]; exact opt i w
  have hb : ∑ j, (u.val j - v i j)^2 ≤ δ := by
    rw [← bill,sub_le_iff_le_add']
    exact hu ⟨v i,mem_univ _⟩
  have he : ‖u.val - v i‖ ≤ √δ := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun j => ?_
    have hl := (Finset.single_le_sum (f := fun k => (u.val k - v i k)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j)).trans hb
    simpa [Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using Real.sqrt_le_sqrt hl
  have hv : c • v i = B (S.law q i) := by
    ext j
    simp [v,f,mul_inv_cancel_left₀ hc.ne']
  rw [sub_sub,← map_add,← show B (S.law q i) = B (S.base q + S.gain q i.val) from rfl,
    ← hv,← smul_sub,norm_smul,Real.norm_of_nonneg hc.le]
  exact mul_le_mul_of_nonneg_left he hc.le

variable {F : V →ₗ[ℝ] Coord (total ss)}

/-- The decoder need not be linear. In particular it can output a policy tree. -/
theorem Reads.regress (h : Reads S ss F) (ψ : Coord (total ss) → A) {c : ℝ} (hc : 0 < c) :
    ∃ p : Plan S.law A ss, (∀ i, p.attained i) ∧
      ∀ i δ a, p.reaches i δ a → ∃ u, ψ u = a ∧ ‖u - F i.val‖ ≤ c * √δ := by
  induction h generalizing c with
  | nil =>
    refine ⟨.done (ψ 0),fun _ => trivial,fun _ δ _ ha => ⟨0,ha,?_⟩⟩
    rw [LinearMap.zero_apply,sub_zero,norm_zero]
    exact mul_nonneg hc.le (Real.sqrt_nonneg δ)
  | @step s ss q hq B F hF ih =>
    let e := join s.width (total ss)
    obtain ⟨C,hC,hb⟩ := e.toLinearMap.toContinuousLinearMap.bound
    have hr := div_pos hc hC
    obtain ⟨t,ht,d,hd⟩ := meter S hq B hr
    choose k hk hk' using fun u : t.domain => ih (fun v => ψ (e (d u,v))) hr
    refine ⟨.ask t k,fun i => ⟨ht i,fun u => hk u i⟩,fun i δ a ha => ?_⟩
    obtain ⟨u,hu,hu'⟩ := ha
    obtain ⟨v,hv,hv'⟩ := hk' u i δ a hu'
    refine ⟨_,hv,?_⟩
    change ‖e (d u,v) - e (B (S.gain q i.val), F i.val)‖ ≤ _
    rw [← map_sub]
    apply (hb _).trans
    rw [Prod.norm_def]
    have hm := max_le (hd i δ u hu) hv'
    exact (mul_le_mul_of_nonneg_left hm hC.le).trans_eq (by rw [← mul_assoc,mul_div_cancel₀ _ hC.ne'])

variable [Fintype A] [Nonempty A]

/-- A policy selected from reconstructed scores incurs at most twice the
sum of the chart error and the tape error. The latter is in units of √δ. -/
theorem Reads.control (h : Reads S ss F) (a : A) (G : Coord (total ss) →ₗ[ℝ] Vector A)
    {ε : ℝ} (he : ∀ (x : Ball V) i, |(W i x.val - W a x.val) - G (F x.val) i| ≤ ε) :
    ∃ p : Plan S.law A ss, (∀ i, p.attained i) ∧
      ∀ i δ b, p.reaches i δ b → ∀ j, W j i.val ≤ W b i.val + 2 * (ε + √δ) := by
  choose ψ _ hψ using fun u => Finset.univ.exists_max_image (G u) Finset.univ_nonempty
  obtain ⟨C,hC,hb⟩ := G.toContinuousLinearMap.bound
  obtain ⟨p,hp,hr⟩ := h.regress ψ (inv_pos.mpr hC)
  refine ⟨p,hp,fun i δ b hu j => ?_⟩
  obtain ⟨u,rfl,ht⟩ := hr i δ b hu
  have hs : ‖G u - G (F i.val)‖ ≤ √δ := by
    rw [← map_sub]
    exact (hb _).trans ((mul_le_mul_of_nonneg_left ht hC.le).trans_eq
      (mul_inv_cancel_left₀ hC.ne' _))
  have hd (k : A) : |G u k - G (F i.val) k| ≤ √δ :=
    (norm_le_pi_norm (G u - G (F i.val)) k).trans hs
  linarith [(abs_le.mp (hd j)).1,(abs_le.mp (hd (ψ u))).2,(abs_le.mp (he i j)).2,
    (abs_le.mp (he i (ψ u))).1,hψ u j (Finset.mem_univ _)]

/-- The fixed observation kernel suffices for both elicitation and calibration. -/
theorem Resolves.protocol (h : Resolves S ss W) :
    ∃ p : Plan S.law A ss, (∀ i, p.attained i) ∧ p.uniform W := by
  obtain ⟨F,hF,hk⟩ := h
  let a := Classical.arbitrary A
  obtain ⟨G,hG⟩ := lift_kernel (F := F) (Rewards.diff W a)
    (fun x hx => (Rewards.zero_iff a x).mpr (hk _ hx))
  have he (x : Ball V) (i : A) : |(W i x.val - W a x.val) - G (F x.val) i| ≤ 0 := by
    rw [hG]; simp [Rewards.diff]
  obtain ⟨p,hp,hu⟩ := hF.control a G he
  refine ⟨p,hp,fun ε hε => ⟨(ε/2)^2,by positivity,fun i b hb j => ?_⟩⟩
  have hh := hu i _ b hb j
  rw [Real.sqrt_sq (half_pos hε).le] at hh
  linarith

theorem attained_iff :
    (∃ p : Plan S.law A ss, p.attainedOnPath (origin V) ∧ p.calibrates (target W)) ↔
    Resolves S ss W := by
  constructor
  · rintro ⟨p,ht,hc⟩; exact hc.resolves ht
  · intro h
    obtain ⟨p,hp,hu⟩ := h.protocol
    exact ⟨p,(hp _).onPath,hu.calibrates⟩

theorem elicitation_iff : (∃ p : Plan S.law A ss, p.elicits (target W)) ↔ Resolves S ss W := by
  constructor
  · rintro ⟨p,h⟩; exact p.resolves_of_attained (h _).1 (fun x => (h x).2)
  · intro h
    obtain ⟨p,hp,hu⟩ := h.protocol
    refine ⟨p,fun i => ⟨(hp i).onPath,fun a ha => ?_⟩⟩
    obtain ⟨δ,hd,he⟩ := hu.calibrates i
    exact he a (p.reaches_mono hd.le ha)

end Sequential
