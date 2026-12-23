import Sequential.Online

/-!
# Sharp deadline theorem

Under full linear access the inequalities at all prefixes are necessary
and sufficient for a causal controller. The construction is simultaneously
attained and calibrated; previous knowledge may include extra coordinates.
-/

noncomputable section
open ConvexReports Set Module
open scoped Classical
namespace Sequential.Online

variable {V Q A Y : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [Fintype Y]
    {S : Survey V Q Y} {ds : List (Due V Q A)} [Fintype A]

omit [Fintype A] in
private theorem adjust {x : Ball V} {δ ε η : ℝ} {p : Online S A ds} (h : p.good x δ ε)
    (hh : ∀ g ∈ ds, ∀ a b, g.score b x.val ≤ g.score a x.val + ε →
        g.score b x.val ≤ g.score a x.val + η) : p.good x δ η := by
  induction p with
  | done => trivial
  | @ask g _ t emit next ih =>
    intro u hu
    exact ⟨fun b => hh g (List.mem_cons_self ..) _ b ((h u hu).1 b),
      ih u (h u hu).2 (fun g hm => hh g (List.mem_cons_of_mem _ hm))⟩

private theorem argmax {d : ℕ} (a : A) (W : Scores V A) (M : V →ₗ[ℝ] Coord d)
    (hk : ∀ x, M x = 0 → Rewards.tied W x) :
    ∃ (C : ℝ) (ψ : Coord d → A), 0 < C ∧
      ∀ (x : V) (v : Coord d) b, W b x ≤ W (ψ v) x + C * ‖v - M x‖ := by
  have : Nonempty A := ⟨a⟩
  obtain ⟨G,hG⟩ := lift_kernel (F := M) (Rewards.diff W a)
    (fun x hx => (Rewards.zero_iff a x).mpr (hk _ hx))
  obtain ⟨C,hC,hb⟩ := G.toContinuousLinearMap.bound
  choose ψ _ hψ using fun u => Finset.univ.exists_max_image (G u) Finset.univ_nonempty
  refine ⟨2*C,ψ,by positivity,fun x v b => ?_⟩
  have err (i) : |G v i - (W i x - W a x)| ≤ C * ‖v - M x‖ := by
    have h : ‖G (v - M x)‖ ≤ C * ‖v - M x‖ := hb _
    rw [map_sub,hG] at h
    exact (norm_le_pi_norm _ i).trans h
  linarith [(abs_le.mp (err b)).1,(abs_le.mp (err (ψ v))).2,hψ v b (Finset.mem_univ _)]

/-- At every prefix, a joint bound for carrying a noisy tape forward and
emitting an irrevocable decision right now. -/
theorem build [FiniteDimensional ℝ V] (a : A) (hf : Full S (ds.map Due.slot))
    {d : ℕ} (L : V →ₗ[ℝ] Coord d) (h : Due.ready L.ker ds) {C : ℝ} (hc : 0 < C) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : Coord d, ∃ p : Online S A ds, (∀ x, p.attained x) ∧
      ∀ (x : Ball V) δ, ‖v - L x.val‖ ≤ C * √δ → p.good x δ (D * √δ) := by
  induction ds generalizing d C with
  | nil => exact ⟨1,one_pos,fun _ => ⟨.done,fun _ => trivial,fun _ _ _ => trivial⟩⟩
  | cons g ds ih =>
    obtain ⟨B,hb,hr⟩ := h.first
    let M := pack L B
    have hm : M.ker = L.ker ⊓ B.ker := by ext; exact pack_zero _ _ _
    obtain ⟨q,hq,hi⟩ := hf g.slot (List.mem_cons_self ..)
    obtain ⟨U,hU⟩ := (S.gain q).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
    obtain ⟨t,ht,decode,hdec⟩ := meter S hq (B.comp U) hc
    have hmeasure (x δ u) (hu : t.near x δ u) : ‖decode u - B x.val‖ ≤ C * √δ := by
      have he : U (S.gain q x.val) = x.val := LinearMap.congr_fun hU _
      simpa only [LinearMap.comp_apply,he] using hdec x δ u hu
    let e := join d g.slot.width
    obtain ⟨k,hk,hk'⟩ := e.toLinearMap.toContinuousLinearMap.bound
    obtain ⟨c,ψ,hc',hψ⟩ := argmax a g.score M (fun x hx => hb x (hm ▸ (show x ∈ M.ker from hx)))
    have hf' : Full S (ds.map Due.slot) := fun s hs => hf s (List.mem_cons_of_mem _ hs)
    obtain ⟨D,hD,hp⟩ := ih hf' M (by rw [hm]; exact hr) (mul_pos hk hc)
    let T := max (c * (k*C)) D
    refine ⟨T,hD.trans_le (le_max_right _ _),fun v => ?_⟩
    let out (u : t.domain) := e (v,decode u)
    choose p hp' hh using fun u => hp (out u)
    refine ⟨.ask t (fun u => ψ (out u)) p,fun x => ⟨ht x,fun u => hp' u x⟩,
      fun x δ hx u hu => ?_⟩
    have ho : ‖out u - M x.val‖ ≤ k*C * √δ := by
      change ‖e (v,decode u) - e (L x.val,B x.val)‖ ≤ _
      rw [← map_sub,mul_assoc]
      apply (hk' _).trans
      rw [Prod.norm_def]
      exact mul_le_mul_of_nonneg_left (max_le hx (hmeasure x δ u hu)) hk.le
    constructor
    · intro b
      apply (hψ _ _ _).trans
      apply add_le_add_right
      exact (mul_le_mul_of_nonneg_left ho hc'.le).trans (by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _))
    · have ht' : D * √δ ≤ T * √δ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)
      exact adjust (hh u x δ ho) (fun _ _ _ _ h => h.trans (add_le_add_right ht' _))

/-- A uniformly value-calibrated online plan is pointwise calibrated for
exact decisions because every actual list of deadlines and actions is finite. -/
theorem uniform.pointwise {p : Online S A ds} (h : p.uniform) : p.calibrated := by
  intro x
  let B := {j : Fin ds.length × A × A //
    (ds.get j.1).score j.2.1 x.val < (ds.get j.1).score j.2.2 x.val}
  let gap (j : B) := (ds.get j.val.1).score j.val.2.2 x.val - (ds.get j.val.1).score j.val.2.1 x.val
  obtain ⟨ε,hε,he⟩ := (finite_range gap).isCompact.exists_forall_le' continuous_id.continuousOn
    (a := (0 : ℝ)) (by rintro _ ⟨j,rfl⟩; exact sub_pos.mpr j.property)
  obtain ⟨δ,hd,hg⟩ := h _ (half_pos hε)
  have gap' (g) (hm : g ∈ ds) (a b) (hlt : g.score a x.val < g.score b x.val) :
      ε ≤ g.score b x.val - g.score a x.val := by
    obtain ⟨k,rfl⟩ := List.mem_iff_get.mp hm
    exact he _ (mem_range_self (⟨(k,a,b),hlt⟩ : B))
  refine ⟨δ,hd,adjust (hg x) (fun g hm a b hb => ?_)⟩
  rw [add_zero]
  exact le_of_not_gt fun hn => by linarith [gap' g hm a b hn]

variable [FiniteDimensional ℝ V]

theorem sufficient (a : A) (hf : Full S (ds.map Due.slot)) (h : Due.ready ⊤ ds) :
    ∃ p : Online S A ds, (∀ x, p.attained x) ∧ p.uniform := by
  obtain ⟨D,hD,hp⟩ := build a hf (0 : V →ₗ[ℝ] Coord 0) (by simpa using h) zero_lt_one
  obtain ⟨p,ha,hh⟩ := hp 0
  refine ⟨p,ha,fun ε he => ⟨(ε/D)^2,by positivity,fun x => ?_⟩⟩
  have hg := hh x ((ε/D)^2) (by
    rw [LinearMap.zero_apply,sub_zero,norm_zero,one_mul]; exact Real.sqrt_nonneg _)
  rwa [Real.sqrt_sq (div_pos he hD).le,mul_div_cancel₀ _ hD.ne'] at hg

theorem deadline_iff (a : A) (hf : Full S (ds.map Due.slot)) :
    (∃ p : Online S A ds, p.uniform) ↔ Due.ready ⊤ ds := by
  constructor
  · rintro ⟨p,hp⟩; exact necessary a p (.inl hp)
  · intro h; obtain ⟨p,_,hp⟩ := sufficient a hf h; exact ⟨p,hp⟩

theorem deadline_attained_iff (a : A) (hf : Full S (ds.map Due.slot)) :
    (∃ p : Online S A ds, p.attainedOnPath (origin V) ∧ p.calibrated) ↔ Due.ready ⊤ ds := by
  constructor
  · rintro ⟨p,ht,hp⟩; exact necessary a p (.inr ⟨ht,hp⟩)
  · intro h; obtain ⟨p,ht,hp⟩ := sufficient a hf h; exact ⟨p,(ht _).onPath,hp.pointwise⟩

end Sequential.Online
