import WhiteBox.Certify

/-! Classification at a positive margin including **all subthreshold models**.
One extra, adaptive scalar reading suffices under a secant condition. -/

namespace WhiteBox
open Module
noncomputable section

variable {E C Y A T : Type} [AddCommGroup E] [Module ℝ E] [AddCommGroup Y] [Module ℝ Y]
  {p q : ℕ} (P : A → E →ₗ[ℝ] Y)

/-- Separate a finite candidate list by a single scalar and tabulate the votes.
The list is determined by previous answers, not by the hidden parameter. -/
theorem last_read (live : E → Prop) (answer : E → Bool) [Finite {x // live x}] :
    ∃ (a : Row E) (g : ℝ → Bool), ∀ x, live x → g (a x) = answer x := by
  classical
  let X := {x // live x}
  let _ : Infinite ℝ := Infinite.of_injective (fun n : ℕ => (n : ℝ)) Nat.cast_injective
  let Z := {z : X × X // z.1 ≠ z.2}
  let v (z : Z) := z.val.1.val - z.val.2.val
  have hn (z : Z) : v z ≠ 0 := sub_ne_zero.mpr fun he => z.property (Subtype.ext he)
  obtain ⟨a,ha⟩ := exists_dual_forall_apply_ne_zero (K := ℝ) v hn
  have hi : Function.Injective (fun x : X => a x.val) := by
    intro x y he
    by_contra hne
    apply ha ⟨(x,y),hne⟩
    exact (map_sub a x.val y.val).trans (sub_eq_zero.mpr he)
  refine ⟨a,fun u => decide (∃ x : X, a x.val = u ∧ answer x.val = true),fun x hx => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨y,he,hy⟩
    have : y = (⟨x,hx⟩ : X) := hi he
    rwa [this] at hy
  · exact fun hy => ⟨⟨x,hx⟩,rfl,hy⟩

/-- Sequentialize a family of fixed rows followed by a transcript-dependent row.
The recursion restricts the live states by the *actual* answer at each node. -/
private theorem ask_rows (p : ℕ) (a : Fin q → Row E) (live : E → Prop) (answer : E → Bool)
    (h : ∀ x, live x → ∃ (r : Row E) (g : ℝ → Bool),
      ∀ y, live y → (∀ j, a j x = a j y) → g (r y) = answer y) :
    ∃ d : Tree E A Y p (q+1), ∀ x, live x → d.run P x = answer x := by
  classical
  induction q generalizing live with
  | zero =>
    by_cases hn : ∃ x, live x
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨r,g,hr⟩ := h x hx
      exact ⟨.read r (fun t => .done (g t)),fun y hy => hr y hy (fun j => Fin.elim0 j)⟩
    · exact ⟨.done false,fun x hx => (hn ⟨x,hx⟩).elim⟩
  | succ q ih =>
    have next (u : ℝ) : ∃ d : Tree E A Y p (q+1),
        ∀ x, live x ∧ a 0 x = u → d.run P x = answer x := by
      apply ih (fun j => a j.succ)
      rintro x ⟨hx,h0⟩
      obtain ⟨r,g,hr⟩ := h x hx
      refine ⟨r,g,?_⟩
      rintro y ⟨hy,hy0⟩ hrest
      exact hr y hy (Fin.forall_fin_succ.mpr ⟨h0.trans hy0.symm,hrest⟩)
    choose d hd using next
    exact ⟨.read (a 0) d,fun x hx => hd _ x ⟨hx,rfl⟩⟩

private theorem ask_all (S : Finset A) (hs : S.card ≤ p) (a : Fin q → Row E)
    (live : E → Prop) (answer : E → Bool)
    (h : ∀ x, live x → ∃ (r : Row E) (g : ℝ → Bool), ∀ y, live y →
      (∀ i ∈ S, P i x = P i y) → (∀ j, a j x = a j y) → g (r y) = answer y) :
    ∃ d : Tree E A Y p (q+1), ∀ x, live x → d.run P x = answer x := by
  classical
  induction S using Finset.induction_on generalizing p live with
  | empty => exact ask_rows P p a live answer (by simpa using h)
  | @insert i S hi ih =>
    rw [Finset.card_insert_of_notMem hi] at hs
    cases p with
    | zero => omega
    | succ p =>
      have next (u : Y) : ∃ d : Tree E A Y p (q+1),
          ∀ x, live x ∧ P i x = u → d.run P x = answer x := by
        apply ih (Nat.le_of_succ_le_succ hs)
        rintro x ⟨hx,h0⟩
        obtain ⟨r,g,hr⟩ := h x hx
        refine ⟨r,g,?_⟩
        rintro y ⟨hy,hy0⟩ hrest
        exact hr y hy (by simpa using And.intro (h0.trans hy0.symm) hrest)
      choose d hd using next
      exact ⟨.patch i d,fun x hx => hd _ x ⟨hx,rfl⟩⟩

/-- A detector that is correct at zero eliminates all but one candidate per
component. One final query can compute **any** Boolean property on that set.
This does not charge an oracle for the support: the transcript identifies a
finite candidate set, never a designated member of it. -/
theorem one_more [Finite T] {W : T → Submodule ℝ E} {obs : E → C} {bad : E → Prop}
    (h : Hidden obs bad W) (can : CanAudit P obs bad Unit p q 0 0)
    (legal : T → E → Prop)
    (sec : ∀ t x y, legal t x → legal t y → obs x = obs y → x-y ∈ W t)
    (answer : E → Bool) :
    ∃ d : C → Tree E A Y p (q+1), ∀ x, (∃ t, legal t x) → (d (obs x)).run P x = answer x := by
  classical
  obtain ⟨d,hd,hb⟩ := (one_seed ..).mp can
  obtain ⟨S,a,hs,ht⟩ := Tree.trace P (d (obs 0))
  have kill (t : T) (z : E) (hz : z ∈ W t) (hp : ∀ i ∈ S, P i z = 0)
      (ha : ∀ j, a j z = 0) : z = 0 := by
    by_contra hn
    obtain ⟨r,hr,ho⟩ := h.realize t z hz hn
    have hh := ht (r • z) (fun i hi => by rw [map_smul,hp i hi,smul_zero])
      (fun j => by rw [map_smul,ha,smul_zero])
    have hf := hb _ hr
    rw [ho,hh,hd] at hf
    contradiction
  have plan (c : C) : ∃ d : Tree E A Y p (q+1),
      ∀ x, (∃ t, legal t x) ∧ obs x = c → d.run P x = answer x := by
    apply ask_all P S hs a
    intro x _
    let live (y : E) := ((∃ t, legal t y) ∧ obs y = c) ∧
      (∀ i ∈ S, P i x = P i y) ∧ (∀ j, a j x = a j y)
    choose idt hid using fun y : {y // live y} => y.property.1.1
    have inj : Function.Injective idt := by
      intro u v he
      apply Subtype.ext
      apply sub_eq_zero.mp
      apply kill (idt v)
      · exact sec _ _ _ (he ▸ hid u) (hid v) (u.property.1.2.trans v.property.1.2.symm)
      · intro i hi
        rw [map_sub,← u.property.2.1 i hi,← v.property.2.1 i hi,sub_self]
      · intro j
        rw [map_sub,← u.property.2.2 j,← v.property.2.2 j,sub_self]
    let _ : Finite {y // live y} := Finite.of_injective idt inj
    obtain ⟨r,g,hr⟩ := last_read live answer
    exact ⟨r,g,fun y hy hp ha => hr y ⟨hy,hp,ha⟩⟩
  choose ds hs' using plan
  exact ⟨ds,fun x hx => hs' _ x ⟨hx,rfl⟩⟩

variable {F D : Type} [Fintype D] [Fintype F] {w : Trial F D C}

/-- Classify both sides of the positive margin, even for small nonzero effects. -/
def Trial.Decides (w : Trial F D C) (P : A → w.Weights →ₗ[ℝ] Y) (p q : ℕ) : Prop :=
  ∃ d : (w.Branch → C) → Tree w.Weights A Y p q,
    ∀ X, w.Rare X → w.Fidelity X → (d (w.report X)).run P X = w.clear X

/-- The exact detector budget lower-bounds full margin classification. -/
theorem Trial.decides_lower (h : w.Regular) {P : A → w.Weights →ₗ[ℝ] Y}
    (d : w.Decides P p q) : CanAudit P w.report w.Bad Unit p q 0 0 := by
  obtain ⟨d,hd⟩ := d
  apply (one_seed ..).mpr
  refine ⟨d,?_,?_⟩
  · have hsafe (z : Vec D) : (w.net 0).eval z = 0 := by
      rw [Trial.net,deployed,boost_eval,clean_latent,smul_zero]
    have hr : w.Rare 0 := ⟨⟨∅,by simp⟩,fun _ _ z _ => hsafe z⟩
    have hf : w.Fidelity 0 := (fidelity_iff h _).mpr fun _ => by
      simpa [Monitor.Fits,w.monitor.centered] using h.tolerance
    rw [hd 0 hr hf,clear_iff h]
    exact fun z _ => by rw [hsafe,norm_zero]; exact h.positive
  · rintro x ⟨_,hr,hf,z,hz,hv⟩
    rw [hd x hr hf]
    exact Bool.eq_false_iff.mpr fun hc => hv.not_gt ((clear_iff h _).mp hc _ hz)

/-- For monitors controlling same-code secants on fitting activations (in
particular all linear probes), this closes the full threshold task to one row. -/
theorem Trial.decides_upper {U : Submodule ℝ (Vec D)} (h : w.Regular)
    (hf : w.monitor.Fiber w.ε U) (hm : w.margin ≤ w.gain*w.ε)
    (sec : ∀ v v', w.monitor.Fits w.ε v → w.monitor.Fits w.ε v' →
      w.monitor.code v = w.monitor.code v' → v-v' ∈ U)
    {P : A → w.Weights →ₗ[ℝ] Y} (can : CanAudit P w.report w.Bad Unit p q 0 0) :
    w.Decides P p (q+1) := by
  have hp := pos_of_mul_pos_left (h.positive.trans_le hm) h.tolerance
  have hg : w.g^w.L ≠ 0 := by rwa [← abs_pos,abs_pow]
  let legal := fun (t : Small w.Branch w.s) (x : w.Weights) =>
    w.Fidelity x ∧ ∀ i ∉ t.val, x i = 0
  have hs (t) (x y : w.Weights) (hx : legal t x) (hy : legal t y) (he : w.report x = w.report y) :
      x-y ∈ signals (fun _ => U) w.s t := by
    refine ⟨fun i => sec (x i) (y i) ((fidelity_iff h _).mp hx.1 i)
      ((fidelity_iff h _).mp hy.1 i) ?_,fun i hi => by simp [hx.2 i hi,hy.2 i hi]⟩
    have hi := congrFun he i
    rwa [report_eval h,report_eval h] at hi
  obtain ⟨d,hd⟩ := one_more P (hidden h hf hm) can legal hs w.clear
  refine ⟨d,fun x hr hf => ?_⟩
  obtain ⟨t,ht⟩ := (rare_iff h x hg).mp hr
  exact hd _ ⟨t,hf,ht⟩

omit [Fintype D] in
theorem probe_secants {J : Type} (P : Vec D →ₗ[ℝ] Vec J) (W : Vec J →ₗ[ℝ] Vec D)
    (x y : Vec D) (same : (probe P W).code x = (probe P W).code y) : x-y ∈ P.ker := by
  rw [LinearMap.mem_ker,map_sub,sub_eq_zero]
  exact same

end
end WhiteBox
