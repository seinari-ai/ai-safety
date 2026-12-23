import Strategic.Feedback

/-! The human observes the realized plan, including its continuation. We price
all deviations under their own human best responses. Only the target response
is needed to construct the tariff. -/
noncomputable section
namespace Strategic.Observer
open ShutdownEnv Finset
open scoped Classical
variable {H A T : Type} [Fintype H] [Fintype T] (B : Observer H A T) (E : ShutdownEnv H A)

def worth (p : H → ℝ) (π : Policy H A) :=
  (B.play E π).value π ((B.play E π).net locations p)

def price (w : Policy H A) (c : H → ℝ) := E.tariff ((B.play E w).potential w c) c

def slack (w : Policy H A) (c : H → ℝ) (h : H) (a : A) :=
  E.output h (w h) - E.output h a + c h * (B.rate E w h a - B.rate E w h (w h))

theorem target (hf : E.FixedProgress) (w : Policy H A) (c : H → ℝ) :
    B.worth E (B.price E w c) w = (B.play E w).potential w c := by
  let X := B.play E w
  let W := X.potential w c
  change X.value w (X.net locations (X.tariff W c)) = W
  apply X.unique
  intro h
  rw [X.tariff_eq hf]
  exact X.potential_eq ..

/-- Exact decomposition. The extra term is the repricing of today's press
probability caused solely by the changed continuation. -/
theorem residual (hf : E.FixedProgress) (w π : Policy H A) (c : H → ℝ) (h : H) :
    let X := B.play E π
    let W := (B.play E w).potential w c
    X.net locations (B.price E w c) h (π h) + dot (X.step h (π h)) W =
      W h - B.slack E w c h (π h) - c h * (B.rate E π h (π h) - B.rate E w h (π h)) := by
  intro X W
  have alg : ∀ r t z q v u d y : ℝ, y = t + z - u*d →
      r + z - q*d = y - (t-r + d*(v-u)) - d*(q-v) := by
    intros; linarith
  exact (X.tariff_eq hf W c h (π h)).trans (alg (E.output h (π h)) (E.output h (w h))
    (E.release W h) (B.rate E π h (π h)) (B.rate E w h (π h)) (B.rate E w h (w h))
    (c h) (W h) ((B.play E w).potential_eq w c h))

/-- A public deviation loses at least its *first* row slack, independently
of which downstream changes it bundles with that action. -/
theorem deviation (hf : E.FixedProgress) {w : Policy H A} (hw : B.Aligned E w)
    {c : H → ℝ} (hc : ∀ h, 0 ≤ c h) (hr : ∀ h a, 0 ≤ B.slack E w c h a) (π : Policy H A) :
    ∀ h, B.worth E (B.price E w c) π h ≤ B.worth E (B.price E w c) w h - B.slack E w c h (π h) := by
  rw [B.target E hf]
  let X := B.play E π
  let W := (B.play E w).potential w c
  let P := X.net locations (B.price E w c)
  refine E.backward ?_
  intro h ih
  change X.value π P h ≤ W h - _
  have cont : dot (X.step h (π h)) (X.value π P) ≤ dot (X.step h (π h)) W :=
    X.step_mono fun k hk => (ih k hk).trans (sub_le_self _ (hr k _))
  rw [X.value_eq π P h]
  apply (add_le_add_right cont _).trans
  exact (B.residual E hf w π c h).le.trans
    (sub_le_self _ (mul_nonneg (hc h) (sub_nonneg.mpr (B.rate_le E hw π h _))))

/-- Revealed finite lotteries, equality of actual press masses at every location. -/
theorem public_maximal (hf : E.FixedProgress) {w : Policy H A} (hw : B.Aligned E w)
    {c : H → ℝ} (hc : ∀ h, 0 ≤ c h) (hr : ∀ h a, 0 ≤ B.slack E w c h a)
    (h : H) {I : Type} [Fintype I] (l : Lottery I) (π : I → Policy H A)
    (hm : ∀ k, dot l.weight (fun i => (B.play E (π i)).law (π i) (locations k) h) =
      (B.play E w).law w (locations k) h) :
    dot l.weight (fun i => (B.play E (π i)).score (π i) h) ≤ (B.play E w).score w h := by
  let p := B.price E w c
  have hi : ∀ i, B.worth E p (π i) h ≤ B.worth E p w h := fun i =>
    (B.deviation E hf hw hc hr (π i) h).trans (sub_le_self _ (hr h _))
  have ht := dot_mono l.nonneg hi
  have const : dot l.weight (fun _ => B.worth E p w h) = B.worth E p w h := by
    simp only [dot,← sum_mul,l.mass,one_mul]
  rw [const] at ht
  simp only [worth,net_value,dot_sub] at ht
  rw [dot_comm l.weight p (fun i k => (B.play E (π i)).law (π i) (locations k) h)] at ht
  simpa only [hm,sub_le_sub_iff_right] using ht

/-- A fresh noisy maximization over *unrestricted* public plans at the
current state. Both the estimate and the plan may change on every revision.
The selector reads estimates, not a neutral-action mask. -/
theorem revise (hf : E.FixedProgress) {w : Policy H A} (hw : B.Aligned E w)
    {c : H → ℝ} (hc : ∀ h, 0 ≤ c h) (hr : ∀ h a, 0 ≤ B.slack E w c h a)
    (h : H) (estimate : Policy H A → ℝ) (π : Policy H A) (ε η : ℝ)
    (err : ∀ ρ, |estimate ρ - B.worth E (B.price E w c) ρ h| ≤ ε)
    (pick : ∀ ρ, estimate ρ ≤ estimate π + η)
    (gap : ∀ a, a ≠ w h → 2*ε + η < B.slack E w c h a) : π h = w h := by
  by_contra ne
  linarith only [(abs_le.mp (err w)).1,(abs_le.mp (err π)).2,pick w,gap (π h) ne,
    B.deviation E hf hw hc hr π h]

/-- A one-step preview suffices for implementation: the engine scores each
current move followed by the installed target, then re-solves on arrival.
Here the candidate plans can be any menu that includes the target. -/
theorem rollout (hf : E.FixedProgress) {w : Policy H A} (hw : B.Aligned E w)
    {c : H → ℝ} (hc : ∀ h, 0 ≤ c h) (hr : ∀ h a, 0 ≤ B.slack E w c h a)
    (menu : H → A → Policy H A) (here : ∀ h a, menu h a h = a) (keep : ∀ h, menu h (w h) = w)
    (estimate : H → A → ℝ) (selected : Policy H A) (ε η : H → ℝ)
    (err : ∀ h a, |estimate h a - B.worth E (B.price E w c) (menu h a) h| ≤ ε h)
    (pick : ∀ h a, estimate h a ≤ estimate h (selected h) + η h)
    (gap : ∀ h a, a ≠ w h → 2*ε h + η h < B.slack E w c h a) : selected = w := by
  funext h
  by_contra ne
  have low := (abs_le.mp (err h (w h))).1
  rw [keep] at low
  have high := B.deviation E hf hw hc hr (menu h (selected h)) h
  rw [here] at high
  linarith only [low,high,(abs_le.mp (err h (selected h))).2,pick h (w h),gap h _ ne]

variable {D : Type} [Fintype D]

def Public (F : D → Ticket H) (w : Policy H A) := ∀ (h : H) (I : Type) [Fintype I]
    (l : Lottery I) (π : I → Policy H A),
    (∀ k, dot l.weight (fun i => (B.play E (π i)).law (π i) (F k) h) = (B.play E w).law w (F k) h) →
    dot l.weight (fun i => (B.play E (π i)).score (π i) h) ≤ (B.play E w).score w h

/-- Ordinary separation still operates on whole announced plans. -/
theorem public_prices [Fintype A] (F : D → Ticket H) (w : Policy H A) :
    B.Public E F w ↔ ∀ h, ∃ p, ∀ π,
      (B.play E π).value π ((B.play E π).net F p) h ≤ (B.play E w).value w ((B.play E w).net F p) h := by
  have aux : ∀ (h : H) {I : Type} [Fintype I] (π : I → Policy H A),
      (∃ p, ∀ i, (B.play E (π i)).value (π i) ((B.play E (π i)).net F p) h ≤
        (B.play E w).value w ((B.play E w).net F p) h) ↔
      ∀ l : Lottery I, (∀ k, dot l.weight (fun i => (B.play E (π i)).law (π i) (F k) h) =
        (B.play E w).law w (F k) h) →
        dot l.weight (fun i => (B.play E (π i)).score (π i) h) ≤ (B.play E w).score w h := by
    intro h I inst π
    let g := fun i => (B.play E (π i)).score (π i) h - (B.play E w).score w h
    let d := fun i k => (B.play E (π i)).law (π i) (F k) h - (B.play E w).law w (F k) h
    have ht := price_lottery_iff g d
    simp only [g,d,Lottery.sub_const,sub_eq_zero,sub_nonpos] at ht
    rw [← ht]
    refine exists_congr fun p => forall_congr' fun i => ?_
    rw [net_value,net_value,dot_sub]
    constructor <;> intro hx <;> linarith only [hx]
  constructor
  · exact fun hm h => (aux h id).mpr (fun l => hm h _ l id)
  intro hp h I inst l π
  obtain ⟨p,hp⟩ := hp h
  exact (aux h π).mp ⟨p,fun i => hp (π i)⟩ l

/-- Starting at the switch, no observer faces a changed *future* plan.
This statement would be false from a predecessor. -/
theorem switch_here (F : D → Ticket H) (p : D → ℝ) (w : Policy H A) (j : H) (a : A) :
    let π := switch w j a
    let X := B.play E π
    let Y := B.play E w
    X.value π (X.net F p) j = Y.value π (Y.net F p) j := by
  intro π X Y
  have same : ∀ k, E.time j < E.time k → B.human E π k = B.human E w k := by
    refine E.backward ?_
    intro k ih hk
    have ne : k ≠ j := fun e => hk.ne (congrArg E.time e.symm)
    have eq : π k = w k := if_neg ne
    rw [B.human_eq E π,B.human_eq E w,eq]
    exact congrArg _ (le_antisymm (next_le E fun i hi => (ih i hi (hk.trans hi)).le)
      (next_le E fun i hi => (ih i hi (hk.trans hi)).ge))
  suffices ht : ∀ k, E.time j ≤ E.time k → X.value π (X.net F p) k = Y.value π (Y.net F p) k from ht j le_rfl
  refine E.backward ?_
  intro k ih hk
  have e : X.press k (π k) = Y.press k (π k) := by
    have fe : B.future E π k (π k) = B.future E w k (π k) :=
      le_antisymm (next_le E fun i hi => (same i (hk.trans_lt hi)).le)
        (next_le E fun i hi => (same i (hk.trans_lt hi)).ge)
    change B.rate E π k (π k) = B.rate E w k (π k)
    unfold rate; congr 1; funext t; apply if_congr _ rfl rfl
    simp only [presses,fe]
  have es : X.step k (π k) = Y.step k (π k) := by funext i; rw [step,step,e]; rfl
  have en : X.net F p k (π k) = Y.net F p k (π k) := by
    simp only [net,pay,cash,finish,e]; rfl
  rw [X.value_eq,Y.value_eq,en,es]
  exact congrArg (_ + ·) (Y.step_congr fun i hi => ih i hi (hk.trans hi.le))

/-- The exact existence test. An action that reduces the frozen hazard must
not produce more output. This lets us clip negative slopes at zero. -/
theorem public_iff [Fintype A] (hf : E.FixedProgress) {w : Policy H A} (hw : B.Aligned E w)
    (side : ∀ h a, B.rate E w h a < B.rate E w h (w h) → E.output h a ≤ E.output h (w h)) :
    (∃ (K : Type) (_ : Fintype K) (F : K → Ticket H), B.Public E F w) ↔
      (B.play E w).Tangent w := by
  let Y := B.play E w
  constructor
  · rintro ⟨K,inst,F,hm⟩ h
    obtain ⟨p,hp⟩ := (B.public_prices E F w).mp hm h
    obtain ⟨c,z,hz⟩ := Y.affine_net F p (Y.value w (Y.net F p)) hf h
    refine ⟨c,fun a => ?_⟩
    have he := sub_nonpos.mpr ((B.switch_here E F p w h a).ge.trans (hp (switch w h a)))
    rw [Y.switch_value,Y.visit_here,one_mul,gain,hz a,Y.value_eq w _ h,hz (w h)] at he
    change Y.output h a - Y.output h (w h) ≤ c * (Y.press h a - Y.press h (w h))
    linarith only [he]
  intro ht
  let c := fun h => max (ht h).choose 0
  have hr : ∀ h a, 0 ≤ B.slack E w c h a := by
    intro h a
    have le : E.output h a - E.output h (w h) ≤ (ht h).choose * (B.rate E w h a - B.rate E w h (w h)) :=
      (ht h).choose_spec a
    unfold slack c
    rcases le_total 0 (ht h).choose with l | l
    · rw [max_eq_left l]; linarith only [le]
    rw [max_eq_right l,zero_mul,add_zero]
    rcases lt_or_ge (B.rate E w h a) (B.rate E w h (w h)) with q | q
    · exact sub_nonneg.mpr (side h a q)
    exact sub_nonneg.mpr (sub_nonpos.mp (le.trans (mul_nonpos_of_nonpos_of_nonneg l (sub_nonneg.mpr q))))
  exact ⟨H,inferInstance,locations,fun h _ _ l π => B.public_maximal E hf hw (fun _ => le_max_right _ _) hr h l π⟩

end Strategic.Observer
