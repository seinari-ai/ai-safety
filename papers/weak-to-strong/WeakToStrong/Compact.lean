import WeakToStrong.Threshold

/-!
A second, compact form of the learner's problem. Each viable anchor needs
two scalar prices and one positive-part term per atom. Prove attainment by
threshold fills rather than assuming linear programming duality.
-/
noncomputable section
open Finset
namespace WeakToStrong
variable {X : Type} [Fintype X] [DecidableEq X]

/-- Cost of putting `z` units of teacher error where the learner flips with
probabilities `p`. -/
def cost (p z : X → ℝ) (s : Finset X) := mass (fun i => p i * z i) s

def rebate (p w : X → ℝ) (s : Finset X) (r : ℝ) :=
  mass (fun i => w i * max 0 (r - p i)) s

/-- Complementarity at a marginal price restricted to one block. -/
structure Priced (p w z : X → ℝ) (s : Finset X) (r : ℝ) : Prop where
  low : ∀ i ∈ s, p i < r → z i = w i
  high : ∀ i ∈ s, r < p i → z i = 0

omit [Fintype X] [DecidableEq X] in
theorem price_bound (p w z : X → ℝ) (s : Finset X) (r : ℝ)
    (hn : ∀ i, 0 ≤ z i) (hw : ∀ i, z i ≤ w i) :
    r * mass z s - rebate p w s r ≤ cost p z s := by
  unfold rebate cost mass
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_le_sum fun i _ => ?_
  rcases le_total (p i) r with h | h
  · rw [max_eq_right (sub_nonneg.mpr h)]
    linarith [mul_le_mul_of_nonneg_right (hw i) (sub_nonneg.mpr h)]
  · rw [max_eq_left (sub_nonpos.mpr h)]
    linarith [mul_le_mul_of_nonneg_right h (hn i)]

omit [Fintype X] [DecidableEq X] in
theorem Priced.exact_cost {p w z : X → ℝ} {s : Finset X} {r : ℝ} (h : Priced p w z s r) :
    cost p z s = r * mass z s - rebate p w s r := by
  unfold rebate cost mass
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  change p i * z i = r * z i - w i * max 0 (r - p i)
  rcases lt_trichotomy (p i) r with he | he | he
  · rw [h.low i hi he, max_eq_right (sub_nonneg.mpr he.le)]; ring
  · rw [he, sub_self, max_self]; ring
  · rw [h.high i hi he, max_eq_left (sub_nonpos.mpr he.le)]; ring

omit [Fintype X] [DecidableEq X] in
private theorem price_order {p w z v : X → ℝ} {s : Finset X} {r t : ℝ}
    (hz : Priced p w z s r) (hv : Priced p w v s t) (hme : mass z s < mass v s)
    (hvcap : ∀ i ∈ s, v i ≤ w i) (hznn : ∀ i ∈ s, 0 ≤ z i) : r ≤ t := by
  by_contra! h
  apply hme.not_ge
  refine sum_le_sum fun i hi => ?_
  rcases lt_or_ge (p i) r with he | he
  · rw [hz.low i hi he]
    exact hvcap i hi
  · rw [hv.high i hi (h.trans_le he)]
    exact hznn i hi

private theorem block_fill (p w : X → ℝ) (hp : Policy p) (hw : ∀ i, 0 ≤ w i)
    (s : Finset X) {b : ℝ} (hb : 0 ≤ b) (hc : b ≤ mass w s) :
    ∃ z r, (∀ i, 0 ≤ z i) ∧ (∀ i, z i ≤ w i) ∧ mass z s = b ∧
      Priced p w z s r ∧ 0 ≤ r ∧ r ≤ 1 := by
  let a := fun i => if i ∈ s then w i else 0
  have ha (i) : 0 ≤ a i := by unfold a; split; exact hw _; exact le_rfl
  have ham : mass a univ = mass w s := by simp [mass, a, sum_ite_mem]
  obtain ⟨z, r, hf, he, hr⟩ := threshold_fill p a ha hb (hc.trans_eq ham.symm)
  have hz : mass z sᶜ = 0 := by
    apply sum_eq_zero
    intro i hi
    have hu := hf.cap i
    rw [show a i = 0 from if_neg (mem_compl.mp hi)] at hu
    exact le_antisymm hu (hf.nonneg i)
  refine ⟨z, r, hf.nonneg, fun i => (hf.cap i).trans ?_, by linarith [partition z s],
    ⟨fun i hi hl => (hf.low i hl).trans (if_pos hi), fun i _ => hf.high i⟩, hr hp⟩
  unfold a
  split; exact le_rfl; exact hw _

namespace Design
variable (D : Design X)

/-- For fixed prices the learner maximizes a concave, piecewise-linear payoff. -/
def quote (p : X → ℝ) (h : Finset X) (t u : ℝ) : ℝ :=
  2 * (t * D.base h - (t - u) * D.outside h - rebate p D.w h t - rebate p D.w hᶜ u) -
    cost p D.w univ

private theorem gain_cost (p z : X → ℝ) (h : Finset X) :
    D.gain p z = 2 * (cost p z h + cost p z hᶜ) - cost p D.w univ := by
  unfold cost
  rw [partition, gain_dot]
  unfold mass
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by ring

variable {D} {h : Finset X} {z : X → ℝ}

/-- Sound for the entire interval, even when actual weak error exceeds `base`. -/
theorem World.quote_le (hz : D.World h z) (p : X → ℝ) {t u : ℝ} (hu : 0 ≤ u) (hut : u ≤ t) :
    D.quote p h t u ≤ D.gain p z := by
  have hnear := hz.near
  rw [risk_hard] at hnear
  have hout : 2 * (mass z hᶜ - D.outside h) ≤ mass z univ - D.base h := by
    unfold outside
    linarith [partition z h]
  have hz' := mul_le_mul_of_nonneg_left hout (sub_nonneg.mpr hut)
  have hb := mul_le_mul_of_nonneg_left hz.bounds.2 (add_nonneg (hu.trans hut) hu)
  rw [quote, gain_cost _ _ _ h]
  linarith only [hz', hb, congrArg (fun x => t * x) (partition z h),
    price_bound p D.w z h t hz.nonneg hz.cap, price_bound p D.w z hᶜ u hz.nonneg hz.cap]

private theorem priced_world (hf : D.feasible h) {p : X → ℝ} (hp : Policy p) :
    ∃ z t u, D.World h z ∧ 0 ≤ u ∧ u ≤ t ∧ t ≤ 1 ∧
      Priced p D.w z h t ∧ Priced p D.w z hᶜ u ∧ mass z univ = D.base h ∧
      (u = t ∨ mass z hᶜ = D.outside h) := by
  obtain ⟨hl, he, hq, hsum⟩ := D.base_bounds hf
  obtain ⟨v, r, hv, hvb, hr⟩ := threshold_fill p D.w D.nonneg (D.lo_nonneg.trans hl)
    ((he.trans D.hi_le).trans_eq D.total.symm)
  have side (s : Finset X) : Priced p D.w v s r :=
    ⟨fun i _ => hv.low i, fun i _ => hv.high i⟩
  have world (y : X → ℝ) (hn : ∀ i, 0 ≤ y i) (hc : ∀ i, y i ≤ D.w i)
      (hb : mass y univ = D.base h) (ho : mass y hᶜ ≤ D.outside h) : D.World h y := by
    refine ⟨hn, hc, hl.trans_eq hb.symm, hb.le.trans he, ?_⟩
    rw [risk_hard]
    unfold outside at ho
    linarith [partition y h]
  rcases le_or_gt (mass v hᶜ) (D.outside h) with hh | hh
  · exact ⟨v, r, r, world v hv.nonneg hv.cap hvb hh, (hr hp).1, le_rfl, (hr hp).2,
      side h, side hᶜ, hvb, .inl rfl⟩
  have hleft : mass v h < D.base h - D.outside h := by linarith [partition v h]
  obtain ⟨x, t, hx, hxc, hxm, hxt, _, ht⟩ := block_fill p D.w hp D.nonneg h
    ((mass_nonneg hv.nonneg h).trans hleft.le) (by linarith : D.base h - D.outside h ≤ mass D.w h)
  obtain ⟨y, u, hy, hyc, hym, hyu, hu, _⟩ := block_fill p D.w hp D.nonneg hᶜ hq
    (hh.le.trans (mass_le hv.cap hᶜ))
  have hrt := price_order (side h) hxt (hleft.trans_eq hxm.symm)
    (fun i _ => hxc i) (fun i _ => hv.nonneg i)
  have hur := price_order hyu (side hᶜ) (hym.trans_lt hh)
    (fun i _ => hv.cap i) (fun i _ => hy i)
  let z := fun i => if i ∈ h then x i else y i
  have zh : mass z h = mass x h := sum_congr rfl fun i hi => if_pos hi
  have zo : mass z hᶜ = mass y hᶜ := sum_congr rfl fun i hi => if_neg (mem_compl.mp hi)
  have zm : mass z univ = D.base h := by linarith [partition z h]
  have zc : mass z hᶜ = D.outside h := zo.trans hym
  refine ⟨z, t, u, world z ?_ ?_ zm zc.le, hu, hur.trans hrt, ht,
    ⟨fun i hi hl => (if_pos hi).trans (hxt.low i hi hl),
     fun i hi hl => (if_pos hi).trans (hxt.high i hi hl)⟩,
    ⟨fun i hi hl => (if_neg (mem_compl.mp hi)).trans (hyu.low i hi hl),
     fun i hi hl => (if_neg (mem_compl.mp hi)).trans (hyu.high i hi hl)⟩, zm, .inr zc⟩
  · intro i; unfold z; split; exact hx _; exact hy _
  · intro i; unfold z; split; exact hxc _; exact hyc _

/-- The two prices attain an exact worst-world gain, including quota ties. -/
theorem compact_attainment (hf : D.feasible h) {p : X → ℝ} (hp : Policy p) :
    ∃ z t u, D.World h z ∧ 0 ≤ u ∧ u ≤ t ∧ t ≤ 1 ∧ D.gain p z = D.quote p h t u := by
  obtain ⟨y, t, u, hw, hu, hut, ht, hi, ho, hb, hq⟩ := priced_world hf hp
  refine ⟨y, t, u, hw, hu, hut, ht, ?_⟩
  rw [gain_cost _ _ _ h, hi.exact_cost, ho.exact_cost, quote, ← hb, ← partition y h]
  rcases hq with e | e <;> rw [e] <;> ring

/-- Exact compact learner-side test. Each anchor uses two prices; each rebate
uses one hinge per atom. This avoids enumerating the power set of X. -/
theorem compact_iff (D : Design X) (H : Finset (Finset X)) {p : X → ℝ} (hp : Policy p)
    (v : ℝ) : (∀ z, D.Compatible H z → v ≤ D.gain p z) ↔
      ∀ h ∈ D.centers H, ∃ t u, 0 ≤ u ∧ u ≤ t ∧ t ≤ 1 ∧ v ≤ D.quote p h t u := by
  constructor
  · intro win h hh
    obtain ⟨hm, hf⟩ := D.mem_centers.mp hh
    obtain ⟨y, t, u, hy, hu, hut, ht, he⟩ := compact_attainment hf hp
    exact ⟨t, u, hu, hut, ht, (win y ⟨h, hm, hy⟩).trans_eq he⟩
  · rintro prices y ⟨h, hm, hy⟩
    obtain ⟨t, u, hu, hut, _, he⟩ := prices h (D.mem_centers.mpr ⟨hm, hy.bounds.1⟩)
    exact he.trans (hy.quote_le p hu hut)

end Design
end WeakToStrong
