import WeakToStrong.Greedy
import WeakToStrong.Game

/-!
The matrix saddle is exact even against arbitrary randomized learners. Avoid
an illicit exchange of a minimum with an average: first choose a worst world
for the entire chain of cuts of a proposed learner, then round its linear
payoff *against those same worlds* to one cut.
-/
noncomputable section
open Finset
namespace WeakToStrong
variable {X : Type} [Fintype X] [DecidableEq X]

private def supp (p : X → ℝ) := univ.filter fun i => 0 < p i

omit [DecidableEq X] in
@[simp] private theorem mem_supp {p : X → ℝ} {i : X} : i ∈ supp p ↔ 0 < p i := by
  simp [supp]

/-- One of a policy's nested cuts always matches or beats its linear payoff. -/
theorem cut_round (p c : X → ℝ) (hp : Policy p) :
    ∃ s, Upper p s ∧ (∀ i ∈ s, 0 < p i) ∧ (∑ i, p i * c i) ≤ ∑ i, hard s i * c i := by
  by_cases hs : (supp p).Nonempty
  · obtain ⟨x, hx, hmin⟩ := (supp p).exists_min_image p hs
    have hm := mem_supp.mp hx
    have hcut : Upper p (supp p) := by
      intro i hi j hj
      exact lt_of_le_of_lt (not_lt.mp (mt mem_supp.mpr hj)) (mem_supp.mp hi)
    rcases (hp x).2.eq_or_lt with he | he
    · refine ⟨supp p, hcut, fun _ h => mem_supp.mp h, le_of_eq (sum_congr rfl fun i _ => ?_)⟩
      by_cases hi : i ∈ supp p
      · rw [hard, if_pos hi, le_antisymm (hp i).2 (he ▸ hmin i hi)]
      · have hz := le_antisymm (not_lt.mp (mt mem_supp.mpr hi)) (hp i).1
        rw [hard, if_neg hi, hz]
    let q := fun i => max 0 ((p i - p x) / (1 - p x))
    have hd := sub_pos.mpr he
    have hq : Policy q := fun i => ⟨le_max_left _ _, max_le zero_le_one
      ((div_le_iff₀ hd).2 (by linarith [(hp i).2]))⟩
    have mono {i j} (h : p i ≤ p j) : q i ≤ q j :=
      max_le_max le_rfl (div_le_div_of_nonneg_right (sub_le_sub_right h _) hd.le)
    have hsub : supp q ⊂ supp p := by
      refine ⟨fun i hi => mem_supp.mpr ?_, fun h => ?_⟩
      · by_contra! hn
        have ht := mono (i := i) (j := x) (hn.trans hm.le)
        have hz : q x = 0 := by simp [q]
        exact (mem_supp.mp hi).not_ge (ht.trans_eq hz)
      · have hxx := mem_supp.mp (h hx)
        simp [q] at hxx
    obtain ⟨s, hu, hpos, hs'⟩ := cut_round q c hq
    have hus : Upper p s := by
      intro i hi j hj
      exact lt_of_not_ge fun h => (hu i hi j hj).not_ge (mono h)
    have mix (i) : p i = p x * hard (supp p) i + (1 - p x) * q i := by
      by_cases hi : i ∈ supp p
      · have hne := div_nonneg (sub_nonneg.mpr (hmin i hi)) hd.le
        rw [hard, if_pos hi, show q i = _ from max_eq_right hne,
          mul_div_cancel₀ _ hd.ne']
        ring
      · have hz := le_antisymm (not_lt.mp (mt mem_supp.mpr hi)) (hp i).1
        have hne := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hz.le.trans hm.le)) hd.le
        rw [hard, if_neg hi, show q i = _ from max_eq_left hne, hz]
        ring
    have dot : (∑ i, p i * c i) = p x * (∑ i, hard (supp p) i * c i) +
        (1 - p x) * (∑ i, q i * c i) := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by
        conv_lhs => rw [mix i]
        ring
    rcases le_total (∑ i, hard (supp p) i * c i) (∑ i, hard s i * c i) with h | h
    · refine ⟨s, hus, fun i hi => mem_supp.mp (hsub.1 (mem_supp.mpr (hpos i hi))), ?_⟩
      linarith [mul_le_mul_of_nonneg_left h hm.le, mul_le_mul_of_nonneg_left hs' hd.le]
    · refine ⟨supp p, hcut, fun _ h => mem_supp.mp h, ?_⟩
      linarith [mul_le_mul_of_nonneg_left (hs'.trans h) hd.le]
  · have hz (i) : p i = 0 := le_antisymm (not_lt.mp fun h => hs ⟨i, mem_supp.mpr h⟩) (hp i).1
    exact ⟨∅, by simp [Upper], by simp, by simp [hz, hard]⟩
termination_by (supp p).card
decreasing_by exact card_lt_card hsub

namespace Design
variable (D : Design X)

/-- Arbitrary output restrictions, e.g. a regularized weak ERM version set. -/
def HardBeats (H A : Finset (Finset X)) : Prop :=
  ∃ s ∈ A, ∀ z, D.Compatible H z → 0 < D.gain (hard s) z

/-- Exact hard threshold at any demanded gain, with equality handled strictly. -/
theorem hard_iff (H : Finset (Finset X)) (s : Finset X) (t : ℝ) :
    (∀ z, D.Compatible H z → t < D.gain (hard s) z) ↔
      ∀ h ∈ D.centers H, t < D.score s h := by
  constructor
  · intro ok h hh
    obtain ⟨hh', hf⟩ := D.mem_centers.mp hh
    obtain ⟨z, hz, he⟩ := D.hard_attainment s hf
    exact (ok z ⟨h, hh', hz⟩).trans_eq he
  · rintro ok z ⟨h, hh, hz⟩
    exact (ok h (D.mem_centers.mpr ⟨hh, hz.bounds.1⟩)).trans_le (hz.score_le s)

/-- For teachers at least as good as a fair coin, the two capacity terms
cannot turn a nonpositive Hamming margin into a positive gain. -/
theorem hard_radius_iff (H A : Finset (Finset X)) (half : D.hi ≤ 1 / 2) :
    D.HardBeats H A ↔ ∃ s ∈ A, ∀ h ∈ D.centers H, D.dist s h + D.δ < D.base h := by
  unfold HardBeats
  simp_rw [D.hard_iff]
  refine exists_congr fun s => and_congr_right fun _ => forall_congr' fun h =>
    forall_congr' fun hh => ?_
  have hf := (D.mem_centers.mp hh).2
  have he : D.base h ≤ D.hi := max_le D.ordered (by linarith [hf.2])
  rw [score, lt_max_iff, lt_max_iff]
  constructor
  · rintro (h₁ | h₂ | h₃)
    · linarith [mass_nonneg D.nonneg s]
    · linarith [D.mass_le_one s]
    · linarith
  · intro h₁
    exact .inr (.inr (by linarith))

/-- In the exact-error case the threshold is one open Hamming ball. -/
theorem exact_error_radius_iff (H A : Finset (Finset X)) (hex : D.lo = D.hi)
    (half : D.hi ≤ 1 / 2) :
    D.HardBeats H A ↔ ∃ s ∈ A, ∀ h ∈ D.centers H, D.dist s h < D.lo - D.δ := by
  rw [D.hard_radius_iff H A half]
  refine exists_congr fun s => and_congr_right fun _ => forall_congr' fun h =>
    forall_congr' fun hh => ?_
  have hf := (D.mem_centers.mp hh).2
  rw [base, max_eq_left (by linarith [hf.2] : mass D.w h - D.δ ≤ D.lo)]
  constructor <;> intro <;> linarith

variable {J : Type} [Fintype J]

/-- Mix the available hard students, indexed by `J`. -/
def mix (row : J → Finset X) (r : J → ℝ) (i : X) := avg r (fun j => hard (row j) i)

omit [Fintype X] in
theorem policy_mix (row : J → Finset X) {r : J → ℝ} (hr : r ∈ stdSimplex ℝ J) :
    Policy (mix row r) := fun i => ⟨le_avg hr (fun j => (policy_hard (row j) i).1),
      avg_le hr (fun j => (policy_hard (row j) i).2)⟩

theorem gain_mix (row : J → Finset X) (r : J → ℝ) (z : X → ℝ) :
    D.gain (mix row r) z = avg r (fun j => D.gain (hard (row j)) z) := by
  simp only [gain_dot, mix, avg, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

/-- Positive-level cuts, including the empty cut. Forced zeroes never need flipping. -/
def Cuts {I : Type} (row : I → Finset X) (p : X → ℝ) : Prop :=
  ∀ s, Upper p s → (∀ i ∈ s, 0 < p i) → ∃ j, row j = s

omit [DecidableEq X] in
theorem mean_gain {I : Type} [Fintype I] (a : I → ℝ) (p : X → ℝ) (z : I → X → ℝ) :
    avg a (fun i => D.gain p (z i)) = ∑ x, p x * avg a (fun i => 2 * z i x - D.w x) := by
  simp only [gain_dot, avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_congr rfl fun i _ => by ring

/-- `C` is a fixed, nonempty, observed family of feasible anchors. -/
def matrix (C : Finset (Finset X)) (s : Finset X) (h : ↥C) : ℝ := D.score s h.val

/-- An adversary certificate over anchors defeats *all* randomized policies.
The response is a single compatible population, not a mixture across anchors. -/
theorem dual_converse {I : Type} (row : I → Finset X) {H : Finset (Finset X)} [Nonempty ↥(D.centers H)]
    (a : ↥(D.centers H) → ℝ) (ha : a ∈ stdSimplex ℝ _)
    {v : ℝ} (upper : ∀ j, avg a (D.matrix (D.centers H) (row j)) ≤ v)
    (p : X → ℝ) (hp : Policy p) (hc : Cuts row p) :
    ∃ z, D.Compatible H z ∧ D.gain p z ≤ v := by
  have attain (i : ↥(D.centers H)) := D.chain_attainment p (D.mem_centers.mp i.property).2
  choose z hz _ hcut using attain
  obtain ⟨s, hs, hpos, hr⟩ := cut_round p (fun x => avg a (fun i => 2 * z i x - D.w x)) hp
  rw [← D.mean_gain, ← D.mean_gain] at hr
  have eq : (fun i => D.gain (hard s) (z i)) = D.matrix (D.centers H) s :=
    funext fun i => hcut i s hs
  obtain ⟨j, rfl⟩ := hc s hs hpos
  rw [eq] at hr
  obtain ⟨i, hi⟩ := exists_le_avg ha (fun i => D.gain p (z i))
  exact ⟨z i, ⟨i.val, (D.mem_centers.mp i.property).1, hz i⟩, hi.trans (hr.trans (upper j))⟩

/-- The operational definition quantifies over every randomized binary learner
seeing the same weak observation. This definition mentions no matrix. -/
def Value (H : Finset (Finset X)) (v : ℝ) : Prop :=
  (∃ p, Policy p ∧ ∀ z, D.Compatible H z → v ≤ D.gain p z) ∧
  (∀ p, Policy p → ∃ z, D.Compatible H z ∧ D.gain p z ≤ v)

/-- The same hard matrix certifies a realizable learner and an obstruction
for every policy whose positive cuts are realizable. -/
theorem restricted_saddle (row : J → Finset X) {H : Finset (Finset X)}
    [Nonempty ↥(D.centers H)] {v : ℝ} {r a}
    (cert : Saddle (fun j => D.matrix (D.centers H) (row j)) v r a) :
    (∀ z, D.Compatible H z → v ≤ D.gain (mix row r) z) ∧
    (∀ p, Policy p → Cuts row p → ∃ z, D.Compatible H z ∧ D.gain p z ≤ v) := by
  refine ⟨?_, D.dual_converse row a cert.nature cert.upper⟩
  rintro z ⟨h, hh, hz⟩
  rw [gain_mix]
  exact (cert.lower ⟨h, D.mem_centers.mpr ⟨hh, hz.bounds.1⟩⟩).trans
    (avg_mono cert.learner (fun j => hz.score_le (row j)))

theorem saddle_value {H : Finset (Finset X)} [Nonempty ↥(D.centers H)]
    {v : ℝ} {r a} (cert : Saddle (D.matrix (D.centers H)) v r a) : D.Value H v := by
  obtain ⟨hl, hu⟩ := D.restricted_saddle id (H := H) cert
  exact ⟨⟨_, policy_mix id cert.learner, hl⟩, fun p hp => hu p hp fun s _ _ => ⟨s, rfl⟩⟩

theorem minimax (H : Finset (Finset X)) (ne : (D.centers H).Nonempty) :
    ∃ v r a, Saddle (D.matrix (D.centers H)) v r a ∧ D.Value H v := by
  let _ : Nonempty ↥(D.centers H) := ne.to_subtype
  obtain ⟨v, r, a, cert⟩ := finite_saddle (D.matrix (D.centers H))
  exact ⟨v, r, a, cert, D.saddle_value cert⟩

variable {D} {H : Finset (Finset X)} {v : ℝ}

theorem Value.unique (hv : D.Value H v) {u : ℝ} (hu : D.Value H u) : v = u := by
  obtain ⟨p, hp, hl⟩ := hv.1
  obtain ⟨q, hq, hl'⟩ := hu.1
  obtain ⟨z, hz, h⟩ := hu.2 p hp
  obtain ⟨z', hz', h'⟩ := hv.2 q hq
  exact le_antisymm ((hl z hz).trans h) ((hl' z' hz').trans h')

theorem Value.nonneg (hv : D.Value H v) : 0 ≤ v := by
  obtain ⟨z, _, h⟩ := hv.2 _ (policy_hard ∅)
  simpa [gain_hard, mass] using h

theorem Value.beats_iff (hv : D.Value H v) (t : ℝ) :
    (∃ p, Policy p ∧ ∀ z, D.Compatible H z → t < D.gain p z) ↔ t < v := by
  constructor
  · rintro ⟨p, hp, win⟩
    obtain ⟨z, hz, h⟩ := hv.2 p hp
    exact (win z hz).trans_le h
  · intro h
    obtain ⟨p, hp, hl⟩ := hv.1
    exact ⟨p, hp, fun z hz => h.trans_le (hl z hz)⟩

/-- Exact PGR sign, using the known-to-exist clean anchor as the ceiling. -/
theorem Value.pgr_iff (hv : D.Value H v) (gap : D.δ < D.lo) :
    (∃ p, Policy p ∧ ∀ h ∈ H, ∀ z, D.World h z → 0 < D.pgr p z (D.risk (hard h) z)) ↔
      0 < v := by
  rw [← hv.beats_iff]
  constructor
  · rintro ⟨p, hp, win⟩
    refine ⟨p, hp, ?_⟩
    rintro z ⟨h, hh, hz⟩
    exact (D.pgr_positive_iff p z (hz.positive_gap gap)).mp (win h hh z hz)
  · rintro ⟨p, hp, win⟩
    exact ⟨p, hp, fun h hh z hz =>
      (D.pgr_positive_iff p z (hz.positive_gap gap)).mpr (win z ⟨h, hh, hz⟩)⟩

/-- A collapse certificate is a distribution over clean anchors with every
observable disagreement row priced at most zero. -/
theorem collapse_iff (D : Design X) (H : Finset (Finset X)) (ne : (D.centers H).Nonempty) :
    (∀ p, Policy p → ∃ z, D.Compatible H z ∧ D.gain p z ≤ 0) ↔
      ∃ a ∈ stdSimplex ℝ ↥(D.centers H), ∀ s, avg a (D.matrix (D.centers H) s) ≤ 0 := by
  let _ : Nonempty ↥(D.centers H) := ne.to_subtype
  constructor
  · intro hc
    obtain ⟨u, r, a, cert, hv⟩ := D.minimax H ne
    obtain ⟨p, hp, win⟩ := hv.1
    obtain ⟨z, hz, h⟩ := hc p hp
    exact ⟨a, cert.nature, fun s => (cert.upper s).trans ((win z hz).trans h)⟩
  · rintro ⟨a, ha, h⟩
    exact fun p hp => D.dual_converse id a ha h p hp fun s _ _ => ⟨s, rfl⟩

end Design
end WeakToStrong
