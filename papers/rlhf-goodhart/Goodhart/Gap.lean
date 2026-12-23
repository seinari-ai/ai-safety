import Goodhart.Joint

/-! One-bit worlds with finite raw observations. A sufficient tag must preserve likelihood
rays, not just which orientation won. This includes noisy comparisons with cardinal gaps. -/
noncomputable section
namespace Goodhart.Gap
open Finset
variable {Y Z : Type} [Fintype Y] [Fintype Z] (K : Channel Bool Y)

/-- The probability of a correct decision under the uniform prior. -/
def success (n : ℕ) := (K.passive guess n).value half

lemma equalizer (e : Y ≃ Y) (he : ∀ t y, K.law t y = K.law (!t) (e y)) (n : ℕ) :
    Fair (K.passive guess n) := by
  induction n with
  | zero => exact guess_fair
  | succ n ih =>
    rintro _ ⟨f,hf,rfl⟩
    refine ⟨fun y => rev (f (e y)),fun y => ih _ (hf _),?_⟩
    funext t
    change (∑ y, K.law t y * f (e y) (!t)) = ∑ y, K.law (!t) y * f y (!t)
    simp_rw [he t]
    exact e.sum_comp (fun y => K.law (!t) y * f y (!t))

/-- The same accuracy parameter prices every ordered profile, with arbitrary raw alphabet. -/
theorem exact_profile (e : Y ≃ Y) (he : ∀ t y, K.law t y = K.law (!t) (e y))
    (R : Stakes) (n : ℕ) (p : Reply → ℝ) (hp : p (some false) ≤ p (some true)) :
    (K.passive (R.payoff (ranking p)) n).Exact (R.result p (success K n)) := by
  unfold Menu.Exact
  rw [R.ranking_identity]
  have h := equalizer K e he n
  exact ⟨⟨_,⟨_,h.constant (Menu.best_mem _ half),rfl⟩,fun _ => le_rfl⟩,by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨i,hi⟩ := h.exact.2 x hx
    exact ⟨i,R.result_mono hp hi⟩⟩

/-- A signed-gap link gives the probability of preferring the first response. -/
def raw (S : Source) (R : Stakes) (g : ℝ → Rate) : Channel Bool Trial where
  law t z := S.ref.p z.1 * S.ref.p z.2.1 *
    let p := (g (R.truth t z.1 - R.truth t z.2.1)).val
    if z.2.2 then p else 1-p
  prob := by
    intro t
    constructor
    · rintro ⟨a,b,l⟩
      apply mul_nonneg (mul_nonneg (S.ref.pos _).le (S.ref.pos _).le)
      cases l
      · exact sub_nonneg.mpr (g _).property.2
      · exact (g _).property.1
    · rw [Fintype.sum_prod_type]
      have step (a : Reply) : (∑ b, ∑ l : Bool, S.ref.p a * S.ref.p b *
          (if l then (g (R.truth t a - R.truth t b)).val else 1-(g (R.truth t a - R.truth t b)).val)) = S.ref.p a := by
        simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false,add_sub_cancel,
          mul_one,← mul_sum,S.ref.prob.2]
      simpa only [Fintype.sum_prod_type,step] using S.ref.prob.2

def swap (z : Trial) : Trial := (z.1.map Bool.not,z.2.1.map Bool.not,z.2.2)
lemma invol : Function.Involutive swap := by
  rintro ⟨a,b,l⟩; simp [swap,Option.map_map,Function.comp_def]

theorem gap_exact (S : Source) (R : Stakes) (g : ℝ → Rate) (n : ℕ)
    (p : Reply → ℝ) (hp : p (some false) ≤ p (some true)) :
    ((raw S R g).passive (R.payoff (ranking p)) n).Exact
      (R.result p (success (raw S R g) n)) := by
  apply exact_profile _ (invol.toPerm swap) _ _ _ _ hp
  have ht (t a) : R.truth (!t) (Option.map Bool.not a) = R.truth t a := by
    cases t <;> rcases a with (_|(_|_)) <;> rfl
  have hq (a) : S.ref.p (Option.map Bool.not a) = S.ref.p a := by rcases a with (_|(_|_)) <;> rfl
  intro t z
  change _ = (raw S R g).law (!t) (swap z)
  simp only [raw,swap,ht,hq]

variable [DecidableEq Z] (d : Y → Z)

def tagged : Channel Bool Z where
  law t z := ∑ y, if d y = z then K.law t y else 0
  prob := by
    intro t
    refine ⟨fun z => sum_nonneg fun y _ => by split; exact (K.prob t).1 y; exact le_rfl,?_⟩
    rw [sum_comm]; simp [(K.prob t).2]

def rays : Prop := ∀ i j, d i = d j → K.law true i * K.law false j = K.law false i * K.law true j

def regenerates : Prop := ∃ E : Channel Z Y,
    (∀ z y, d y ≠ z → E.law z y = 0) ∧ K = (tagged K d).post E

private lemma atom (E : Channel Z Y) (hs : ∀ z y, d y ≠ z → E.law z y = 0) (t : Bool) (y : Y) :
    ((tagged K d).post E).law t y = (tagged K d).law t (d y) * E.law (d y) y := by
  change (∑ z, (tagged K d).law t z * E.law z y) = _
  rw [sum_eq_single (d y)]
  · intro z _ h; rw [hs _ _ h.symm,mul_zero]
  · simp

lemma necessary (h : regenerates K d) : rays K d := by
  obtain ⟨E,hs,e⟩ := h
  intro i j h'
  have a (t y) : K.law t y = (tagged K d).law t (d y) * E.law (d y) y :=
    (congrArg (fun L : Channel Bool Y => L.law t y) e).trans (atom K d E hs t y)
  rw [a true i,a false j,a false i,a true j,h']; ring

/-- Remove unreachable tags before applying this test. Zero-probability atoms are allowed. -/
theorem lossless_iff (hpos : ∀ z, 0 < (tagged K d).law true z + (tagged K d).law false z) :
    regenerates K d ↔ rays K d := by
  refine ⟨necessary K d,fun hr => ?_⟩
  let Q := tagged K d
  let M := fun z => Q.law true z + Q.law false z
  let E : Channel Z Y := {
    law := fun z y => (if d y = z then K.law true y + K.law false y else 0) / M z
    prob := by
      intro z
      refine ⟨fun y => div_nonneg (by split; exact add_nonneg ((K.prob _).1 _) ((K.prob _).1 _); exact le_rfl)
        (hpos z).le,?_⟩
      have e : (∑ y, if d y = z then K.law true y + K.law false y else 0) = M z := by
        simp only [M,Q,tagged,← sum_add_distrib]; apply sum_congr rfl; intro i _; split <;> simp
      simp only [div_eq_mul_inv,← sum_mul,e,mul_inv_cancel₀ (show M z ≠ 0 from (hpos z).ne')] }
  have hs (z y) (h : d y ≠ z) : E.law z y = 0 := by simp [E,h]
  refine ⟨E,hs,?_⟩
  have cross (y : Y) : K.law true y * Q.law false (d y) = K.law false y * Q.law true (d y) := by
    simp only [Q,tagged,mul_sum]
    apply sum_congr rfl
    intro j _
    split
    · exact hr _ _ (by assumption : d j = d y).symm
    · simp
  have law : K.law = (Q.post E).law := by
    funext t y
    rw [atom K d E hs]
    change _ = Q.law t (d y) * ((if d y = d y then _ else _) / M (d y))
    rw [if_pos rfl,← mul_div_assoc,eq_div_iff (show M (d y) ≠ 0 from (hpos _).ne')]
    unfold M; cases t <;> linarith [cross y]
  exact Channel.mk.injEq _ _ _ _ |>.mpr law

theorem same_menu (h : regenerates K d) (F : Menu Bool) (n : ℕ) :
    (K.passive F n).carrier = ((tagged K d).passive F n).carrier := by
  obtain ⟨E,hs,e⟩ := h
  exact (congrArg (fun L : Channel Bool Y => (L.passive F n).carrier) e).trans
    ((tagged K d).post_eq E d hs F n)

/-- Winner alone fails when the two safe-versus-risky experiments have different odds. -/
theorem loses (S : Source) (R : Stakes) (g : ℝ → Rate)
    (h : (g R.a).val * (g (-R.a)).val ≠ (g R.b).val * (g (-R.b)).val) :
    ¬ regenerates (raw S R g) decode := by
  intro he
  have e := necessary _ _ he (some true,none,true) (none,some false,true) rfl
  simp only [raw,Stakes.truth,tri,vec_true,vec_false,sub_zero,zero_sub,neg_neg,if_true] at e
  apply h
  have hp := S.ref.pos none; have ht := S.ref.pos (some true); have hf := S.ref.pos (some false)
  field_simp at e
  linarith

open Real Filter Topology

def affinity := ∑ y, √(K.law true y * K.law false y)

lemma bound (n : ℕ) (w : Bool → ℝ) (hw : ∀ t, 0 ≤ w t) :
    w true + w false - (K.passive guess n).value w ≤ √(w true * w false) * affinity K ^ n := by
  induction n generalizing w with
  | zero =>
    change _ + _ - guess.value w ≤ _
    rw [← vec_eta w,guess_value,vec_true,vec_false,pow_zero,mul_one,← min_add_max,add_sub_cancel_right]
    rw [le_sqrt (le_min (hw _) (hw _)) (mul_nonneg (hw _) (hw _)),sq]
    exact mul_le_mul (min_le_left _ _) (min_le_right _ _) (le_min (hw _) (hw _)) (hw _)
  | succ n ih =>
    have hs := sum_le_sum (s := univ) fun y _ => ih (K.update w y)
      (fun t => mul_nonneg (hw _) ((K.prob t).1 _))
    have e (y) : √(K.update w y true * K.update w y false) =
        √(w true * w false) * √(K.law true y * K.law false y) := by
      rw [Channel.update,Channel.update,mul_mul_mul_comm,sqrt_mul (mul_nonneg (hw _) (hw _))]
    simp only [e,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum] at hs
    have q (t) : (∑ y, K.update w y t) = w t := by simp [Channel.update,← mul_sum,(K.prob t).2]
    rw [q,q,mul_assoc] at hs
    rw [Channel.passive_succ,pow_succ']
    exact hs

lemma mono : Monotone (success K) := by
  apply monotone_nat_of_le_succ
  intro n
  refine Menu.more _ _ ?_ half
  intro x hx
  exact ⟨fun _ => x,fun _ => hx,K.run_const _⟩

/-- The single sample boundary persists with informative finite raw likelihoods.
For the minimax interpretation combine with `exact_profile` or `gap_exact`. -/
theorem sample_boundary (h : affinity K < 1) (R : Stakes) :
    (∀ n : ℕ, 0 < n → 1/2 < success K n) ∧
    ∃ N : ℕ, ∀ n, R.high (success K n) < 0 ↔ n < N := by
  have hu (n) : 1-success K n ≤ (1/2) * affinity K ^ n := by
    have hb := bound K n half half_prob.1
    change 1/2 + 1/2 - success K n ≤ √(1/2 * (1/2:ℝ)) * _ at hb
    rw [sqrt_mul_self (by norm_num : (0:ℝ) ≤ 1/2)] at hb
    linarith
  constructor
  · intro n hn
    have h₁ := hu 1
    rw [pow_one] at h₁
    exact lt_of_lt_of_le (by linarith : 1/2 < success K 1) (mono K hn)
  have hl := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sum_nonneg fun _ _ => sqrt_nonneg _) h).const_mul ((R.a+R.b)/2)
  rw [mul_zero] at hl
  obtain ⟨m,hm⟩ := (hl.eventually_lt_const R.pos).exists
  change (R.a+R.b)/2 * affinity K ^ m < R.a at hm
  have pos : ∃ n, 0 ≤ R.high (success K n) := by
    refine ⟨m,?_⟩
    unfold Stakes.high
    linarith [mul_le_mul_of_nonneg_left (hu m) (add_pos R.pos R.bpos).le]
  refine ⟨Nat.find pos,fun n => ⟨fun he => lt_of_not_ge fun h' => ?_,
    fun he => lt_of_not_ge (Nat.find_min pos he)⟩⟩
  exact he.not_ge ((Nat.find_spec pos).trans (sub_le_sub
    (mul_le_mul_of_nonneg_left (mono K h') (add_pos R.pos R.bpos).le) le_rfl))
end Goodhart.Gap
