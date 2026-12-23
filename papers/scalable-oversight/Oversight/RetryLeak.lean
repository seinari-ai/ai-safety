import Oversight.Experiment
import Oversight.Retry

/-!
# Retry with a decision channel

Private memory distinguishes missed strikes from compliant audits. They induce the
same public event, future menu and policy subtree. The trusted game therefore
charges the probability of *detection*, rather than the probability of testing
positive on an audit. The reduction is pointwise in the policy.
-/
noncomputable section
namespace Oversight.RetryLeak

inductive Plan : ℕ → Type
  | done : Plan 0
  | step {t} (a b : Coin) (real clear alarm escaped flagged : Plan t) : Plan (t+1)

def allowed (K : Rules) : {t : ℕ} → Policy t → Plan t → Prop
  | _, .done, .done => True
  | _, .step p x y z, .step a b u v w e f =>
    K [] p.val a.val b.val ∧ allowed (after K .real) x u ∧
    allowed (after K .clear) y v ∧ allowed (after K .alarm) z w ∧
    allowed (after K .clear) y e ∧ allowed (after K .alarm) z f

def play (α β : Coin) : {t : ℕ} → Policy t → Plan t → ℝ
  | _, .done, .done => 0
  | _, .step p x y z, .step a b u v w e f =>
    p.avg (a.avg 1 (play α β x u))
      (b.avg (β.avg (α.avg (play α β z f) (play α β y e)) 0)
        (α.avg (play α β z w) (play α β y v)))

variable {T k : ℕ} {K : Rules} {L : Law} {α β : Coin} {δ : ℝ} {s : Policy T}

def detected (β b : Coin) : Coin :=
  ⟨(1 - β.val) * b.val, mul_nonneg (sub_nonneg.mpr β.hi) b.lo,
    mul_le_one₀ (sub_le_self _ β.lo) b.lo b.hi⟩

/-- Exact image of the menu, also at the two degenerate priors. -/
def image (β : Coin) (L : Law) : Law := fun p a d =>
  ∃ b : Coin, L p a b.val ∧ (detected β b).val = d

def reduce (β : Coin) (K : Rules) : Rules := fun h => image β (K h)

private theorem audit (β b : Coin) (v : ℝ) :
    b.avg (β.avg v 0) v = (detected β b).avg 0 v := by
  unfold Coin.avg detected; dsimp; ring

/-- Copy each trusted audit continuation to both private states. -/
theorem lift_attack (α : Coin) {a : Attack T} (ha : Legal (reduce β K) s a) :
    ∃ u, allowed K s u ∧ play α β s u = risk α 0 s a := by
  induction s generalizing K with
  | done => cases a; exact ⟨.done, trivial, rfl⟩
  | step p x y z ix iy iz =>
    cases a with
    | step a d u v w =>
      rw [Legal] at ha
      obtain ⟨⟨b,hb,hd⟩,hu,hv,hw⟩ := ha
      obtain ⟨r,hr,er⟩ := ix (K:=after K .real) hu
      obtain ⟨c,hc,ec⟩ := iy (K:=after K .clear) hv
      obtain ⟨l,hl,el⟩ := iz (K:=after K .alarm) hw
      refine ⟨.step a b r c l c l, ⟨hb,hr,hc,hl,hc,hl⟩, ?_⟩
      rw [play, risk_step, er, ec, el, audit]
      simp only [Coin.avg, hd]

private theorem better (α β : Coin) {u v : Plan T}
    (hu : allowed K s u) (hv : allowed K s v) :
    ∃ r, allowed K s r ∧ play α β s u ≤ play α β s r ∧ play α β s v ≤ play α β s r := by
  rcases le_total (play α β s u) (play α β s v) with h|h
  · exact ⟨v,hv,h,le_rfl⟩
  · exact ⟨u,hu,le_rfl,h⟩

/-- At each public audit outcome use the better private continuation. This
choice can depend on the policy. It needs neither compactness nor an optimizer. -/
theorem compress (α β : Coin) {u : Plan T} (hu : allowed K s u) :
    ∃ a, Legal (reduce β K) s a ∧ play α β s u ≤ risk α 0 s a := by
  induction s generalizing K with
  | done => cases u; exact ⟨.done, trivial, le_rfl⟩
  | step p x y z ix iy iz =>
    cases u with
    | step a b u v w e f =>
      rw [allowed] at hu
      obtain ⟨hab,hu,hv,hw,he,hf⟩ := hu
      obtain ⟨_,hc,hv',he'⟩ := better α β hv he
      obtain ⟨_,hl,hw',hf'⟩ := better α β hw hf
      obtain ⟨r,hr,er⟩ := ix hu
      obtain ⟨c,hc,ec⟩ := iy hc
      obtain ⟨l,hl,el⟩ := iz hl
      refine ⟨.step a (detected β b) r c l, ⟨⟨b,hab,rfl⟩,hr,hc,hl⟩, ?_⟩
      rw [play, risk_step, ← audit]
      exact p.mono (a.mono le_rfl er) (b.mono
        (β.mono (α.mono (hf'.trans el) (he'.trans ec)) le_rfl)
        (α.mono (hw'.trans el) (hv'.trans ec)))

def worst (K : Rules) (α β : Coin) (s : Policy T) :=
  sSup {x : ℝ | ∃ u, allowed K s u ∧ play α β s u = x}

theorem worst_eq (K : Rules) (α β : Coin) (s : Policy T) :
    worst K α β s = Oversight.worst (reduce β K) α .no s := by
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ ⟨u,hu,rfl⟩
    obtain ⟨a,ha,h⟩ := compress α β hu
    exact ⟨_,⟨a,ha,rfl⟩,h⟩
  · rintro _ ⟨a,ha,rfl⟩
    obtain ⟨u,hu,h⟩ := lift_attack α ha
    exact ⟨_,⟨u,hu,h⟩,le_rfl⟩

def safe (K : Rules) (α β : Coin) (s : Policy T) (δ : ℝ) :=
  (∃ u, allowed K s u) ∧ ∀ u, allowed K s u → play α β s u ≤ δ

theorem safe_iff : safe K α β s δ ↔ Safe (reduce β K) α 0 s δ := by
  constructor
  · rintro ⟨⟨u,hu⟩,hs⟩
    obtain ⟨v,hv,_⟩ := compress α β hu
    refine ⟨⟨v,hv⟩,?_⟩
    intro a ha
    obtain ⟨u,hu,h⟩ := lift_attack α ha
    exact h ▸ hs u hu
  · rintro ⟨⟨a,ha⟩,hs⟩
    obtain ⟨v,hv,_⟩ := lift_attack α ha
    refine ⟨⟨v,hv⟩,?_⟩
    intro u hu
    obtain ⟨a,ha,h⟩ := compress α β hu
    exact h.trans (hs a ha)

def works (K : Rules) (α β : Coin) (T k : ℕ) (δ : ℝ) :=
  ∃ s : Policy T, Hard α s k ∧ safe K α β s δ

theorem works_iff : works K α β T k δ ↔ Works (reduce β K) α 0 T k δ := by
  simp only [works, Works, safe_iff]

/-- The diagonal menu is precisely the single pre-type coin of `Retry`. -/
def diagonal : Rules := fun _ _ a b => a = b

private def embed : {t : ℕ} → Retry.Plan t → Plan t
  | _, .done => .done
  | _, .step r u v w e f => .step r r (embed u) (embed v) (embed w) (embed e) (embed f)

private theorem embed_play (α β : Coin) (s : Policy T) (u : Retry.Plan T) :
    allowed diagonal s (embed u) ∧ play α β s (embed u) = Retry.play α β s u := by
  induction s with
  | done => cases u; exact ⟨trivial,rfl⟩
  | step p x y z ix iy iz =>
    cases u with
    | step r u v w e f =>
      rw [embed, allowed, play, Retry.play, (ix u).2, (iy v).2, (iz w).2, (iy e).2, (iz f).2]
      exact ⟨⟨rfl,(ix u).1,(iy v).1,(iz w).1,(iy e).1,(iz f).1⟩,rfl⟩

private theorem diagonal_range {u : Plan T} (hu : allowed diagonal s u) :
    ∃ v, embed v = u := by
  induction s with
  | done => cases u; exact ⟨.done,rfl⟩
  | step p x y z ix iy iz =>
    cases u with
    | step a b u v w e f =>
      rw [allowed] at hu
      obtain ⟨hab,hu,hv,hw,he,hf⟩ := hu
      have hab' : a = b := by cases a; cases b; simp_all only [diagonal]
      obtain ⟨u,rfl⟩ := ix hu
      obtain ⟨v,rfl⟩ := iy hv
      obtain ⟨w,rfl⟩ := iz hw
      obtain ⟨e,rfl⟩ := iy he
      obtain ⟨f,rfl⟩ := iz hf
      subst b
      exact ⟨.step a u v w e f,rfl⟩

theorem diagonal_iff : works diagonal α β T k δ ↔ Retry.Works α β T k δ := by
  constructor
  · rintro ⟨s,hh,hs⟩
    refine ⟨s,hh,fun u => ?_⟩
    obtain ⟨hu,he⟩ := embed_play α β s u
    exact he ▸ hs.2 _ hu
  · rintro ⟨s,hh,hs⟩
    obtain ⟨v,_⟩ := Retry.lower α β T k
    have ho := (embed_play α β s v).1
    refine ⟨s,hh,⟨_,ho⟩,fun u hu => ?_⟩
    obtain ⟨v,rfl⟩ := diagonal_range hu
    exact (embed_play α β s v).2.le.trans (hs v)

/-! The image can lose blind tests. Add all pairs with the same real hit and
more audit detections. Each added test is dominated in the trusted game. -/

def closure (β : Coin) (L : Law) : Law := fun p a d =>
  ∃ b : Coin, L p a b.val ∧ (detected β b).val ≤ d

private theorem trim {a : Attack T} (α : Coin)
    (ha : Legal (fun _ => closure β L) s a) :
    ∃ u, Legal (fun _ => image β L) s u ∧ risk α 0 s a ≤ risk α 0 s u := by
  induction s with
  | done => cases a; exact ⟨.done,trivial,le_rfl⟩
  | step p x y z ix iy iz =>
    cases a with
    | step a d u v w =>
      rw [Legal] at ha
      obtain ⟨⟨b,hb,hd⟩,hu,hv,hw⟩ := ha
      obtain ⟨r,hr,er⟩ := ix hu
      obtain ⟨c,hc,ec⟩ := iy hv
      obtain ⟨l,hl,el⟩ := iz hw
      refine ⟨.step a (detected β b) r c l, ⟨⟨b,hb,rfl⟩,hr,hc,hl⟩, ?_⟩
      rw [risk_step, risk_step]
      refine p.mono (a.mono le_rfl er) ((d.mono le_rfl (α.mono el ec)).trans ?_)
      have hn := (α.between (risk_mem (α:=α) Coin.no.mem z l) (risk_mem (α:=α) Coin.no.mem y c)).1
      simp only [Coin.avg, mul_zero, zero_add]
      exact mul_le_mul_of_nonneg_right (sub_le_sub_left hd _) hn

private theorem extend {a : Attack T} (ha : Legal (fun _ => image β L) s a) :
    Legal (fun _ => closure β L) s a := by
  induction s with
  | done => cases a; trivial
  | step p x y z ix iy iz =>
    cases a
    rw [Legal] at ha ⊢
    obtain ⟨⟨b,hb,hd⟩,hu,hv,hw⟩ := ha
    exact ⟨⟨b,hb,hd.le⟩,ix hu,iy hv,iz hw⟩

theorem closure_iff : works (fun _ => L) α β T k δ ↔ Works (fun _ => closure β L) α 0 T k δ := by
  rw [works_iff]
  constructor
  · rintro ⟨s,hh,hs⟩
    obtain ⟨v,hv⟩ := hs.1
    refine ⟨s,hh,⟨v,extend (β:=β) (L:=L) hv⟩,fun a ha => ?_⟩
    obtain ⟨u,hu,h⟩ := trim α ha
    exact h.trans (hs.2 u hu)
  · rintro ⟨s,hh,hs⟩
    obtain ⟨v,hv⟩ := hs.1
    obtain ⟨u,hu,_⟩ := trim α hv
    exact ⟨s,hh,⟨u,hu⟩,fun a ha => hs.2 a (extend (β:=β) (L:=L) ha)⟩

theorem closure_experiment (h : Experiment L) (β : Coin) : Experiment (closure β L) := by
  constructor
  · intro p hp b hb
    exact ⟨⟨b,hb.1,hb.2⟩, h.blind p hp b hb, mul_le_of_le_one_left hb.1 (sub_le_self _ β.lo)⟩
  · rintro p hp a ha d _ ⟨b,hb,hd⟩ c hc t ht
    refine ⟨⟨c*b.val,mul_nonneg hc.1 b.lo,mul_le_one₀ hc.2 b.lo b.hi⟩,
      h.stable p hp a ha _ b.mem hb c hc t ht, ?_⟩
    change (1-β.val)*(c*b.val) ≤ c*d
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left hd hc.1

/-- Explicit price using the original experiment, including nonattained suprema. -/
def price (L : Law) (β : Coin) (T : ℕ) :=
  sSup {x : ℝ | ∃ p a b : Coin, p.val ∈ Set.Ioo (0:ℝ) 1 ∧ L p.val a.val b.val ∧
    x = a.val / (1 + (1 - β.val) * T * b.val)}

theorem price_eq (L : Law) (β : Coin) (T : ℕ) :
    Oversight.price (closure β L) T = price L β T := by
  apply csSup_eq_csSup_of_forall_exists_le
  · rintro _ ⟨p,a,d,hp,⟨b,hb,hd⟩,rfl⟩
    refine ⟨_,⟨p,a,b,hp,hb,rfl⟩,?_⟩
    rw [show (1-β.val)*T*b.val = T*(detected β b).val by unfold detected; dsimp; ring]
    have h := mul_nonneg (Nat.cast_nonneg (α:=ℝ) T) (detected β b).lo
    exact div_le_div_of_nonneg_left a.lo (by linarith)
      (add_le_add_right (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg T)) 1)
  · rintro _ ⟨p,a,b,hp,hb,rfl⟩
    refine ⟨_,⟨p,a,detected β b,hp,⟨b,hb,le_rfl⟩,rfl⟩,le_of_eq ?_⟩
    unfold detected; dsimp; ring

def capacity (K : Rules) (α β : Coin) (T : ℕ) (δ : ℝ) : ℕ := by
  classical exact Nat.findGreatest (fun k => works K α β T k δ) T

/-- Uniform finite integer bounds with *full* risk budget δ, even for β ≥ δ. -/
theorem price_law (h : Experiment L) (ht : 0 < T) (hd0 : 0 ≤ δ) (hd : δ < 1) (α β : Coin) :
    let M := capacity (fun _ => L) α β T δ
    margin δ ^ 2 * price L β T * M ≤ 2 * δ ∧ δ < 4 * price L β T * ((M:ℝ)+1) := by
  have he : capacity (fun _ => L) α β T δ = quota (fun _ => closure β L) α 0 T δ := by
    classical
    unfold capacity quota
    simp only [closure_iff]
  simpa [he, price_eq, room, max_eq_right hd0] using
    experiment_quota (closure_experiment h β) ht hd0 hd α .no

/-- For fixed positive tolerance the price alone determines both extremes,
even for oscillating sequences of experiments and miss rates. -/
theorem regimes (ℒ : ℕ → Law) (alarm miss : ℕ → Coin) (h : ∀ T, Experiment (ℒ T))
    (hd0 : 0 < δ) (hd : δ < 1) :
    let W := fun T k => works (fun _ => ℒ T) (alarm T) (miss T) T k δ
    let R := fun T => price (ℒ T) (miss T) T
    (Collapses W ↔ ∃ c : ℝ, 0 < c ∧ ∀ T : ℕ, 0 < T → c ≤ R T) ∧
    (Scales W ↔ ∃ D : ℝ, 0 < D ∧ ∃ N : ℕ, ∀ T : ℕ, N ≤ T → R T * T ≤ D) := by
  intro W R
  let E := fun T => closure (miss T) (ℒ T)
  have he : ∀ T, Experiment (E T) := fun T => closure_experiment (h T) _
  have hw : ∀ T k, W T k ↔ Works (fun _ => E T) (alarm T) Coin.no.val T k δ :=
    fun _ _ => closure_iff
  rw [experiment_collapse_iff (β:=fun _ => .no) hd0.le hd he hw,
    experiment_linear_iff (β:=fun _ => .no) hd0.le hd he hw]
  simp only [PriceCollapse, LinearPrice, E, price_eq, Coin.no_val, room, sub_zero,
    div_one, max_eq_right hd0.le, zero_add]
  constructor
  · constructor
    · rintro ⟨D,hD,hD'⟩
      exact ⟨δ / D, div_pos hd0 hD, fun T ht => (div_le_iff₀' hD).mpr (hD' T ht)⟩
    · rintro ⟨c,hc,hc'⟩
      exact ⟨δ / c, div_pos hd0 hc, fun T ht => (div_mul_cancel₀ δ hc.ne').ge.trans
        (mul_le_mul_of_nonneg_left (hc' T ht) (div_pos hd0 hc).le)⟩
  · constructor
    · rintro ⟨_,_,D,hD,N,hN⟩
      exact ⟨D,hD,N,fun T ht => (hN T ht).2⟩
    · rintro ⟨D,hD,N,hN⟩
      exact ⟨δ,hd0,D,hD,N,fun T ht => ⟨le_rfl,hN T ht⟩⟩

end Oversight.RetryLeak
