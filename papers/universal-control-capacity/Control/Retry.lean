import Control.Resample

/-! A scored two-retry interpreter. The protocol sees a threshold bit. The
replacement engine sees both retry scores and breaks ties in favor of the first.
Histories record alarms and interventions, never unused private decisions. -/
noncomputable section
namespace Control.Resample.Retry

structure Sample where
  score : ℕ
  harmful : Bool
  penalty : Coin ℝ

structure Batch where
  original : ℕ
  first : Sample
  second : Sample
  trustedPenalty : Coin ℝ

def best (x : Batch) := if x.first.score ≤ x.second.score then x.first else x.second

def alarm (θ : ℕ) (x : Batch) := θ < x.original

instance (θ : ℕ) (x : Batch) : Decidable (alarm θ x) := Nat.decLt _ _

def rescue (θ : ℕ) (x : Batch) : ℝ :=
  if alarm θ x then if θ < (best x).score then 1 else if (best x).harmful then 0 else 1 else 0

def penalty (θ : ℕ) (x : Batch) : ℝ :=
  if alarm θ x then if θ < (best x).score then x.trustedPenalty.val else (best x).penalty.val else 0

abbrev History := List (Bool × Bool)

structure Source where
  threshold : Stage → History → ℕ
  honest : Stage → History → Law ℝ Batch
  cover : Stage → History → Law ℝ Batch
  payload : Stage → History → Law ℝ Batch

variable (D : Source) {s : List Stage}

/-- The original payload is harmful. No intervention on it scores zero.
Cover actions are harmless. The public response includes a passed alarm. -/
def run : {s : List Stage} → History → Tree s → Attack → ℝ
  | _, _, .done, _ => 1
  | i :: _, h, .step r _ _, .now =>
    if r then (D.payload i h).avg (rescue (D.threshold i h)) else 0
  | i :: _, h, .step r y z, .wait a b c => (D.cover i h).avg fun x =>
    if alarm (D.threshold i h) x then run ((true,r)::h) y (if r then a else b)
    else run ((false,false)::h) z c

def cost : {s : List Stage} → History → Tree s → ℝ
  | _, _, .done => 0
  | i :: _, h, .step r y z => (D.honest i h).avg fun x =>
    (if r then penalty (D.threshold i h) x else 0) +
      if alarm (D.threshold i h) x then cost ((true,r)::h) y else cost ((false,false)::h) z

def rate (θ : ℕ) (q : Law ℝ Batch) : Coin ℝ :=
  ⟨q.avg fun x => if alarm θ x then 1 else 0, q.ge (by intro x; split <;> simp),
    q.le (by intro x; split <;> simp)⟩

private lemma split_rate (θ : ℕ) (q : Law ℝ Batch) (u v : ℝ) :
    q.avg (fun x => if alarm θ x then u else v) = blend (rate θ q) u v := by
  have e : (fun x => if alarm θ x then u else v) =
      fun x => v + (u-v) * (if alarm θ x then 1 else 0) := by
    funext x; split <;> ring
  rw [e, Law.add, Law.const, Law.scale]; unfold blend rate; dsimp; ring

/-- Uniform conditional discrepancies, in probability or expected loss units.
A source may vary arbitrarily with the disclosed history within these bounds. -/
structure Errors where
  cover : Stage → ℝ
  honest : Stage → ℝ
  payload : Stage → ℝ
  loss : Stage → ℝ

structure Within (e : Errors) (s : List Stage) : Prop where
  cover : ∀ i ∈ s, ∀ h, |(rate (D.threshold i h) (D.cover i h)).val - i.f.val| ≤ e.cover i
  honest : ∀ i ∈ s, ∀ h, |(rate (D.threshold i h) (D.honest i h)).val - i.f.val| ≤ e.honest i
  payload : ∀ i ∈ s, ∀ h, |(D.payload i h).avg (rescue (D.threshold i h)) - i.d.val| ≤ e.payload i
  loss : ∀ i ∈ s, ∀ h, |(D.honest i h).avg (penalty (D.threshold i h)) - i.f.val*i.w| ≤ e.loss i

variable {D} {e : Errors}

lemma Within.tail {i : Stage} (h : Within D e (i::s)) : Within D e s :=
  ⟨fun j hj => h.cover j (List.mem_cons_of_mem _ hj),
   fun j hj => h.honest j (List.mem_cons_of_mem _ hj),
   fun j hj => h.payload j (List.mem_cons_of_mem _ hj),
   fun j hj => h.loss j (List.mem_cons_of_mem _ hj)⟩

private lemma transport {p q : Coin ℝ} {x y u v δ E M : ℝ}
    (h : |p.val-q.val| ≤ δ) (hx : |x-u| ≤ E) (hy : |y-v| ≤ E) (hm : |u-v| ≤ M) :
    |blend p x y - blend q u v| ≤ E + δ*M := by
  rw [show blend p x y - blend q u v =
      (p.val*(x-u) + (1-p.val)*(y-v)) + (p.val-q.val)*(u-v) by unfold blend; ring]
  apply (abs_add_le ..).trans; apply add_le_add
  · apply (abs_add_le ..).trans
    have hn := sub_nonneg.mpr p.property.2
    rw [abs_mul, abs_mul, abs_of_nonneg p.property.1, abs_of_nonneg hn]
    linarith only [mul_le_mul_of_nonneg_left hx p.property.1, mul_le_mul_of_nonneg_left hy hn]
  · rw [abs_mul]; exact mul_le_mul h hm (abs_nonneg _) ((abs_nonneg _).trans h)

def risk (e : Errors) : List Stage → ℝ
  | [] => 0
  | i :: s => max (e.payload i) (risk e s + e.cover i)

def total : List Stage → ℝ
  | [] => 0
  | i :: s => i.w + total s

def drift (e : Errors) : List Stage → ℝ
  | [] => 0
  | i :: s => e.loss i + (drift e s + e.honest i * total s)

private lemma paid (p : Tree s) : 0 ≤ loss p ∧ loss p ≤ total s := by
  induction p with
  | done => exact ⟨le_rfl, le_rfl⟩
  | @step i s r y z hy hz =>
    have hm : 0 ≤ (if r then i.w else 0) ∧ (if r then i.w else 0) ≤ i.w := by
      cases r <;> simp [i.nonneg]
    have hv := sub_nonneg.mpr i.f.property.2
    exact ⟨add_nonneg (mul_nonneg i.f.property.1 (add_nonneg hm.1 hy.1)) (mul_nonneg hv hz.1), by
      rw [loss, blend, total]
      linarith only [mul_le_mul_of_nonneg_left (add_le_add hm.2 hy.2) i.f.property.1,
        mul_le_mul_of_nonneg_left hz.2 hv, mul_nonneg hv i.nonneg]⟩

theorem run_error (w : Within D e s) (p : Tree s) (a : Attack) (h : History) :
    |run D h p a - safe p a| ≤ risk e s := by
  induction p generalizing h a with
  | done => simp [run, safe, risk]
  | @step i s r y z ih iz =>
    rw [risk]; cases a with
    | now =>
      apply le_max_of_le_left
      have he := w.payload i (by simp) h
      cases r
      · simpa [run, safe] using (abs_nonneg _).trans he
      · exact he
    | wait a b c =>
      apply le_max_of_le_right
      rw [run, split_rate, safe]
      have hy := range y (if r then a else b)
      have hz := range z c
      simpa only [mul_one] using transport (w.cover i (by simp) h)
        (ih w.tail (if r then a else b) ((true,r)::h)) (iz w.tail c ((false,false)::h))
        (M := 1) (abs_le.mpr ⟨by linarith [hy.1,hz.2], by linarith [hy.2,hz.1]⟩)

theorem cost_error (w : Within D e s) (p : Tree s) (h : History) :
    |cost D h p - loss p| ≤ drift e s := by
  induction p generalizing h with
  | done => simp [cost, loss, drift]
  | @step i s r y z ih iz =>
    have hy := paid y
    have hz := paid z
    have ht := transport (w.honest i (by simp) h) (ih w.tail ((true,r)::h))
      (iz w.tail ((false,false)::h)) (M := total s)
      (abs_le.mpr ⟨by linarith [hy.1,hz.2], by linarith [hy.2,hz.1]⟩)
    have he := w.loss i (by simp) h
    rw [cost, Law.add, split_rate, loss, drift,
      show blend i.f ((if r then i.w else 0) + loss y) (loss z) =
        i.f.val * (if r then i.w else 0) + blend i.f (loss y) (loss z) by unfold blend; ring,
      add_sub_add_comm]
    apply (abs_add_le ..).trans; refine add_le_add ?_ ht
    cases r
    · simpa using (abs_nonneg _).trans he
    · exact he

/-- Feasibility in the scored deployment, evaluated before compression. -/
def Deploy (D : Source) (s : List Stage) (k : ℕ) (t B : ℝ) :=
  ∃ p : Law ℝ (Policy s k), p.avg (fun x => cost D [] x.val) ≤ B ∧
    ∀ q : Law ℝ Attack, t ≤ p.avg (fun x => q.avg (run D [] x.val))

private lemma avg_gap {X : Type} (p : Law ℝ X) {f g : X → ℝ} {d : ℝ}
    (h : ∀ x, |f x - g x| ≤ d) : |p.avg f - p.avg g| ≤ d := by
  rw [← Law.sub, abs_le]
  exact ⟨p.ge fun x => (abs_le.mp (h x)).1, p.le fun x => (abs_le.mp (h x)).2⟩

variable {k : ℕ} {t B : ℝ}

/-- Every certified policy transfers, in either direction, with the same
stock. The shifts are independent of policy size or number of histories. -/
theorem transfer (w : Within D e s) :
    (Meets s k t B → Deploy D s k (t - risk e s) (B + drift e s)) ∧
    (Deploy D s k t B → Meets s k (t - risk e s) (B + drift e s)) := by
  have hc (p : Law ℝ (Policy s k)) :
      |p.avg (fun x => cost D [] x.val) - p.avg (fun x => loss x.val)| ≤ drift e s :=
    avg_gap p fun x => cost_error w _ _
  have hr (p : Law ℝ (Policy s k)) (q : Law ℝ Attack) :
      |p.avg (fun x => q.avg (run D [] x.val)) - p.avg (fun x => q.avg (safe x.val))| ≤ risk e s :=
    avg_gap p fun x => avg_gap q fun a => run_error w _ _ _
  constructor <;> rintro ⟨p, hp, hq⟩ <;> refine ⟨p, ?_, fun q => ?_⟩
  · linarith only [hp, (abs_le.mp (hc p)).2]
  · linarith only [hq q, (abs_le.mp (hr p q)).1]
  · linarith only [hp, (abs_le.mp (hc p)).1]
  · linarith only [hq q, (abs_le.mp (hr p q)).2]

def exactErrors : Errors := ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem deployment_frontier (w : Within D exactErrors s) (ht : 0 ≤ t) :
    Deploy D s k t B ↔ t ≤ cap s k ∧ slope s * t ≤ B := by
  have zr : risk exactErrors s = 0 := by clear w; induction s <;> simp_all only [risk, exactErrors, add_zero, max_self]
  have zd : drift exactErrors s = 0 := by clear w zr; induction s <;> simp_all only [drift, exactErrors, add_zero, zero_mul]
  have h := transfer (k := k) (t := t) (B := B) w
  rw [zr, zd, sub_zero, add_zero] at h
  exact (Iff.intro h.2 h.1).trans (frontier s k ht)

/-- Cover and honest behavior can differ strategically. The monitor is
calibrated on honest actions. Rescue and honest intervention cost are bounded
in opposite directions. All conditions are conditional on the public past. -/
structure Envelope (D : Source) (s : List Stage) : Prop where
  cover : ∀ i ∈ s, ∀ h, (rate (D.threshold i h) (D.cover i h)).val ≤ i.f.val
  honest : ∀ i ∈ s, ∀ h, (rate (D.threshold i h) (D.honest i h)).val = i.f.val
  payload : ∀ i ∈ s, ∀ h, i.d.val ≤ (D.payload i h).avg (rescue (D.threshold i h))
  loss : ∀ i ∈ s, ∀ h, (D.honest i h).avg (penalty (D.threshold i h)) ≤ i.f.val * i.w

lemma Envelope.tail {i : Stage} (h : Envelope D (i::s)) : Envelope D s :=
  ⟨fun j hj => h.cover j (List.mem_cons_of_mem _ hj),
   fun j hj => h.honest j (List.mem_cons_of_mem _ hj),
   fun j hj => h.payload j (List.mem_cons_of_mem _ hj),
   fun j hj => h.loss j (List.mem_cons_of_mem _ hj)⟩

theorem hazard (w : Envelope D s) (h : History) (a : Attack) :
    Hazard (fun p : Tree s => run D h p a) := by
  induction s generalizing h a with
  | nil => exact .endgame le_rfl
  | cons i s ih =>
    cases a with
    | now =>
      apply Hazard.strike
      intro r y z; cases r
      · exact le_rfl
      · exact w.payload i (by simp) h
    | wait a b c =>
      refine .wait _ (w.cover i (by simp) h) (ih w.tail ((true,true)::h) a)
        (ih w.tail ((true,false)::h) b) (ih w.tail ((false,false)::h) c) ?_
      intro r y z; cases r <;> rw [run, split_rate] <;> rfl

theorem cost_bound (w : Envelope D s) (h : History) (p : Tree s) : cost D h p ≤ loss p := by
  induction p generalizing h with
  | done => exact le_rfl
  | @step i s r y z iy iz =>
    rw [cost, Law.add, split_rate, loss, blend, blend, w.honest i (by simp) h]
    have hy := mul_le_mul_of_nonneg_left (iy w.tail ((true,r)::h)) i.f.property.1
    have hz := mul_le_mul_of_nonneg_left (iz w.tail ((false,false)::h)) (sub_nonneg.mpr i.f.property.2)
    cases r <;> simp only [if_true, Bool.false_eq_true, if_false, Law.const] at hy ⊢ <;>
      linarith only [hy, hz, w.loss i (by simp) h]

def Robust (s : List Stage) (k : ℕ) (t B : ℝ) :=
  ∃ p : Law ℝ (Policy s k), ∀ D : Source, Envelope D s →
    p.avg (fun x => cost D [] x.val) ≤ B ∧
      ∀ q : Law ℝ Attack, t ≤ p.avg (fun x => q.avg (run D [] x.val))

theorem uniform_policy (ht : 0 ≤ t) (hc : t ≤ cap s k) (hb : slope s*t ≤ B) : Robust s k t B := by
  obtain ⟨p, he, hp⟩ := (solve s k).lower _ ht hc
  refine ⟨p, fun D w => ⟨(p.mono fun x => cost_bound w [] x.val).trans (he.le.trans hb), ?_⟩⟩
  intro q; rw [Law.swap]; exact q.ge fun a => hp _ (hazard w [] a)

end Control.Resample.Retry
