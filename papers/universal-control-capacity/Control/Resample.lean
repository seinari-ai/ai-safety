import Control.Session

/-! One strategic payload across a sequence of monitored actions. False alarms
consume a shared, pathwise stock. An alarm is public *after* commitment.
An independent honest run measures additive usefulness loss. -/
noncomputable section
namespace Control.Resample

structure Stage where
  f : Coin ℝ      -- alarm probability on a clean action
  d : Coin ℝ      -- alarm AND successful neutralization on a payload if enabled
  pos : 0 < d.val
  w : ℝ           -- expected honest loss conditional on replacement
  nonneg : 0 ≤ w
  debit : ℕ       -- reserved on every replacement, including false alarms

inductive Tree : List Stage → Type where
  | done : Tree []
  | step {i : Stage} {s : List Stage} (enable : Bool) (alarm clear : Tree s) : Tree (i :: s)

inductive Attack where
  | now
  | wait (replaced passedAlarm clear : Attack)

variable {s : List Stage} {k : ℕ}

def spend : {s : List Stage} → Tree s → ℕ
  | _, .done => 0
  | i :: _, .step r y z => max ((if r then i.debit else 0) + spend y) (spend z)

abbrev Policy (s : List Stage) (k : ℕ) := {p : Tree s // spend p ≤ k}

def loss : {s : List Stage} → Tree s → ℝ
  | _, .done => 0
  | i :: _, .step r y z => blend i.f ((if r then i.w else 0) + loss y) (loss z)

def safe : {s : List Stage} → Tree s → Attack → ℝ
  | _, .done, _ => 1
  | i :: _, .step r _ _, .now => if r then i.d.val else 0
  | i :: _, .step r y z, .wait a b c => blend i.f (safe y (if r then a else b)) (safe z c)

lemma range (p : Tree s) (a : Attack) : safe p a ∈ Set.Icc (0 : ℝ) 1 := by
  induction p generalizing a with
  | done => simp [safe]
  | @step i _ r _ _ hy hz =>
    cases a with
    | now => cases r <;> simp [safe, i.d.property]
    | wait => exact blend_range _ (hy _) (hz _)

/-- The transformer acts on *all* continuation stocks, hence composes blocks. -/
def push (i : Stage) (C : ℕ → ℝ) (k : ℕ) : ℝ :=
  if i.debit ≤ k then min i.d.val
    (i.d.val * C k / (i.d.val + i.f.val * (C k - C (k - i.debit)))) else 0

def cap (s : List Stage) : ℕ → ℝ := s.foldr push (fun _ => 1)

theorem compose (u v : List Stage) : cap (u ++ v) = u.foldr push (cap v) := List.foldr_append

def toll (i : Stage) := i.f.val * i.w / i.d.val

def slope : List Stage → ℝ
  | [] => 0
  | i :: s => toll i + slope s

lemma slope_nonneg (s : List Stage) : 0 ≤ slope s := by
  induction s with
  | nil => exact le_rfl
  | cons i _ ih => exact add_nonneg (div_nonneg (mul_nonneg i.f.property.1 i.nonneg) i.pos.le) ih

/-- A single oblivious attack distribution prices every policy's honest loss. -/
theorem price (s : List Stage) : ∃ q : Law ℝ Attack, ∀ p : Tree s,
    slope s * q.avg (safe p) = loss p := by
  induction s with
  | nil => exact ⟨.pure .now, fun p => by cases p; simp [slope, loss]⟩
  | cons i s ih =>
    obtain ⟨q, hq⟩ := ih
    have h : 0 ≤ toll i := div_nonneg (mul_nonneg i.f.property.1 i.nonneg) i.pos.le
    obtain ⟨r, hr⟩ : ∃ r : Coin ℝ, (toll i + slope s) * r.val = toll i := by
      rcases (add_nonneg h (slope_nonneg s)).eq_or_lt with e | e
      · exact ⟨⟨0, le_rfl, zero_le_one⟩, by simp; linarith [slope_nonneg s]⟩
      · exact ⟨⟨toll i / (toll i + slope s), div_nonneg h e.le,
          (div_le_one e).mpr (le_add_of_nonneg_right (slope_nonneg s))⟩, mul_div_cancel₀ _ e.ne'⟩
    refine ⟨.mix r (.pure .now) (q.map fun a => .wait a a a), ?_⟩
    intro p; cases p; rename_i r' y z
    have he : toll i * i.d.val = i.f.val * i.w := div_mul_cancel₀ _ i.pos.ne'
    have hw : (toll i + slope s) * (1-r.val) = slope s := by linarith
    cases r' <;> simp only [slope, Law.avg_mix, Law.avg_pure, Law.avg_map, safe, loss,
      Bool.false_eq_true, if_false, if_true, blend, Law.affine] <;>
      rw [mul_add, ← mul_assoc, hr, ← mul_assoc, hw, mul_add, mul_left_comm (slope s),
        hq y, mul_left_comm (slope s), hq z] <;> first | (rw [he]; ring) | ring

/-- Adversarial departures can lower the chance of a cover alarm at each
history, or raise the rescue probability. The policy is fixed before these
kernels. A passed alarm, replacement and clear token have distinct futures. -/
inductive Hazard : {s : List Stage} → (Tree s → ℝ) → Prop where
  | endgame {F : Tree [] → ℝ} (ok : 1 ≤ F .done) : Hazard F
  | strike {i : Stage} {s : List Stage} {F : Tree (i::s) → ℝ}
      (ok : ∀ r y z, (if r then i.d.val else 0) ≤ F (.step r y z)) : Hazard F
  | wait {i : Stage} {s : List Stage} {F : Tree (i::s) → ℝ} {a b c : Tree s → ℝ}
      (f : Coin ℝ) (bound : f.val ≤ i.f.val) (ha : Hazard a) (hb : Hazard b) (hc : Hazard c)
      (ok : ∀ r y z, F (.step r y z) = blend f (if r then a y else b y) (c z)) : Hazard F

lemma nominal (s : List Stage) (a : Attack) : Hazard (fun x : Tree s => safe x a) := by
  induction s generalizing a with
  | nil => exact .endgame le_rfl
  | cons i s ih =>
    cases a with
    | now => exact .strike (by intro r y z; cases r <;> exact le_rfl)
    | wait a b c => exact .wait i.f le_rfl (ih a) (ih b) (ih c) (by intro r y z; cases r <;> rfl)

lemma Hazard.nonneg {F : Tree s → ℝ} (h : Hazard F) (p : Tree s) : 0 ≤ F p := by
  induction h with
  | endgame e => cases p; exact zero_le_one.trans e
  | @strike i _ _ e => cases p; exact le_trans (by split; exact i.pos.le; exact le_rfl) (e _ _ _)
  | wait f _ _ _ _ e ia ib ic =>
    cases p; rw [e]
    exact add_nonneg (mul_nonneg f.property.1 (by split; exact ia _; exact ib _))
      (mul_nonneg (sub_nonneg.mpr f.property.2) (ic _))

def Attains (s : List Stage) (k : ℕ) (t : ℝ) :=
  ∃ p : Law ℝ (Policy s k), p.avg (fun x => loss x.val) = slope s * t ∧
    ∀ F, Hazard F → t ≤ p.avg (fun x => F x.val)

structure Certificate (s : List Stage) (k : ℕ) : Prop where
  nonneg : 0 ≤ cap s k
  lower : ∀ t, 0 ≤ t → t ≤ cap s k → Attains s k t
  upper : ∃ q : Law ℝ Attack, ∀ x : Tree s, spend x ≤ k → q.avg (safe x) ≤ cap s k

lemma stock {j : ℕ} (a : Certificate s j) (b : Certificate s k) (h : j ≤ k) : cap s j ≤ cap s k := by
  obtain ⟨p, _, hp⟩ := a.lower _ a.nonneg le_rfl
  obtain ⟨q, hq⟩ := b.upper
  have hh := q.ge (fun a => hp _ (nominal s a))
  rw [Law.swap] at hh
  exact hh.trans (p.le fun x => hq _ (x.property.trans h))

private lemma stop_bound (i : Stage) {k : ℕ} : ∃ q : Law ℝ Attack,
    ∀ p : Tree (i :: s), spend p ≤ k → q.avg (safe p) ≤ i.d.val := by
  refine ⟨.pure .now, ?_⟩
  intro p hp; cases p; rename_i r y z
  cases r <;> simp [safe, i.pos.le]

private lemma wait_bound (i : Stage) (lo : Certificate s (k-i.debit)) (hi : Certificate s k) :
    ∃ q : Law ℝ Attack, ∀ p : Tree (i :: s), spend p ≤ k → q.avg (safe p) ≤
      i.d.val * cap s k / (i.d.val + i.f.val * (cap s k - cap s (k-i.debit))) := by
  obtain ⟨u, hu⟩ := lo.upper
  obtain ⟨v, hv⟩ := hi.upper
  let g := i.f.val * (cap s k - cap s (k-i.debit))
  have hg : 0 ≤ g := mul_nonneg i.f.property.1 (sub_nonneg.mpr (stock lo hi (Nat.sub_le ..)))
  have hd := add_pos_of_pos_of_nonneg i.pos hg
  let r : Coin ℝ := ⟨g / (i.d.val + g), div_nonneg hg hd.le,
    (div_le_one hd).mpr (le_add_of_nonneg_left i.pos.le)⟩
  let wait := (u.prod v).map (fun z => Attack.wait z.1 z.2 z.2)
  refine ⟨.mix r (.pure .now) wait, ?_⟩
  intro p hp; cases p; rename_i b y z
  have hz := hv z (le_of_max_le_right hp)
  have hy := le_of_max_le_left hp
  have hw : 1 - r.val = i.d.val / (i.d.val + g) := by
    change 1 - g / _ = _; field_simp; ring
  rw [Law.avg_mix, Law.avg_pure, hw]
  cases b
  · have he : wait.avg (safe (.step (i := i) false y z)) ≤ cap s k := by
      simp only [wait, Law.avg_map, Law.avg_prod, safe, Bool.false_eq_true, if_false,
        blend, Law.affine, Law.const]
      have h := hv y (by simpa using hy)
      linarith only [mul_le_mul_of_nonneg_left h i.f.property.1,
        mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr i.f.property.2)]
    rw [safe, if_neg Bool.false_ne_true, mul_zero, zero_add, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left he i.pos.le) hd.le
  · have he : wait.avg (safe (.step (i := i) true y z)) ≤ cap s k - g := by
      simp only [wait, Law.avg_map, Law.avg_prod, safe, if_true, blend, Law.affine, Law.const]
      have h := hu y (by simp at hy; omega)
      unfold g
      linarith only [mul_le_mul_of_nonneg_left h i.f.property.1,
        mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr i.f.property.2)]
    apply (add_le_add le_rfl (mul_le_mul_of_nonneg_left he (div_nonneg i.pos.le hd.le))).trans
    change g / (i.d.val + g) * i.d.val + _ ≤ i.d.val * cap s k / (i.d.val + g)
    field_simp; exact le_of_eq (by ring)

private def hold (i : Stage) (z : Policy s k) : Policy (i::s) k :=
  ⟨.step false z.val z.val, by simpa [spend] using z.property⟩

private def use (i : Stage) (h : i.debit ≤ k) (z : Policy s (k-i.debit) × Policy s k) :
    Policy (i::s) k :=
  ⟨.step true z.1.val z.2.val, by
    have := z.1.property; simp only [spend, if_true]; exact max_le (by omega) z.2.property⟩

private lemma glue (i : Stage) (h : i.debit ≤ k) (r : Coin ℝ) {l u t : ℝ}
    (lo : Attains s (k-i.debit) l) (hi : Attains s k u)
    (sorted : l ≤ u) (hit : r.val * i.d.val = t) (delay : r.val * blend i.f l u + (1-r.val) * u = t) :
    Attains (i::s) k t := by
  obtain ⟨p, pl, ps⟩ := lo
  obtain ⟨q, ql, qs⟩ := hi
  refine ⟨.mix r ((p.prod q).map (use i h)) (q.map (hold i)), ?_, ?_⟩
  · simp only [Law.avg_mix, Law.avg_map, Law.avg_prod, use, hold, loss, if_true,
      Bool.false_eq_true, if_false, blend, Law.affine, Law.add, Law.const, pl, ql, slope]
    have he : toll i * t = i.f.val * i.w * r.val := by
      rw [← hit, mul_comm r.val, ← mul_assoc, toll, div_mul_cancel₀ _ i.pos.ne']
    unfold blend at delay
    linarith only [he, congrArg (slope s * ·) delay]
  · intro F hF; cases hF with
    | strike e =>
      rw [Law.avg_mix, Law.avg_map, Law.avg_map, Law.avg_prod]
      have hl := p.ge (fun x => q.ge (fun y => e true x.val y.val))
      have hu := q.ge (fun y => e false y.val y.val)
      exact (show t = r.val * i.d.val + (1-r.val) * 0 by simpa using hit.symm).le.trans
        (add_le_add (mul_le_mul_of_nonneg_left hl r.property.1)
          (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr r.property.2)))
    | @wait _ _ _ a b c f hf ha hb hc e =>
      simp only [Law.avg_mix, Law.avg_map, Law.avg_prod, use, hold, e, if_true,
        Bool.false_eq_true, if_false, blend, Law.affine, Law.const]
      have hx := sub_nonneg.mpr f.property.2
      have hl := add_le_add (mul_le_mul_of_nonneg_left (ps a ha) f.property.1)
        (mul_le_mul_of_nonneg_left (qs c hc) hx)
      have hu := add_le_add (mul_le_mul_of_nonneg_left (qs b hb) f.property.1)
        (mul_le_mul_of_nonneg_left (qs c hc) hx)
      rw [show f.val * u + (1-f.val) * u = u by ring] at hu
      have he : blend i.f l u ≤ f.val*l + (1-f.val)*u := by
        unfold blend; linarith only [mul_nonneg (sub_nonneg.mpr hf) (sub_nonneg.mpr sorted)]
      exact delay.ge.trans (add_le_add (mul_le_mul_of_nonneg_left (he.trans hl) r.property.1)
        (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr r.property.2)))

private lemma build (i : Stage) (h : i.debit ≤ k) (lo : Certificate s (k-i.debit))
    (hi : Certificate s k) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ cap (i::s) k) : Attains (i::s) k t := by
  have hd := i.pos
  rw [show cap (i::s) k = push i (cap s) k from rfl, push, if_pos h, le_min_iff] at ht'
  let r : Coin ℝ := ⟨t / i.d.val, div_nonneg ht hd.le, (div_le_one hd).mpr ht'.1⟩
  have hit : r.val * i.d.val = t := div_mul_cancel₀ _ hd.ne'
  let w := r.val * blend i.f (cap s (k-i.debit)) (cap s k) + (1-r.val) * cap s k
  have hw : t ≤ w := by
    have hp := add_pos_of_pos_of_nonneg hd (mul_nonneg i.f.property.1
      (sub_nonneg.mpr (stock lo hi (Nat.sub_le ..))))
    have hh := (le_div_iff₀ hp).mp ht'.2
    unfold w blend
    apply le_of_mul_le_mul_left _ hd
    linarith only [hh, congrArg (· * (i.f.val * (cap s k - cap s (k-i.debit)))) hit]
  obtain ⟨a, ha, ha', he⟩ : ∃ a : ℝ, 0 ≤ a ∧ a ≤ 1 ∧ a*w = t := by
    rcases (ht.trans hw).eq_or_lt with e | e
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · exact ⟨t/w, div_nonneg ht e.le, (div_le_one e).mpr hw, div_mul_cancel₀ _ e.ne'⟩
  have scale {x : ℝ} (hx : 0 ≤ x) : a*x ≤ x := mul_le_of_le_one_left hx ha'
  apply glue i h r (lo.lower _ (mul_nonneg ha lo.nonneg) (scale lo.nonneg))
    (hi.lower _ (mul_nonneg ha hi.nonneg) (scale hi.nonneg)) (mul_le_mul_of_nonneg_left (stock lo hi (Nat.sub_le ..)) ha) hit
  unfold w blend at he; unfold blend; linarith only [he]

private def idle : (s : List Stage) → Tree s
  | [] => .done
  | _ :: s => .step false (idle s) (idle s)

private lemma idle_free (s : List Stage) : spend (idle s) = 0 ∧ loss (idle s) = 0 := by
  induction s with
  | nil => exact ⟨rfl, rfl⟩
  | cons i s ih => simp [idle, spend, loss, blend, ih]

/-- The stock ceiling has a common adaptive attack and an exact-loss matching
policy at every target below it. Neither computation enumerates policy trees. -/
theorem solve (s : List Stage) (k : ℕ) : Certificate s k := by
  induction s generalizing k with
  | nil =>
    refine ⟨zero_le_one, fun t _ h => ⟨.pure ⟨.done, Nat.zero_le _⟩, by simp [loss, slope],
      fun F z => by cases z with | endgame ok => exact h.trans ok⟩, .pure .now, ?_⟩
    intro p _; cases p; exact le_rfl
  | cons i s ih =>
    by_cases h : i.debit ≤ k
    · have lo := ih (k-i.debit)
      have hi := ih k
      refine ⟨?_, build i h lo hi, ?_⟩
      · change 0 ≤ push i (cap s) k
        rw [push, if_pos h]
        exact le_min i.pos.le (div_nonneg (mul_nonneg i.pos.le hi.nonneg)
          (add_nonneg i.pos.le (mul_nonneg i.f.property.1
            (sub_nonneg.mpr (stock lo hi (Nat.sub_le ..))))))
      · change ∃ q : Law ℝ Attack, ∀ x : Tree (i :: s), spend x ≤ k → q.avg (safe x) ≤ push i (cap s) k
        rw [push, if_pos h, min_def]; split
        · exact stop_bound i
        · exact wait_bound i lo hi
    · have hc : cap (i::s) k = 0 := if_neg h
      refine ⟨hc.ge, ?_, .pure .now, ?_⟩
      · intro t ht he
        have e := le_antisymm (he.trans hc.le) ht
        rw [e]
        exact ⟨.pure ⟨idle _, by rw [(idle_free _).1]; exact Nat.zero_le _⟩,
          by simp [(idle_free _).2], fun F z => z.nonneg _⟩
      · intro p hp; cases p; rename_i b y z
        cases b <;> simp [spend, safe, hc] at hp ⊢; omega

def Meets (s : List Stage) (k : ℕ) (t B : ℝ) :=
  ∃ p : Law ℝ (Policy s k), p.avg (fun x => loss x.val) ≤ B ∧
    ∀ q : Law ℝ Attack, t ≤ p.avg (fun x => q.avg (safe x.val))

/-- Exact safety–usefulness frontier with pathwise stock `k` and a distinct
expected honest loss allowance `B`. Valid even at zero toll or zero stock. -/
theorem frontier (s : List Stage) (k : ℕ) {t B : ℝ} (ht : 0 ≤ t) :
    Meets s k t B ↔ t ≤ cap s k ∧ slope s * t ≤ B := by
  have h := solve s k
  constructor
  · rintro ⟨p, hl, hs⟩
    obtain ⟨q, hq⟩ := h.upper
    obtain ⟨a, ha⟩ := price s
    refine ⟨(hs q).trans (p.le fun x => hq _ x.property), ?_⟩
    have e := mul_le_mul_of_nonneg_left (hs a) (slope_nonneg s)
    rw [← Law.scale] at e
    exact e.trans ((p.mono fun x => (ha x.val).le).trans hl)
  · rintro ⟨hc, hb⟩
    obtain ⟨p, he, hp⟩ := h.lower _ ht hc
    exact ⟨p, he.le.trans hb, fun q => by rw [Law.swap]; exact q.ge fun a => hp _ (nominal s a)⟩

end Control.Resample
