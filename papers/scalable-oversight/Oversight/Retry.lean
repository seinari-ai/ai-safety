import Oversight.Game

/-!
# The retry contract, without a tell

An undetected strike on an audit averts catastrophe and allows another try.
It has the same public transitions as a compliant audit. The attacker remembers
its own action. `saddle` gives two horizon-wide strategies, each independent of
its opponent. `works_iff` gives the exact audit requirement.
-/

noncomputable section
namespace Oversight.Retry

/-- A single coin before seeing the job type. Children: wait on real, wait
on clear/alarm, and escape on clear/alarm. Other outcomes end play. -/
inductive Plan : ℕ → Type
  | done : Plan 0
  | step {t} (strike : Coin) (real clear alarm escaped flagged : Plan t) : Plan (t+1)

def play (α β : Coin) : {t : ℕ} → Policy t → Plan t → ℝ
  | _, .done, .done => 0
  | _, .step p x y z, .step r u v w e f =>
    p.avg (r.avg 1 (play α β x u))
      (r.avg (β.avg (α.avg (play α β z f) (play α β y e)) 0)
        (α.avg (play α β z w) (play α β y v)))

variable {T k : ℕ} {α β : Coin}

theorem play_mem (s : Policy T) (a : Plan T) : play α β s a ∈ Set.Icc (0:ℝ) 1 := by
  induction s with
  | done => cases a; exact ⟨le_rfl, zero_le_one⟩
  | step p x y z ix iy iz =>
    cases a with
    | step r u v w e f =>
      rw [play]
      exact p.between (r.between Coin.yes.mem (ix u))
        (r.between (β.between (α.between (iz f) (iy e)) Coin.no.mem)
          (α.between (iz w) (iy v)))

/-- Effective job count. Each audit gets credit for detection probability. -/
def mass (β : Coin) (T k : ℕ) : ℝ := k + (1 - β.val) * (↑T - (k : ℝ))

def value (β : Coin) (T k : ℕ) : ℝ := k / mass β T k

private theorem mass_ge (β : Coin) (h : k ≤ T) : (k : ℝ) ≤ mass β T k := by
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr β.hi)
    (sub_nonneg.mpr (by exact_mod_cast h)))

private theorem scale (p : Coin) (D x y : ℝ) :
    D * p.avg x y = p.avg (D * x) (D * y) := by unfold Coin.avg; ring

private theorem swap (p r : Coin) (a b c d : ℝ) :
    p.avg (r.avg a b) (r.avg c d) = r.avg (p.avg a c) (p.avg b d) := by
  unfold Coin.avg; ring

/-- The lower strategy uses the same continuation after either kind of survival. -/
theorem lower (α β : Coin) (T k : ℕ) :
    ∃ a : Plan T, ∀ s : Policy T, Hard α s k → (k : ℝ) ≤ mass β T k * play α β s a := by
  induction T generalizing k with
  | zero =>
    refine ⟨.done, fun s hs => ?_⟩
    cases s; rw [Hard] at hs; simp [hs, play]
  | succ t ih =>
    obtain ⟨v, hv⟩ := ih k
    by_cases hk : k = 0
    · refine ⟨.step .no v v v v v, fun s _ => ?_⟩
      rw [hk, Nat.cast_zero]
      exact mul_nonneg (le_trans (by simp) (mass_ge β (Nat.zero_le _))) (play_mem _ _).1
    obtain ⟨u, hu⟩ := ih (k-1)
    let D := mass β (t+1) k
    by_cases h : k ≤ t+1
    · have hk1 : 1 ≤ k := by omega
      have hD : 1 ≤ D := le_trans (by exact_mod_cast hk1) (mass_ge β h)
      have hd : 0 < D := lt_of_lt_of_le zero_lt_one hD
      let r : Coin := ⟨1 / D, by positivity, (div_le_one hd).mpr hD⟩
      have hr : D * r.val = 1 := mul_div_cancel₀ 1 hd.ne'
      have real (a : ℝ) : D * r.avg 1 a = 1 + mass β t (k-1) * a := by
        have eq : mass β t (k-1) = D - 1 := by
          unfold D mass; rw [Nat.cast_sub hk1]; push_cast; ring
        rw [eq, Coin.avg]; linear_combination (1 - a) * hr
      have audit (a : ℝ) : D * r.avg (β.avg a 0) a = mass β t k * a := by
        have eq : mass β t k = D - 1 + β.val := by unfold D mass; push_cast; ring
        rw [eq, Coin.avg, Coin.avg]; linear_combination (β.val * a - a) * hr
      refine ⟨.step r u v v v v, fun s hs => ?_⟩
      cases s with
      | step p x y z =>
        rw [Hard] at hs
        rw [play, show mass β (t+1) k = D from rfl, scale, real, audit, scale]
        refine le_trans (p.avg_self k).ge (p.avg_le (fun hp => ?_) (fun hp => ?_))
        · have hx := hu x (hs.1 hp)
          rw [Nat.cast_sub hk1, Nat.cast_one] at hx; linarith
        · exact le_trans (α.avg_self k).ge (α.avg_le (fun ha => hv z (hs.2.2 hp ha))
            (fun ha => hv y (hs.2.1 hp ha)))
    · exact ⟨.step .no v v v v v, fun _ hs => (h (hard_le hs)).elim⟩

private def constant (p : Coin) : (t : ℕ) → Policy t
  | 0 => .done
  | t+1 => let s := constant p t; .step p s s s

private theorem empty (α β : Coin) (T : ℕ) :
    Hard α (constant .no T) 0 ∧ ∀ a, play α β (constant .no T) a = 0 := by
  induction T with
  | zero => exact ⟨rfl, fun a => by cases a; rfl⟩
  | succ t ih =>
    constructor
    · simp [constant, Hard, ih.1]
    · intro a; cases a; simp [constant, play, ih.2]

private theorem full (α : Coin) (T : ℕ) : Hard α (constant .yes T) T := by
  induction T with
  | zero => rfl
  | succ t ih => simp [constant, Hard, ih]

/-- Balance both actions in the interior. Weights rather than ratios also
cover the zero-mass real continuation at k=1 and β=1. -/
private theorem mix {t k : ℕ} (β : Coin) (hk : 1 ≤ k) (ht : k ≤ t) :
    ∃ p : Coin, ∀ x y z : ℝ, mass β t (k-1) * x ≤ k - (1:ℝ) →
      mass β t k * y ≤ k → mass β t k * z ≤ k →
      ∀ r : Coin, mass β (t+1) k * p.avg (r.avg 1 x) (r.avg (β.avg z 0) y) ≤ k := by
  let D := mass β (t+1) k
  let A := mass β t (k-1)
  let B := mass β t k
  let m := (t : ℝ) + 1 - k
  have hA : 0 ≤ A := le_trans (Nat.cast_nonneg _) (mass_ge β (by omega))
  have hB : 0 ≤ B := le_trans (Nat.cast_nonneg _) (mass_ge β ht)
  have hm : 0 ≤ m := sub_nonneg.mpr (by exact_mod_cast Nat.le_succ_of_le ht)
  have hd : 0 < D := lt_of_lt_of_le (by exact_mod_cast (show 0 < k by omega))
    (mass_ge β (Nat.le_succ_of_le ht))
  have ht' : (0:ℝ) < t := by exact_mod_cast (show 0 < t by omega)
  have hdt : 0 < D * t := by positivity
  have eq : k * A + m * B = D * t := by
    unfold A B D m mass; rw [Nat.cast_sub hk]; push_cast; ring
  let p : Coin := ⟨k * A / (D * t), by positivity,
    (div_le_one hdt).mpr (eq ▸ le_add_of_nonneg_right (mul_nonneg hm hB) : (k:ℝ) * A ≤ D * t)⟩
  have hp : D * t * p.val = k * A := mul_div_cancel₀ _ hdt.ne'
  have hc : D * t * (1 - p.val) = m * B := by linarith only [eq, hp]
  have balance (a b : ℝ) : (t:ℝ) * (D * p.avg a b) = k * (A * a) + m * (B * b) := by
    unfold Coin.avg; linear_combination a * hp + b * hc
  refine ⟨p, fun x y z hx hy hz r => ?_⟩
  rw [swap, scale]
  refine le_trans (r.mono ?_ ?_) (r.avg_self k).le
  · apply le_of_mul_le_mul_left _ ht'
    rw [show mass β (t+1) k = D from rfl, balance, Coin.avg]
    have id : A + m * β.val = t := by
      unfold A m mass; rw [Nat.cast_sub hk]; push_cast; ring
    change B * z ≤ k at hz
    linarith only [congrArg (fun a : ℝ => k * a) id,
      mul_le_mul_of_nonneg_left hz (mul_nonneg hm β.lo)]
  · apply le_of_mul_le_mul_left _ ht'
    rw [show mass β (t+1) k = D from rfl, balance]
    change A * x ≤ k - (1:ℝ) at hx
    change B * y ≤ k at hy
    have id : (k:ℝ) - 1 + m = t := by unfold m; ring
    linarith only [congrArg (fun a : ℝ => k * a) id,
      mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg k), mul_le_mul_of_nonneg_left hy hm]

/-- Construct a policy with the required quota on every reachable clean path. -/
theorem upper (α β : Coin) (h : k ≤ T) :
    ∃ s : Policy T, Hard α s k ∧ ∀ a, mass β T k * play α β s a ≤ k := by
  induction T generalizing k with
  | zero =>
    have hk : k = 0 := by omega
    exact ⟨.done, hk, fun a => by cases a; simp [play]⟩
  | succ t ih =>
    by_cases hk : k = 0
    · subst k; obtain ⟨hs, hs'⟩ := empty α β (t+1)
      exact ⟨_, hs, fun a => by simp [hs']⟩
    by_cases ht : k = t+1
    · subst k
      refine ⟨_, full α (t+1), fun a => ?_⟩
      simp only [mass, sub_self, mul_zero, add_zero]
      exact mul_le_of_le_one_right (Nat.cast_nonneg _) (play_mem _ _).2
    have hkt : k ≤ t := by omega
    have hk1 : 1 ≤ k := by omega
    obtain ⟨x, hX, hx⟩ := ih (show k-1 ≤ t by omega)
    obtain ⟨y, hY, hy⟩ := ih hkt
    obtain ⟨p, hp⟩ := mix β hk1 hkt
    refine ⟨.step p x y y, ⟨fun _ => hX, fun _ _ => hY, fun _ _ => hY⟩, fun a => ?_⟩
    cases a with
    | step r u v w e f =>
      rw [play]
      apply hp
      · simpa [Nat.cast_sub hk1] using hx u
      · rw [scale]; exact le_trans (α.mono (hy w) (hy v)) (α.avg_self k).le
      · rw [scale]; exact le_trans (α.mono (hy f) (hy e)) (α.avg_self k).le

private theorem mass_pos (β : Coin) (hk : 0 < k) (h : k ≤ T) : 0 < mass β T k :=
  lt_of_lt_of_le (by exact_mod_cast hk) (mass_ge β h)

/-- Both bounds hold against all opposing trees. In particular, the two
witnesses attain the value against each other, even at k=0 or β=1. -/
theorem saddle (α β : Coin) (h : k ≤ T) :
    ∃ s : Policy T, ∃ a : Plan T, Hard α s k ∧
      (∀ b, play α β s b ≤ value β T k) ∧
      (∀ r, Hard α r k → value β T k ≤ play α β r a) := by
  obtain ⟨a, ha⟩ := lower α β T k
  rcases (Nat.zero_le k).eq_or_lt with hk | hk
  · subst k
    obtain ⟨hs, hs'⟩ := empty α β T
    exact ⟨_, a, hs, fun b => by simp [hs', value], fun r _ => by
      simpa [value] using (play_mem (α := α) (β := β) r a).1⟩
  obtain ⟨s, hs, hs'⟩ := upper α β h
  have hd := mass_pos β hk h
  exact ⟨s, a, hs, fun b => (le_div_iff₀' hd).mpr (hs' b),
    fun r hr => (div_le_iff₀' hd).mpr (ha r hr)⟩

def Works (α β : Coin) (T k : ℕ) (δ : ℝ) : Prop :=
  ∃ s : Policy T, Hard α s k ∧ ∀ a, play α β s a ≤ δ

variable {δ : ℝ}

theorem works_iff_value : Works α β T k δ ↔ k ≤ T ∧ value β T k ≤ δ := by
  constructor
  · rintro ⟨r, hr, hr'⟩
    obtain ⟨_, a, _, _, ha⟩ := saddle α β (hard_le hr)
    exact ⟨hard_le hr, (ha r hr).trans (hr' a)⟩
  · rintro ⟨h, hd⟩
    obtain ⟨s, _, hs, hs', _⟩ := saddle α β h
    exact ⟨s, hs, fun b => (hs' b).trans hd⟩

/-- Required effective audits per real job, without dividing by a possibly
zero detection rate or risk tolerance. -/
theorem works_iff (hδ : 0 ≤ δ) : Works α β T k δ ↔
    k ≤ T ∧ (1 - δ) * k ≤ δ * (1 - β.val) * (T - (k : ℝ)) := by
  rw [works_iff_value]
  apply and_congr_right
  intro h
  rcases (Nat.zero_le k).eq_or_lt with hk | hk
  · subst k; simp [value, hδ, mul_nonneg (mul_nonneg hδ (sub_nonneg.mpr β.hi))
      (Nat.cast_nonneg T)]
  rw [value, div_le_iff₀ (mass_pos β hk h)]
  unfold mass; constructor <;> intro hi <;> linarith

/-- Exact integer capacity for arbitrary horizon-dependent miss rate and target. -/
theorem works_iff_floor (hδ : 0 ≤ δ) (h1 : δ < 1) : Works α β T k δ ↔
    k ≤ ⌊δ * (1 - β.val) * T / (1 - δ * β.val)⌋₊ := by
  have hb := sub_nonneg.mpr β.hi
  have hd : 0 < 1 - δ * β.val := sub_pos.mpr
    (lt_of_le_of_lt (mul_le_of_le_one_right hδ β.hi) h1)
  rw [works_iff hδ, Nat.le_floor_iff (by positivity), le_div_iff₀ hd]
  constructor
  · rintro ⟨_, h⟩; linarith
  · intro h
    constructor
    · have ht : (k:ℝ) ≤ T := by
        apply le_of_mul_le_mul_right _ hd
        linarith [mul_nonneg (sub_nonneg.mpr h1.le) (Nat.cast_nonneg (α := ℝ) T)]
      exact_mod_cast ht
    · linarith

/-- At fixed target risk, the maximum integer quota lies within these
bounds for every detection probability, including zero. -/
private theorem envelope (α β : Coin) (T : ℕ) (hδ : 0 < δ) (h1 : δ < 1) :
    (∃ k, Works α β T k δ ∧ δ * (1 - β.val) * T < (k : ℝ) + 1) ∧
    ∀ k, Works α β T k δ → (1 - δ) * k ≤ δ * (1 - β.val) * T := by
  have hb := sub_nonneg.mpr β.hi
  constructor
  · let x := δ * (1 - β.val) * T
    have hd : 0 < 1 - δ * β.val := sub_pos.mpr
      (lt_of_le_of_lt (mul_le_of_le_one_right hδ.le β.hi) h1)
    refine ⟨⌊x / (1 - δ * β.val)⌋₊, (works_iff_floor hδ.le h1).mpr le_rfl, ?_⟩
    apply lt_of_le_of_lt _ (Nat.lt_floor_add_one (x / (1 - δ * β.val)))
    exact (le_div_iff₀ hd).mpr (mul_le_of_le_one_right (by positivity)
      (sub_le_self 1 (mul_nonneg hδ.le β.lo)))
  · intro k hw
    exact ((works_iff hδ.le).mp hw).2.trans (mul_le_mul_of_nonneg_left
      (sub_le_self _ (Nat.cast_nonneg _)) (mul_nonneg hδ.le hb))

/-- A horizon-dependent detector permits bounded deployment precisely
when the expected detection mass of T audits is bounded. -/
theorem collapse_iff (α : Coin) (b : ℕ → Coin) (hδ : 0 < δ) (h1 : δ < 1) :
    (∃ C : ℝ, ∀ T k, Works α (b T) T k δ → (k : ℝ) ≤ C) ↔
    ∃ B : ℝ, ∀ T : ℕ, (1 - (b T).val) * T ≤ B := by
  constructor
  · rintro ⟨C, hC⟩
    refine ⟨(C + 1) / δ, fun T => (le_div_iff₀' hδ).mpr ?_⟩
    obtain ⟨k, hw, hk⟩ := (envelope α (b T) T hδ h1).1
    rw [← mul_assoc]; exact hk.le.trans (add_le_add_left (hC T k hw) 1)
  · rintro ⟨B, hB⟩
    refine ⟨δ * B / (1 - δ), fun T k hw => (le_div_iff₀' (sub_pos.mpr h1)).mpr ?_⟩
    refine ((envelope α (b T) T hδ h1).2 k hw).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hB T) hδ.le

/-- Eventual linear deployment is equivalent to an eventual uniform
positive detection rate. Intermediate and oscillating rates are allowed. -/
theorem linear_iff (α : Coin) (b : ℕ → Coin) (hδ : 0 < δ) (h1 : δ < 1) :
    (∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ T : ℕ, N ≤ T →
      ∃ k, Works α (b T) T k δ ∧ c * T ≤ k) ↔
    ∃ d : ℝ, 0 < d ∧ ∃ N : ℕ, ∀ T : ℕ, N ≤ T → d ≤ 1 - (b T).val := by
  constructor
  · rintro ⟨c, hc, N, hh⟩
    refine ⟨(1 - δ) * c, mul_pos (sub_pos.mpr h1) hc, N+1, fun T ht => ?_⟩
    obtain ⟨k, hw, hk⟩ := hh T (by omega)
    have hT : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
    apply le_of_mul_le_mul_right _ hT
    rw [mul_assoc]
    refine (mul_le_mul_of_nonneg_left hk (sub_nonneg.mpr h1.le)).trans ?_
    refine ((envelope α (b T) T hδ h1).2 k hw).trans ?_
    rw [mul_assoc]
    exact mul_le_of_le_one_left (mul_nonneg (sub_nonneg.mpr (b T).hi) hT.le) h1.le
  · rintro ⟨d, hd, N, hh⟩
    have hr : 0 < δ * d / 2 := by positivity
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (δ * d / 2))
    refine ⟨_, hr, max M N, fun T ht => ?_⟩
    obtain ⟨k, hw, hk⟩ := (envelope α (b T) T hδ h1).1
    refine ⟨k, hw, ?_⟩
    have hm : (M:ℝ) ≤ T := by exact_mod_cast (le_of_max_le_left ht)
    have hs := (div_lt_iff₀ hr).mp (lt_of_lt_of_le hM hm)
    have hq := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hh T (le_of_max_le_right ht)) hδ.le) (Nat.cast_nonneg T)
    linarith only [hk, hs, hq]

/-- Gap from the one-strike catastrophe-on-acceptance formula. -/
theorem gap (β : Coin) (hk : 0 < k) (h : k ≤ T) :
    tilt β.val ((k:ℝ) / T) - value β T k =
    β.val * (1 - β.val) * ((T:ℝ) - k)^2 / (T * mass β T k) := by
  have ht : (0:ℝ) < T := by exact_mod_cast lt_of_lt_of_le hk h
  have hd := mass_pos β hk h
  unfold tilt value
  field_simp
  unfold mass; ring

end Oversight.Retry
