import Control.Lottery

/-!
# Eliminating a private choice

`crossings` refines a finite family of attack laws when a new principal
program is added. `share` constructs the corresponding private coin. Both
operations work over any ordered field, including the executable rationals.
-/
namespace Control.Sweep

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K] {X : Type}

/-- Smallest nonnegative candidate for the common share. -/
def need (d s : X → K) : List X → K
  | [] => 0
  | x :: xs => if 0 < s x then max (d x / s x) (need d s xs) else need d s xs

omit [IsStrictOrderedRing K] in
private lemma need_nonneg (d s : X → K) (xs : List X) : 0 ≤ need d s xs := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => rw [need]; split; exact ih.trans (le_max_right _ _); exact ih

private lemma need_le {d s : X → K} {xs : List X} {b : K} (hb : 0 ≤ b)
    (h : ∀ x ∈ xs, 0 < s x → d x ≤ b * s x) : need d s xs ≤ b := by
  induction xs with
  | nil => exact hb
  | cons x xs ih =>
    have ht := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [need]; split
    next hx => exact max_le ((div_le_iff₀ hx).mpr (h _ (by simp) hx)) ht
    next => exact ht

omit [IsStrictOrderedRing K] in
private lemma le_need {d s : X → K} {xs : List X} {x : X}
    (hx : x ∈ xs) (hp : 0 < s x) : d x / s x ≤ need d s xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rw [need]
    rcases List.mem_cons.mp hx with rfl | hx
    · rw [if_pos hp]; exact le_max_left _ _
    · split
      · exact (ih hx).trans (le_max_right _ _)
      · exact ih hx

/-- Defined even on an infeasible target. On a feasible target the cap is idle. -/
def share (d s : X → K) (xs : List X) : Coin K :=
  ⟨min 1 (need d s xs), le_min zero_le_one (need_nonneg ..), min_le_left _ _⟩

/-- A family of lower and upper bounds on a single mixing probability. -/
theorem share_spec {d s : X → K} {xs : List X}
    (one : ∀ x ∈ xs, d x ≤ max 0 (s x))
    (two : ∀ x ∈ xs, ∀ y ∈ xs, 0 < s x → s y < 0 → s x * d y ≤ s y * d x) :
    ∀ x ∈ xs, d x ≤ (share d s xs).val * s x := by
  have hn : need d s xs ≤ 1 := need_le zero_le_one fun x hx hp => by
    simpa only [one_mul, max_eq_right hp.le] using one x hx
  intro x hx
  change d x ≤ min 1 _ * _
  rw [min_eq_right hn]
  rcases lt_trichotomy (s x) 0 with h | h | h
  · apply (le_div_iff_of_neg h).mp
    apply need_le
    · apply (le_div_iff_of_neg h).mpr
      simpa only [zero_mul, max_eq_left h.le] using one x hx
    intro y hy hp
    rw [div_mul_eq_mul_div, le_div_iff_of_neg h]
    linarith only [two y hy x hx hp h]
  · simpa only [h, max_self, mul_zero] using one x hx
  · exact (div_le_iff₀ h).mp (le_need hx h)

/-- At the new point the signed chord through the two endpoint slopes is zero. -/
def cut {a b : K} (ha : 0 < a) (hb : b < 0) : Coin K :=
  ⟨-b / (a - b), div_nonneg (neg_nonneg.mpr hb.le) (by linarith),
    (div_le_one (by linarith : 0 < a - b)).mpr (by linarith)⟩

lemma cut_eval {a b : K} (ha : 0 < a) (hb : b < 0) (x y : Law K X) (f : X → K) :
    (a - b) * (Law.mix (cut ha hb) x y).avg f = -b * x.avg f + a * y.avg f := by
  have h : a - b ≠ 0 := by linarith
  simp only [Law.avg_mix, cut]
  field_simp
  ring

def crossings (s : Law K X → K) (qs : List (Law K X)) : List (Law K X) :=
  qs ++ qs.flatMap fun x => if hx : 0 < s x then
      qs.flatMap fun y => if hy : s y < 0 then [Law.mix (cut hx hy) x y] else []
    else []

lemma old_mem (s : Law K X → K) {q : Law K X} {qs : List (Law K X)} (hq : q ∈ qs) :
    q ∈ crossings s qs := List.mem_append_left _ hq

lemma cut_mem {s : Law K X → K} {qs : List (Law K X)} {x y : Law K X}
    (hx : x ∈ qs) (hy : y ∈ qs) (hp : 0 < s x) (hn : s y < 0) :
    Law.mix (cut hp hn) x y ∈ crossings s qs := by
  apply List.mem_append_right
  refine List.mem_flatMap.mpr ⟨x, hx, ?_⟩
  rw [dif_pos hp]
  refine List.mem_flatMap.mpr ⟨y, hy, ?_⟩
  rw [dif_pos hn]; exact List.mem_cons_self

variable {I : Type} (M : I → X → K) (base : I)

/-- Best pure response on the rows processed so far. -/
def peak : List I → Law K X → K
  | [], q => q.avg (M base)
  | i :: is, q => max (q.avg (M i)) (peak is q)

omit [IsStrictOrderedRing K] in
lemma peak_le {is : List I} {q : Law K X} {b : K}
    (h : ∀ i ∈ base :: is, q.avg (M i) ≤ b) : peak M base is q ≤ b := by
  induction is with
  | nil => exact h base (by simp)
  | cons i is ih =>
    exact max_le (h i (by simp)) (ih fun j hj => h j (by simp_all only [List.mem_cons]; tauto))

omit [IsStrictOrderedRing K] in
lemma le_peak {is : List I} {i : I} (hi : i ∈ base :: is) (q : Law K X) :
    q.avg (M i) ≤ peak M base is q := by
  induction is with
  | nil => simp at hi; subst i; exact le_rfl
  | cons j is ih =>
    rw [peak]
    by_cases h : i = j
    · subst i; exact le_max_left _ _
    · exact (ih (by simpa [h] using hi)).trans (le_max_right _ _)

def slope (i : I) (is : List I) (q : Law K X) := q.avg (M i) - peak M base is q

def frontier (qs : List (Law K X)) : List I → List (Law K X)
  | [] => qs
  | i :: is => crossings (slope M base i is) (frontier qs is)

lemma mem_frontier {q : Law K X} {qs : List (Law K X)} (hq : q ∈ qs) (is : List I) :
    q ∈ frontier M base qs is := by
  induction is with
  | nil => exact hq
  | cons _ _ ih => exact old_mem _ ih

/-- A breakpoint certifies compatibility of two constraints. The old peak
may lie *below* its chord; the newly inserted row meets that chord. -/
private lemma chord (i : I) (is : List I) (x y : Law K X)
    (hp : 0 < slope M base i is x) (hn : slope M base i is y < 0) :
    let a := slope M base i is x
    let b := slope M base i is y
    (a - b) * peak M base (i :: is) (.mix (cut hp hn) x y) ≤
      -b * peak M base is x + a * peak M base is y := by
  let a := slope M base i is x
  let b := slope M base i is y
  have hab : 0 < a - b := sub_pos.mpr (hn.trans hp)
  apply (le_div_iff₀' hab).mp
  apply peak_le
  intro j hj
  rw [le_div_iff₀' hab, cut_eval]
  by_cases h : j = i
  · subst j; dsimp [a, b, slope]; exact le_of_eq (by ring)
  · have hj' : j ∈ base :: is := by simpa [h] using hj
    exact add_le_add (mul_le_mul_of_nonneg_left (le_peak M base hj' x) (neg_nonneg.mpr hn.le))
      (mul_le_mul_of_nonneg_left (le_peak M base hj' y) hp.le)

/-- `u` is the already committed contribution and `r` the unassigned mass. -/
def nextCoin (i : I) (is : List I) (qs : List (Law K X)) (v : K) (u : X → K) (r : K) :=
  share (fun q => v - (q.avg u + r * peak M base is q))
    (fun q => r * slope M base i is q) qs

private theorem lift_step {i : I} {is : List I} {qs : List (Law K X)}
    {v : K} {u : X → K} {r : K} (hr : 0 ≤ r)
    (h : ∀ q ∈ crossings (slope M base i is) qs,
      v ≤ q.avg u + r * peak M base (i :: is) q) :
    let t := (nextCoin M base i is qs v u r).val
    ∀ q ∈ qs, v ≤ q.avg (fun x => u x + r * t * M i x) + r * (1 - t) * peak M base is q := by
  let D := fun q : Law K X => v - (q.avg u + r * peak M base is q)
  let S := fun q => r * slope M base i is q
  have one : ∀ q ∈ qs, D q ≤ max 0 (S q) := by
    intro q hq
    have H := h _ (old_mem _ hq)
    rw [peak] at H
    unfold D S slope
    rcases le_total (q.avg (M i)) (peak M base is q) with hl | hl
    · rw [max_eq_right hl] at H; exact le_max_of_le_left (by linarith)
    · rw [max_eq_left hl] at H; exact le_max_of_le_right (by linarith)
  have two : ∀ x ∈ qs, ∀ y ∈ qs, 0 < S x → S y < 0 → S x * D y ≤ S y * D x := by
    intro x hx y hy hs ht
    have hp : 0 < slope M base i is x := pos_of_mul_pos_right hs hr
    have hn : slope M base i is y < 0 := neg_of_mul_neg_right ht hr
    have H := h _ (cut_mem hx hy hp hn)
    have w := mul_le_mul_of_nonneg_left H (sub_nonneg.mpr (hn.trans hp).le)
    rw [mul_add, cut_eval] at w
    have z := mul_le_mul_of_nonneg_left (chord M base i is x y hp hn) hr
    unfold S; rw [mul_assoc, mul_assoc]; apply mul_le_mul_of_nonneg_left _ hr
    unfold D; linarith only [w, z]
  intro t q hq
  rw [Law.add, Law.scale]
  have hs : D q ≤ t * S q := share_spec one two q hq
  unfold D S slope at hs
  linarith only [hs]

/-- Back substitution. The return value is a private sampler for a pure program. -/
def recover (qs : List (Law K X)) (v : K) : List I → (X → K) → K → Law K I
  | [], _, _ => .pure base
  | i :: is, u, r =>
    let t := nextCoin M base i is (frontier M base qs is) v u r
    .mix t (.pure i) (recover qs v is (fun x => u x + r * t.val * M i x) (r * (1 - t.val)))

theorem recover_spec (qs : List (Law K X)) (v : K) (is : List I) (u : X → K) (r : K)
    (hr : 0 ≤ r) (h : ∀ q ∈ frontier M base qs is, v ≤ q.avg u + r * peak M base is q) :
    ∀ q ∈ qs, v ≤ q.avg u + r * (recover M base qs v is u r).avg (fun i => q.avg (M i)) := by
  induction is generalizing u r with
  | nil => exact h
  | cons i is ih =>
    let t := nextCoin M base i is (frontier M base qs is) v u r
    intro q hq
    have H := ih _ _ (mul_nonneg hr (sub_nonneg.mpr t.property.2)) (lift_step M base hr h) q hq
    rw [Law.add, Law.scale] at H
    rw [recover, Law.avg_mix, Law.avg_pure]
    dsimp only [t] at H
    linarith only [H]

end Control.Sweep
