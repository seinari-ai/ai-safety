import Pure.UniversalPrior.Core
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Range

/-! A fair, primitive-recursive bet against a fixed word. Its capital multiplies
by `1 + 1/B` for `B = 2 * 2^length` on a miss and by at least half that on a hit. Bounded capital
therefore forces a linear number of hits in disjoint blocks. -/
namespace UniversalPrior
namespace PatternBet

-- Unread target, numerator, denominator minus one, next stake in numerator units.
private abbrev State := Word × ℕ × ℕ × ℕ
private def scale (p : Word) := 2 * 2 ^ p.length

-- At a block boundary change units without changing capital.
private def reset (p : Word) (z : State) : State :=
  if z.1 = [] then
    (p, z.2.1 * scale p, (z.2.2.1 + 1) * scale p - 1, z.2.1)
  else z

private def bet (p : Word) (z : State) (b : Bool) : State :=
  let a := min z.2.2.2 z.2.1
  reset p (if b = z.1.headI then (z.1.tail, z.2.1 - a, z.2.2.1, 2*a)
           else (z.1.tail, z.2.1 + a, z.2.2.1, 0))

private def play (p x : Word) : State := x.foldl (bet p) (reset p ([], 1, 0, 0))
private noncomputable def cash (z : State) := val (z.2.1, z.2.2.1)
private noncomputable def capital (p x : Word) := cash (play p x)

open Primrec in
private theorem play_prim (p : Word) : Primrec (play p) := by
  have hr : Primrec (reset p) := by
    have w : Primrec (fun z : State => z.2.1) := fst.comp snd
    have d : Primrec (fun z : State => z.2.2.1) := fst.comp (snd.comp snd)
    exact Primrec.ite (Primrec.eq.comp fst (const [])) ((const p).pair ((nat_mul.comp w (const (scale p))).pair
      ((nat_sub.comp (nat_mul.comp (nat_add.comp d (const 1)) (const (scale p)))
        (const 1)).pair w))) .id
  have hb : Primrec (Function.uncurry (bet p)) := by
    have t : Primrec (fun z : State × Bool => z.1.1) := fst.comp fst
    have w : Primrec (fun z : State × Bool => z.1.2.1) := fst.comp (snd.comp fst)
    have d : Primrec (fun z : State × Bool => z.1.2.2.1) := fst.comp (snd.comp (snd.comp fst))
    have a := nat_min.comp (snd.comp (snd.comp (snd.comp fst))) w
    exact hr.comp (Primrec.ite (Primrec.eq.comp snd (list_headI.comp t))
      ((list_tail.comp t).pair ((nat_sub.comp w a).pair (d.pair (nat_mul.comp (const 2) a))))
      ((list_tail.comp t).pair ((nat_add.comp w a).pair (d.pair (const 0)))))
  exact list_foldl (h := fun _ z => bet p z.1 z.2) .id (const _) (hb.comp snd).to₂

private theorem lower (p : Word) : Lower (capital p) := by
  have h := (play_prim p).comp (Primrec.fst (β := ℕ))
  exact ⟨_, (Primrec.fst.comp (Primrec.snd.comp h)).pair
    (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp h))),
    fun _ _ => le_rfl, fun _ _ hq => ⟨0, hq⟩⟩

private theorem reset_cash (p t : Word) (w d a : ℕ) :
    cash (reset p (t,w,d,a)) = val (w,d) := by
  have hb : 0 < scale p := by unfold scale; positivity
  have he : (d + 1) * scale p - 1 + 1 = (d + 1) * scale p :=
    Nat.sub_add_cancel (Nat.mul_pos (by omega) hb)
  by_cases ht : t = []
  · simp only [reset, ht, if_true, cash, val, ← Nat.cast_add_one, he, Nat.cast_mul]
    exact mul_div_mul_right _ _ (by positivity)
  · simp [reset, ht, cash]

private theorem fair (p : Word) : Super (capital p) := by
  refine ⟨fun x => by unfold capital cash val; positivity, ?_, ?_⟩
  · simp [capital, play, reset_cash, val]
  intro x
  simp only [capital, play, List.foldl_append, List.foldl_cons, List.foldl_nil]
  generalize List.foldl _ _ x = z
  obtain ⟨t,w,d,a⟩ := z
  cases ht : t.headI <;>
    simp [bet, ht, reset_cash] <;>
    simp [cash, val] <;> exact le_of_eq (by ring)

-- The wager doubles on a matching bit and stops at the first mismatch.
private theorem settle (p t x : Word) (w d a : ℕ) (hlen : x.length = t.length)
    (funded : 2 ^ t.length * a ≤ w + a) :
    x.foldl (bet p) (reset p (t,w,d,a)) =
      reset p ([], if x = t then w + a - 2 ^ t.length * a else w + a, d, 0) := by
  induction t generalizing x w a with
  | nil =>
    have : x = [] := List.length_eq_zero_iff.mp hlen
    simp [this, reset]
  | cons b t ih =>
    cases x with
    | nil => simp at hlen
    | cons c x =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.length_cons, pow_succ, mul_assoc] at funded
      have ha : a ≤ w := by
        have : 1 * (2 * a) ≤ 2 ^ t.length * (2 * a) := Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by decide))
        omega
      have start : reset p (b::t,w,d,a) = (b::t,w,d,a) := by simp [reset]
      rw [List.foldl_cons, start]
      simp only [bet, List.headI_cons, List.tail_cons, min_eq_left ha]
      by_cases h : c = b
      · subst c
        have hw : w - a + 2*a = w + a := by omega
        simp only [if_true, List.cons.injEq, true_and, List.length_cons, pow_succ, mul_assoc]
        rw [ih x (w-a) (2*a) hlen (by rw [hw]; exact funded), hw]
      · simp only [h, if_false, List.cons.injEq, false_and]
        rw [ih x (w+a) 0 hlen (by simp)]
        simp

private noncomputable def growth (p : Word) : ℝ := (scale p + 1 : ℝ) / (scale p : ℝ)

private theorem block (p x : Word) (hp : p ≠ []) (hx : x.length = p.length) (w d : ℕ) :
    ∃ u v, x.foldl (bet p) (reset p ([],w,d,0)) = reset p ([],u,v,0) ∧
      val (w,d) * growth p ≤ val (u,v) * (if x = p then 2 else 1) := by
  let v := (d + 1) * scale p - 1
  let u := if x = p then w * scale p + w - 2 ^ p.length * w else w * scale p + w
  have hb : 0 < scale p := by unfold scale; positivity
  have hv : v + 1 = (d + 1) * scale p := Nat.sub_add_cancel (Nat.mul_pos (by omega) hb)
  have hw : w * scale p = 2 * (2 ^ p.length * w) := by unfold scale; ring
  refine ⟨u,v,?_,?_⟩
  · have he : reset p ([],w,d,0) = reset p (p,w*scale p,v,w) := by simp [reset, hp, v]
    rw [he]
    exact settle p p x _ _ _ hx (by rw [hw]; omega)
  · unfold val growth
    simp only [← Nat.cast_add_one, hv, Nat.cast_mul]
    rw [div_mul_div_comm, div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (by positivity)
    by_cases h : x = p
    · rw [if_pos h]
      exact_mod_cast (show w * (scale p + 1) ≤ u * 2 by
        dsimp [u]; rw [if_pos h, Nat.mul_add, hw]; omega)
    · rw [if_neg h]
      exact_mod_cast (show w * (scale p + 1) ≤ u * 1 by simp [u, h, Nat.mul_add])

private def hits (α : ℕ → Bool) (p : Word) (n : ℕ) :=
  (Finset.range n).filter (fun i => pref α ((i+1)*p.length) = pref α (i*p.length) ++ p)

private theorem payoff (α : ℕ → Bool) (p : Word) (hp : p ≠ []) (n : ℕ) :
    ∃ w d, play p (pref α (n*p.length)) = reset p ([],w,d,0) ∧
      growth p ^ n ≤ val (w,d) * 2 ^ (hits α p n).card := by
  induction n with
  | zero => exact ⟨1,0,by simp [play, pref], by simp [hits, val]⟩
  | succ n ih =>
    obtain ⟨w,d,hw,hg⟩ := ih
    let x := List.ofFn (fun i : Fin p.length => α (n * p.length + i.val))
    have hx : x.length = p.length := by simp [x]
    have he : pref α ((n+1)*p.length) = pref α (n*p.length) ++ x := by
      rw [Nat.succ_mul]; unfold pref; rw [List.ofFn_add]; rfl
    obtain ⟨u,v,hu,hr⟩ := block p x hp hx w d
    refine ⟨u,v,?_,?_⟩
    · rw [he, play, List.foldl_append, ← play, hw, hu]
    · have hc : (2:ℝ) ^ (hits α p (n+1)).card =
          (if x = p then 2 else 1) * 2 ^ (hits α p n).card := by
        unfold hits
        rw [Finset.range_add_one, Finset.filter_insert, he]
        by_cases h : x = p <;> simp [h, pow_succ, mul_comm]
      rw [hc, pow_succ, ← mul_assoc]
      calc
        _ ≤ val (w,d) * 2 ^ (hits α p n).card * growth p :=
          mul_le_mul_of_nonneg_right hg (by unfold growth; positivity)
        _ = val (w,d) * growth p * 2 ^ (hits α p n).card := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hr (by positivity)

end PatternBet
open PatternBet

/-- Every nonempty word gets at least half its fair-coin frequency on its own block grid,
up to an additive constant.
`K` absorbs the sequence-dependent capital bound. -/
theorem patternDensity {α : ℕ → Bool} (h : Random α) (p : Word) (hp : p ≠ []) :
    ∃ K : ℕ, ∀ n, n ≤ (2 * 2 ^ p.length) * (((Finset.range n).filter
      (fun i => pref α ((i+1)*p.length) = pref α (i*p.length) ++ p)).card + K) := by
  obtain ⟨C,hC⟩ := h _ (fair p) (lower p)
  let B := scale p
  have hpos : (0:ℝ) < B := by unfold B scale; positivity
  have hg : 1 < growth p := (one_lt_div hpos).mpr (by linarith)
  have hB : 2 ≤ growth p ^ B := by
    have he : growth p = 1 + 1 / (B:ℝ) := by
      unfold growth; rw [add_div, div_self hpos.ne']
    rw [he]
    have hpow := one_add_mul_le_pow (by linarith [show (0:ℝ) ≤ 1 / (B:ℝ) by positivity] : (-2:ℝ) ≤ 1 / B) B
    rw [← mul_div_assoc, mul_one, div_self hpos.ne', one_add_one_eq_two] at hpow
    exact hpow
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt C (by norm_num : (1:ℝ) < 2)
  refine ⟨K,fun n => ?_⟩
  obtain ⟨w,d,hw,hle⟩ := payoff α p hp n
  have hc := hC (n*p.length)
  rw [capital, hw, reset_cash] at hc
  have hpow : growth p ^ n ≤ growth p ^ (B * ((hits α p n).card + K)) := calc
    _ ≤ (2:ℝ)^K * 2^(hits α p n).card := hle.trans
      (mul_le_mul_of_nonneg_right (hc.trans hK.le) (by positivity))
    _ = (2:ℝ)^((hits α p n).card + K) := by rw [mul_comm, pow_add]
    _ ≤ _ := by rw [pow_mul]; exact pow_le_pow_left₀ (by norm_num) hB _
  exact le_of_not_gt fun hlt => (pow_lt_pow_right₀ hg hlt).not_ge hpow

/-- Disjoint pairs of `k` zeroes and `k` ones. -/
theorem recurrentDensity {α : ℕ → Bool} (h : Random α) (k : ℕ) (hk : 0 < k) :
    ∃ B K : ℕ, ∀ n, n ≤ B * (((Finset.range n).filter (fun i =>
      pref α ((2*i+2)*k) = pref α (2*i*k) ++ List.replicate k false ++ List.replicate k true)).card + K) := by
  let p := List.replicate k false ++ List.replicate k true
  have hl : p.length = 2*k := by simp [p, two_mul]
  have hp : p ≠ [] := fun he => by rw [he, List.length_nil] at hl; omega
  have ha : ∀ i : ℕ, (i+1)*(2*k) = (2*i+2)*k := fun i => by ring
  have hb : ∀ i : ℕ, i*(2*k) = 2*i*k := fun i => by ring
  refine ⟨2 * 2 ^ (2*k), ?_⟩
  simpa only [hl, ha, hb, List.append_assoc] using patternDensity h p hp

theorem recur {α : ℕ → Bool} (h : Random α) (k : ℕ) (hk : 0 < k) (N : ℕ) :
    ∃ n ≥ N, pref α ((n+2)*k) = pref α (n*k) ++ List.replicate k false ++ List.replicate k true := by
  obtain ⟨B,K,hB⟩ := recurrentDensity h k hk
  by_contra! hnone
  let n := B * (N + K) + 1
  have hsub : ((Finset.range n).filter (fun i =>
      pref α ((2*i+2)*k) = pref α (2*i*k) ++ List.replicate k false ++ List.replicate k true)) ⊆
      Finset.range N := by
    intro i hi
    exact Finset.mem_range.mpr (by_contra fun hlt => hnone (2*i) (by omega) (Finset.mem_filter.mp hi).2)
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  exact (Nat.lt_irrefl n) (Nat.lt_succ_of_le ((hB n).trans (Nat.mul_le_mul_left B (Nat.add_le_add_right hc K))))

end UniversalPrior
