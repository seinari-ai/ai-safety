module

public import BSG.RatPoly
public import BSG.RatSize

/-! Size bounds for rational computations. Measuring the larger of the two component words
avoids repeatedly charging the accumulated denominator when adding fractions. -/

@[expose] public section

namespace Groundwork

theorem num_lt_two_pow_len (q : ℚ) : q.num.natAbs < 2 ^ len q := by
  rw [← Nat.size_le, len_rat_size]; omega

theorem den_lt_two_pow_len (q : ℚ) : q.den < 2 ^ len q := by
  rw [← Nat.size_le, len_rat_size]; omega

theorem len_le_of_num_den_le {q : ℚ} {k : ℕ} (hn : q.num.natAbs ≤ 2 ^ k)
    (hd : q.den ≤ 2 ^ k) : len q ≤ 6 * k + 15 := by
  have h := Nat.size_le_size hn
  have h' := Nat.size_le_size hd
  rw [Nat.size_pow] at h h'
  rw [len_rat_size]; omega

private theorem abs_num_den (q : ℚ) : |q| = (q.num.natAbs : ℚ) / q.den := by
  conv_lhs => rw [← Rat.num_div_den q, abs_div, abs_of_nonneg (Nat.cast_nonneg q.den : (0 : ℚ) ≤ q.den)]
  rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]

theorem abs_le_two_pow_len (q : ℚ) : |q| ≤ 2 ^ len q := by
  rw [abs_num_den]
  apply (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos : (1 : ℚ) ≤ q.den)).trans
  exact_mod_cast (num_lt_two_pow_len q).le

theorem one_div_two_pow_len_le_abs {q : ℚ} (hq : q ≠ 0) : 1 / 2 ^ len q ≤ |q| := by
  rw [abs_num_den]
  apply div_le_div₀ (Nat.cast_nonneg _) _ (by exact_mod_cast q.den_pos)
  · exact_mod_cast (den_lt_two_pow_len q).le
  · exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq))

/-- The length of the larger unsigned component, in symbols of the machine alphabet. -/
def ratHeight (q : ℚ) := max (len q.num.natAbs) (len q.den)

private theorem height_parts (q : ℚ) : ratHeight q + 5 ≤ len q ∧ len q ≤ 2 * ratHeight q + 5 := by
  simp only [ratHeight, len_rat, len_int, len_nat]; omega

theorem ratHeight_le_len (q : ℚ) : ratHeight q ≤ len q := by have := height_parts q; omega

theorem len_le_ratHeight (q : ℚ) : len q ≤ 2 * ratHeight q + 5 := (height_parts q).2

theorem len_le_of_unit_den_dvd {q : ℚ} {D : ℕ} (h0 : 0 ≤ q) (h1 : q ≤ 1)
    (hd : q.den ∣ D) (hD : 0 < D) : len q ≤ 2 * len D + 5 := by
  rw [Rat.le_iff] at h0 h1
  simp only [Rat.num_zero, Rat.den_zero, Rat.num_one, Rat.den_one, Nat.cast_one,
    zero_mul, one_mul, mul_one] at h0 h1
  have h := Nat.le_of_dvd hD hd
  have hn : q.num.natAbs ≤ D := by omega
  have hh : ratHeight q ≤ len D := max_le (len_nat_mono hn) (len_nat_mono h)
  have := len_le_ratHeight q
  omega

private theorem height_mkRat (n : ℤ) {d : ℕ} (hd : d ≠ 0) :
    ratHeight (mkRat n d) ≤ max (len n.natAbs) (len d) := by
  simp only [ratHeight, Rat.num_mkRat, Rat.den_mkRat, hd, ite_false]
  exact max_le_max (len_nat_mono (Int.natAbs_ediv_le_natAbs _ _)) (len_nat_mono (Nat.div_le_self _ _))

private theorem len_cross (q r : ℚ) :
    len (q.num * (r.den : ℤ)).natAbs ≤ ratHeight q + ratHeight r := by
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact (PolyT.len_mul_le _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_right _ _))

private theorem len_den_mul (q r : ℚ) : len (q.den * r.den) ≤ ratHeight q + ratHeight r :=
  (PolyT.len_mul_le _ _).trans (Nat.add_le_add (le_max_right _ _) (le_max_right _ _))

theorem ratHeight_add_le (q r : ℚ) : ratHeight (q + r) ≤ ratHeight q + ratHeight r + 3 := by
  rw [Rat.add_def']
  apply (height_mkRat _ (mul_ne_zero q.den_ne_zero r.den_ne_zero)).trans
  refine max_le ?_ ((len_den_mul q r).trans (Nat.le_add_right _ _))
  let a := q.num * (r.den : ℤ)
  let b := r.num * (q.den : ℤ)
  have hs := Int.natAbs_add_le a b
  have h : len (max a.natAbs b.natAbs) ≤ ratHeight q + ratHeight r := by
    rcases le_total a.natAbs b.natAbs with h | h
    · rw [max_eq_right h, Nat.add_comm]; exact len_cross r q
    · rw [max_eq_left h]; exact len_cross q r
  exact (PolyT.len_le_of_le_dbl (a := (a + b).natAbs) (c := max a.natAbs b.natAbs)
    (by omega)).trans (Nat.add_le_add_right h 3)

theorem ratHeight_neg (q : ℚ) : ratHeight (-q) = ratHeight q := by
  simp only [ratHeight, Rat.num_neg_eq_neg_num, Rat.den_neg_eq_den, Int.natAbs_neg]

theorem ratHeight_sub_le (q r : ℚ) : ratHeight (q - r) ≤ ratHeight q + ratHeight r + 3 := by
  rw [sub_eq_add_neg]; simpa only [ratHeight_neg] using ratHeight_add_le q (-r)

theorem ratHeight_mul_le (q r : ℚ) : ratHeight (q * r) ≤ ratHeight q + ratHeight r := by
  rw [Rat.mul_def']
  apply (height_mkRat _ (mul_ne_zero q.den_ne_zero r.den_ne_zero)).trans
  rw [Int.natAbs_mul]
  exact max_le ((PolyT.len_mul_le _ _).trans (Nat.add_le_add (le_max_left _ _) (le_max_left _ _)))
    (len_den_mul q r)

theorem ratHeight_inv_le (q : ℚ) : ratHeight q⁻¹ ≤ ratHeight q := by
  rw [ratHeight, Rat.num_inv, Int.natAbs_mul, Int.natAbs_natCast, Rat.den_inv]
  have h : q.num.sign.natAbs ≤ 1 := by
    rcases lt_trichotomy q.num 0 with h | h | h
    · rw [Int.sign_eq_neg_one_of_neg h]; decide
    · rw [h]; decide
    · rw [Int.sign_eq_one_of_pos h]; decide
  apply max_le
  · exact (len_nat_mono ((Nat.mul_le_mul_right q.den h).trans (one_mul q.den).le)).trans
      (le_max_right _ _)
  · split
    · exact (len_nat_mono q.den_pos).trans (le_max_right _ _)
    · exact le_max_left _ _

theorem ratHeight_div_le (q r : ℚ) : ratHeight (q / r) ≤ ratHeight q + ratHeight r := by
  rw [div_eq_mul_inv]
  exact (ratHeight_mul_le q r⁻¹).trans (Nat.add_le_add_left (ratHeight_inv_le r) _)

private theorem height_fold (op : ℚ → ℚ → ℚ)
    (hop : ∀ a b, ratHeight (op a b) ≤ ratHeight a + ratHeight b + 3) (l : List ℚ) (a : ℚ) :
    ratHeight (l.foldl op a) ≤ ratHeight a + len l := by
  induction l generalizing a with
  | nil => simp
  | cons q l ih =>
    rw [List.foldl_cons, len_cons]
    have := ih (op a q)
    have := hop a q
    have := height_parts q
    omega

namespace PolyT

variable {α : Type} [Enc α] {l : α → List ℚ}

/-- Any prefix of a sum or product has length linear in the entire input list. -/
private theorem foldQ (op : ℚ → ℚ → ℚ) (a : ℚ) (hl : PolyT l)
    (hp : PolyT fun p : α × ℚ × ℚ => op p.2.1 p.2.2)
    (hop : ∀ u v, ratHeight (op u v) ≤ ratHeight u + ratHeight v + 3) :
    PolyT fun x => (l x).foldl op a := by
  obtain ⟨_, t, ht, _, _, hlen⟩ := hl.elim
  refine foldl (g := fun _ => op) hl (const a) hp
    ⟨fun n => 2 * (ratHeight a + t n) + 5,
      ((PB.const 2).mul ((PB.const _).add ht)).add (PB.const 5), fun x k => ?_⟩
  have h := len_append ((l x).take k) ((l x).drop k)
  rw [List.take_append_drop] at h
  have := two_le_len_list ((l x).drop k)
  have := hlen x
  have := height_fold op hop ((l x).take k) a
  apply (len_le_ratHeight _).trans
  dsimp only
  omega

@[fun_prop] theorem sumQ (hl : PolyT l) : PolyT (fun x => (l x).sum) := by
  simp only [List.sum_eq_foldl]
  exact foldQ (· + ·) 0 hl (by fun_prop) ratHeight_add_le

@[fun_prop] theorem prodQ (hl : PolyT l) : PolyT (fun x => (l x).prod) := by
  simp only [List.prod_eq_foldl]
  exact foldQ (· * ·) 1 hl (by fun_prop) fun a b =>
    (ratHeight_mul_le a b).trans (Nat.le_add_right _ _)

end PolyT
end Groundwork
