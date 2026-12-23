module

public import ToTuring.Lib.Int

/-! Euclid with the least absolute remainder needs at most one division per binary digit.
The state uses two naturals and its encoded length never increases. -/

@[expose] public section

namespace Groundwork.PolyT

private def euclid (p : ℕ × ℕ) (_ : Bool) : ℕ × ℕ :=
  if p.1 = 0 then p else (min (p.2 % p.1) (p.1 - p.2 % p.1), p.1)

private theorem gcd_min {r a : ℕ} (h : r ≤ a) :
    Nat.gcd (min r (a - r)) a = Nat.gcd r a := by
  rcases le_total r (a - r) with hr | hr
  · rw [min_eq_left hr]
  · rw [min_eq_right hr, ← Nat.gcd_sub_self_right (Nat.sub_le a r),
      Nat.sub_sub_self h, Nat.gcd_sub_self_left h, Nat.gcd_comm]

private theorem euclid_correct (w : List Bool) (a b : ℕ) (ha : a < 2 ^ w.length) :
    (w.foldl euclid (a, b)).2 = Nat.gcd a b := by
  induction w generalizing a b with
  | nil =>
    simp only [List.length_nil, pow_zero] at ha
    simp [show a = 0 by omega]
  | cons e w ih =>
    rw [List.length_cons, pow_succ] at ha
    rw [List.foldl_cons, euclid]
    simp only
    split
    · subst a
      exact ih 0 b (by positivity)
    · rw [ih _ _ (by omega), gcd_min (Nat.mod_lt b (by omega : 0 < a)).le,
        ← Nat.gcd_rec]

private theorem euclid_length (p : ℕ × ℕ) (e : Bool) : len (euclid p e) ≤ len p := by
  obtain ⟨a,b⟩ := p
  unfold euclid
  split
  · exact le_rfl
  · simp only [len_pair]
    have := len_nat_mono ((min_le_left (b % a) (a - b % a)).trans (Nat.mod_le b a))
    omega

@[fun_prop] theorem gcd {α : Type} [Enc α] {f g : α → ℕ} (hf : PolyT f) (hg : PolyT g) :
    PolyT (fun x => Nat.gcd (f x) (g x)) := by
  have h := foldl_add (l := fun x => Nat.bits (f x)) (a := fun x => (f x, g x))
    (g := fun _ => euclid) hf.bits (hf.prodMk hg) (by unfold euclid; fun_prop)
    ⟨fun _ => 0, PB.const 0, fun _ c e _ => euclid_length c e⟩
  exact h.snd.congr fun x => euclid_correct _ _ _ (by rw [Nat.size_eq_bits_len]; exact Nat.lt_size_self _)

end Groundwork.PolyT
