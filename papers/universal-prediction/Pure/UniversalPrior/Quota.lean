import Pure.UniversalPrior.Geometry
import Mathlib.Tactic.FieldSimp
namespace UniversalPrior
open Finset
variable {k : ℕ} {x y z : Word} {a b : ℕ} {s t : State}

theorem Tree.update_cap (h : Tree k s) (hk : 0 < k) (hx : x ∈ s.1) (hv : visit k s x a)
    (hc : charge k s x a) (z : Word) (hz : z ∈ s.1) (hn : z ∉ s.2.2) :
    paid (kid k x a :: s.2.2) z ≤ 5/(2:ℝ)^k := by
  suffices ∀ n (w : Word), x.length < w.length + n → w ∈ s.1 → w ∉ s.2.2 →
      paid (kid k x a :: s.2.2) w ≤ 5/(2:ℝ)^k by
    exact this (x.length + 1) z (by omega) hz hn
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hw hw' hn'
    have hne := h.fresh hx hv _ hw'
    by_cases hp : w <+: kid k x a
    · have hpx := aligned_prev (h.aligned _ hw') (h.aligned _ hx) hp (fun he => hne (he ▸ List.prefix_rfl))
      by_cases he : w = x
      · subst w
        have hval : cyl x (kid k x a) = 1 / (2:ℝ)^k := by simp [cyl,hne,kid_pref]
        rw [paid_cons,hval]
        calc
          _ ≤ 1 / (2:ℝ)^k + 4 / (2:ℝ)^k := add_le_add le_rfl hc.2
          _ = _ := by rw [← add_div]; norm_num
      obtain ⟨b,hb,hbx⟩ := aligned_next (h.aligned _ hx) (h.aligned _ hw') hpx he
      have hbo := h.up _ hx _ (by rw [kid_length]; exact dvd_add (h.aligned _ hw') (dvd_refl k)) hbx
      have hbc : kid k w b ∉ s.2.1 := fun c => hv.2.2.2 _ c (hbx.trans (kid_pref ..))
      let D := kid k x a :: s.2.2
      have hs : ∀ j ∈ range (2^k), paid D (w ++ bits k j) ≤ 5/(2:ℝ)^k := by
        intro j hj
        have hj' := mem_range.mp hj
        change paid D (kid k w j) ≤ _
        by_cases ho : kid k w j ∈ s.1
        · have hm : kid k w j ∉ s.2.2 := by
            intro hm
            have hm' := h.last w j hj' hm
            rcases lt_or_eq_of_le (show b ≤ j by omega) with hlt|heq
            · exact hbc (h.prev w j hj' ho _ hlt)
            · exact hbc (heq.symm ▸ h.mark _ hm)
          exact ih (n-1) (by have := hpx.length_le; omega) _ (by rw [kid_length]; omega) ho hm
        · have hout : ¬kid k w j <+: kid k x a := by
            intro hjp
            have hjb := List.prefix_of_prefix_length_le hjp (hbx.trans (kid_pref k x a)) (by simp)
            exact ho ((hjb.eq_of_length (by simp)).symm ▸ hbo)
          have hback : ¬kid k x a <+: kid k w j := by
            intro hpp
            have hl := hpp.length_le
            rw [kid_length,kid_length] at hl
            exact he (hpx.eq_of_length_le (by omega))
          unfold D
          rw [paid_cons,disjoint_cyl hout hback,h.unentered hw' hn' ho]
          rw [zero_add]; positivity
      have hsum := Finset.sum_le_sum hs
      rw [addavg (paid_add D),sum_const,card_range,nsmul_eq_mul] at hsum
      push_cast at hsum
      exact le_of_mul_le_mul_left hsum (by positivity)
    · rw [paid_cons,disjoint_cyl hp hne,zero_add]
      exact h.cap w hw' hn'

end UniversalPrior
