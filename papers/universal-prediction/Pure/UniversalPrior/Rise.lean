import Pure.UniversalPrior.Live
import Pure.UniversalPrior.Transfer

namespace UniversalPrior
open Finset
variable {k : ℕ} {x y z : Word} {a b : ℕ} {s t : State} {A : Offer} {f : ℕ → Cmd}

/-- Recover the instant of entry. Looking at a later state would include
payments inside the last child itself. -/
theorem Live.entry (hk : 0 < k) (ha : a < 2^k) (hy : Live A k f (kid k x a)) :
    ∃ n, x ∈ (run A k f n).1 ∧ visit k (run A k f n) x a ∧ ¬charge k (run A k f n) x a := by
  obtain ⟨n,hn⟩ := hy.1
  induction n with
  | zero =>
    have he : kid k x a = [] := List.mem_singleton.mp hn
    have := congrArg List.length he; rw [kid_length,List.length_nil] at this; omega
  | succ n ih =>
    by_cases he : kid k x a ∈ (run A k f n).1
    · exact ih he
    have ho := hy.openAt (n+1)
    rw [run] at hn ho
    unfold step at hn ho; dsimp only at hn ho
    split at hn
    · next hx =>
      split at hn
      · exact (he hn).elim
      · next hs =>
        split at hn
        · next hv =>
          split at hn
          · next hc =>
            rw [if_pos hx,if_neg hs,if_pos hv,if_pos hc] at ho
            exact (ho (List.mem_cons.mpr (Or.inl ((List.mem_cons.mp hn).resolve_right he)))).elim
          · next hc =>
            have hEq := (List.mem_cons.mp hn).resolve_right he
            obtain ⟨he1,he2⟩ := kid_eq ha hv.1 hEq
            rw [he1,he2]; exact ⟨n,hx,hv,hc⟩
        · exact (he hn).elim
    · exact (he hn).elim

namespace Search
variable {r p : Word → ℝ} (h : Search A k f r p)
include h

theorem low (hx : Live A k f x) (hy : Live A k f (kid k x 0)) : r x ≤ 2 + 1/(2:ℝ)^k := by
  apply (h.live_bound hx).trans
  apply add_le_add le_rfl
  apply (h.lim x).2
  rintro _ ⟨n,rfl⟩
  obtain ⟨m,hm⟩ := hx.1
  let t := max n m
  apply ((growth h.pos A f (le_max_left n m)).amt x).trans
  let s := run A k f t
  have tr : Tree k s := tree_run h.pos A f t
  have hxo : x ∈ s.1 := (growth h.pos A f (le_max_right n m)).seen x hm
  have hxn : x ∉ s.2.2 := fun c => hx.openAt t (tr.mark _ c)
  have he := addavg (paid_add s.2.2) x k
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.two_pow_pos k))] at he
  · have ht : paid s.2.2 (x ++ bits k 0) ≤ 1 := by
      apply (h.amt_le t _).trans
      exact (h.live_cap hy).trans ((div_le_one (by positivity)).mpr h.large)
    apply (le_div_iff₀' (by positivity)).mpr
    exact he.symm.le.trans ht
  · intro b hb hn
    exact tr.unentered hxo hxn (fun hb' => hy.openAt t (tr.prev _ _ (mem_range.mp hb) hb' 0 (by omega)))

theorem high (hx : Live A k f x) (hy : Live A k f (kid k x (2^k-1))) :
    2 + 2/(2:ℝ)^k < r x := by
  let L := 2^k - 1
  have hL : L + 1 = 2^k := Nat.sub_add_cancel (Nat.two_pow_pos k)
  have hLt : L < 2^k := by omega
  obtain ⟨n,ho,hv,hc⟩ := hy.entry h.pos hLt
  let s := run A k f n
  have tr : Tree k s := tree_run h.pos A f n
  have hzero : paid s.2.2 (x ++ bits k L) = 0 :=
    tr.unentered ho (fun m => hx.openAt n (tr.mark _ m)) hv.2.2.1
  have hgt : 4/(2:ℝ)^k < paid s.2.2 x := lt_of_not_ge (fun hle => hc ⟨hL,hle⟩)
  have hp := addavg (paid_add s.2.2) x k
  have hr := superavg h.super x k
  rw [← hL,sum_range_succ,hzero,add_zero] at hp
  rw [← hL,sum_range_succ] at hr
  have ht : ∑ a ∈ range L, (2 + paid s.2.2 (x ++ bits k a)) ≤
      ∑ a ∈ range L, r (x ++ bits k a) :=
    sum_le_sum fun a ha => (h.certificate n _ (hv.2.1 _ (mem_range.mp ha))).le
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul,hp] at ht
  have hm : 0 < (2:ℝ)^k := by positivity
  have hnum : (L:ℝ) + 1 = (2:ℝ)^k := by exact_mod_cast hL
  have hcost := (div_lt_iff₀' hm).mp hgt
  rw [← lt_sub_iff_add_lt',div_lt_iff₀' hm]
  have hn := h.super.nonneg (x ++ bits k L)
  linarith

theorem witness_on (hd : Dominant r) {α : ℕ → Bool} (hα : ∀ n, Live A k f (pref α (n*k))) :
    Random α ∧ Errors r α ∧ DenseErrors r α := by
  refine transfer h.super hd α k h.pos ?_ ?_ ?_
  · intro n
    have hb := (h.live_cap (hα n)).trans ((div_le_one (by positivity)).mpr h.large)
    linarith [h.live_bound (hα n)]
  · intro n he; exact h.low (hα n) (by rw [kid,← he]; exact hα (n+1))
  · intro n he; exact h.high (hα n) (by rw [kid,← he]; exact hα (n+1))
theorem witness (hd : Dominant r) : ∃ α, Random α ∧ Errors r α ∧ DenseErrors r α := by
  obtain ⟨α,hα⟩ := branch k h.pos (Live A k f) h.rootLive (fun _ => h.live_child)
  exact ⟨α,h.witness_on hd hα⟩

end Search
end UniversalPrior
