import Pure.UniversalPrior.Invariant
namespace UniversalPrior
variable {k : ℕ} {x y z : Word} {a b : ℕ} {s t u : State} {A : Offer} {f : ℕ → Cmd}

structure Grows (s t : State) : Prop where
  seen : ∀ x ∈ s.1, x ∈ t.1
  done : ∀ x ∈ s.2.1, x ∈ t.2.1
  amt : ∀ x, paid s.2.2 x ≤ paid t.2.2 x
  frozen : ∀ x ∈ s.2.1, paid t.2.2 x = paid s.2.2 x

theorem Grows.refl (s) : Grows s s := ⟨fun _ h => h,fun _ h => h,fun _ => le_rfl,fun _ _ => rfl⟩
theorem Grows.trans (g : Grows s t) (h : Grows t u) : Grows s u :=
  ⟨fun x hx => h.seen _ (g.seen x hx),fun x hx => h.done _ (g.done x hx),
   fun x => (g.amt x).trans (h.amt x), fun x hx => (h.frozen _ (g.done x hx)).trans (g.frozen x hx)⟩

theorem Tree.grows (h : Tree k s) (A : Offer) (c : Cmd) : Grows s (step A k s c) := by
  unfold step; dsimp only
  split
  · next hx =>
    split
    · exact ⟨fun _ h => h, fun _ h => List.mem_cons_of_mem _ h,fun _ => le_rfl,fun _ _ => rfl⟩
    · split
      · next hv =>
        split
        · refine ⟨fun _ h => List.mem_cons_of_mem _ h, fun _ h => List.mem_cons_of_mem _ h,
            ?_,h.freeze hx hv⟩
          intro x; dsimp only; rw [paid_cons]; exact le_add_of_nonneg_left (cyl_nn ..)
        · exact ⟨fun _ h => List.mem_cons_of_mem _ h,fun _ h => h,fun _ => le_rfl,fun _ _ => rfl⟩
      · exact Grows.refl _
  · exact Grows.refl _

theorem growth (hk : 0 < k) (A : Offer) (f : ℕ → Cmd) {n m : ℕ} (hn : n ≤ m) :
    Grows (run A k f n) (run A k f m) := by
  induction m,hn using Nat.le_induction with
  | base => exact Grows.refl _
  | succ m _ ih => exact ih.trans ((tree_run hk A f m).grows A (f m))

/-- The facts needed after a quota scale has been selected by domination. -/
structure Search (A : Offer) (k : ℕ) (f : ℕ → Cmd) (r p : Word → ℝ) : Prop where
  pos : 0 < k
  large : 5 ≤ (2:ℝ)^k
  fair : ∀ c N, ∃ n ≥ N, f n = c
  super : Super r
  offer : ∀ x n, val (A (x,n)) ≤ r x
  approx : ∀ x q, q < r x → ∃ n, q < val (A (x,n))
  lim : ∀ x, IsLUB (Set.range fun n => paid (run A k f n).2.2 x) (p x)
  spike : ∀ x, p x = 1 → 3 < r x

namespace Search
variable {r p : Word → ℝ} (h : Search A k f r p)
include h

theorem amt_le (n : ℕ) (x : Word) : paid (run A k f n).2.2 x ≤ p x :=
  (h.lim x).1 ⟨n,rfl⟩

theorem stopped (n : ℕ) (hx : x ∈ (run A k f n).2.1) : p x = paid (run A k f n).2.2 x := by
  refine le_antisymm ((h.lim x).2 ?_) (h.amt_le n x)
  rintro _ ⟨m,rfl⟩
  rcases le_total m n with hle|hle
  · exact (growth h.pos A f hle).amt _
  · exact ((growth h.pos A f hle).frozen x hx).le

open Finset in
theorem exhausted (s : State) (x : Word) (hd : prior k s x (2^k))
    (ih : ∀ y ∈ s.2.1, 2 + paid s.2.2 y < r y) : 2 + paid s.2.2 x < r x := by
  have hs : ∑ a ∈ range (2^k), (2 + paid s.2.2 (x ++ bits k a)) <
      ∑ a ∈ range (2^k), r (x ++ bits k a) :=
    sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by positivity))
      fun a ha => ih _ (hd a (mem_range.mp ha))
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, addavg (paid_add _)] at hs
  push_cast at hs
  have ht := hs.trans_le (superavg h.super x k)
  rw [← mul_add] at ht
  exact lt_of_mul_lt_mul_left ht (by positivity)

theorem certificate (n : ℕ) : ∀ y ∈ (run A k f n).2.1, 2 + paid (run A k f n).2.2 y < r y := by
  induction n with
  | zero => simp [run,init]
  | succ n ih =>
    let s := run A k f n
    let c := f n
    let w := kid k c.1 c.2.1
    have tr : Tree k s := tree_run h.pos A f n
    change ∀ y ∈ (step A k s c).2.1, 2 + paid (step A k s c).2.2 y < r y
    have hm : w ∈ (step A k s c).2.1 → p w = paid (step A k s c).2.2 w := h.stopped (n+1)
    unfold step at hm ⊢; dsimp only at hm ⊢
    split
    · next hx =>
      split
      · next hd =>
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · rcases hd with hlt|hall
          · exact hlt.trans_le (h.offer _ _)
          · exact h.exhausted s _ hall ih
        · exact ih _ hy
      · next hns =>
        split
        · next hv =>
          split
          · next hch =>
            rw [if_pos hx, if_neg hns, if_pos hv, if_pos hch] at hm
            intro y hy
            rcases List.mem_cons.mp hy with he|hy
            · subst y
              have hn : c.1 ∉ s.2.2 := fun hc => hv.2.2.2 _ (tr.mark _ hc) (kid_pref ..)
              have hp : paid (w :: s.2.2) w = 1 := by
                rw [paid_cons,cyl_self,tr.unentered hx hn hv.2.2.1,add_zero]
              have hsp := h.spike w ((hm (List.mem_cons_self ..)).trans hp)
              change 2 + paid (w :: s.2.2) w < r w
              rw [hp]; norm_num; exact hsp
            · rw [tr.freeze hx hv _ hy]; exact ih _ hy
          · exact ih
        · exact ih
    · exact ih

end Search
end UniversalPrior
