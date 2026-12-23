import Pure.UniversalPrior.Growth
import Pure.UniversalPrior.Branch

namespace UniversalPrior
variable {k : ℕ} {x y z : Word} {a b : ℕ} {s t : State} {A : Offer} {f : ℕ → Cmd}

def Live (A : Offer) (k : ℕ) (f : ℕ → Cmd) (x : Word) : Prop :=
  (∃ n, x ∈ (run A k f n).1) ∧ ∀ n, clear (run A k f n) x

theorem Live.openAt (hx : Live A k f x) (n : ℕ) : x ∉ (run A k f n).2.1 :=
  fun h => hx.2 n x h List.prefix_rfl

theorem Live.noStop (hx : Live A k f x) {n a j : ℕ} (hc : f n = (x,a,j))
    (ho : x ∈ (run A k f n).1) : ¬stop A k (run A k f n) x j := by
  intro hs
  apply hx.openAt (n+1)
  rw [run,hc]; simp only [step,if_pos ho,if_pos hs,List.mem_cons_self]

namespace Search
variable {r p : Word → ℝ} (h : Search A k f r p)
include h

theorem rootLive : Live A k f [] := by
  refine ⟨⟨0,by simp [run,init]⟩,?_⟩
  intro n y hy hp
  obtain rfl := List.eq_nil_of_prefix_nil hp
  have := h.certificate n [] hy
  linarith [h.super.root,paid_nn (run A k f n).2.2 []]

theorem live_bound (hx : Live A k f x) : r x ≤ 2 + p x := by
  by_contra! hlt
  obtain ⟨j,hj⟩ := h.approx _ _ hlt
  obtain ⟨N,ho⟩ := hx.1
  obtain ⟨n,hn,hc⟩ := h.fair (x,0,j) N
  exact hx.noStop hc ((growth h.pos A f hn).seen _ ho)
    (.inl ((add_le_add_right (h.amt_le n x) _).trans_lt hj))

theorem live_cap (hx : Live A k f x) : p x ≤ 5/(2:ℝ)^k := by
  refine (h.lim x).2 ?_
  rintro _ ⟨n,rfl⟩
  obtain ⟨N,ho⟩ := hx.1
  have tr := tree_run h.pos A f (max n N)
  exact ((growth h.pos A f (le_max_left n N)).amt _).trans
    (tr.cap x ((growth h.pos A f (le_max_right n N)).seen x ho) (fun hm => hx.openAt _ (tr.mark _ hm)))

theorem child_clear (hx : Live A k f x) (n : ℕ) (ho : x ∈ (run A k f n).1)
    (hn : kid k x a ∉ (run A k f n).2.1) : clear (run A k f n) (kid k x a) := by
  intro y hy hp
  have tr := tree_run h.pos A f n
  have he : y ≠ kid k x a := fun he => hn (he ▸ hy)
  exact hx.2 n y hy (aligned_prev (tr.aligned _ (tr.closed _ hy)) (tr.aligned _ ho) hp he)

theorem live_child (hx : Live A k f x) : ∃ a < 2^k, Live A k f (kid k x a) := by
  classical
  by_contra! hall
  obtain ⟨N,ho⟩ := hx.1
  have hp (a : ℕ) (ha : a ≤ 2^k) : ∃ n ≥ N, prior k (run A k f n) x a := by
    induction a with
    | zero => exact ⟨N,le_rfl,fun _ hb => (Nat.not_lt_zero _ hb).elim⟩
    | succ a ih =>
      obtain ⟨m,hm,hp⟩ := ih (by omega)
      obtain ⟨n,hn,hc⟩ := h.fair (x,a,0) m
      have hn' := hm.trans hn
      have ox := (growth h.pos A f hn').seen _ ho
      have hpr : prior k (run A k f n) x a := fun b hb => (growth h.pos A f hn).done _ (hp b hb)
      have hd : ∃ t, kid k x a ∈ (run A k f t).2.1 := by
        by_contra! never
        apply hall a ha
        constructor
        · by_cases he : kid k x a ∈ (run A k f n).1
          · exact ⟨n,he⟩
          have hv : visit k (run A k f n) x a := ⟨ha,hpr,he,h.child_clear hx _ ox (never n)⟩
          refine ⟨n+1,?_⟩
          rw [run,hc]
          simp only [step,if_pos ox,if_neg (hx.noStop hc ox),if_pos hv]
          split <;> exact List.mem_cons_self ..
        · intro t y hy hpre
          have g := growth h.pos A f (le_max_left t n)
          have ox' := (growth h.pos A f (le_max_right t n)).seen x ox
          exact h.child_clear hx _ ox' (never _) _ (g.done _ hy) hpre
      obtain ⟨t,ht⟩ := hd
      refine ⟨max n t,hn'.trans (le_max_left ..),?_⟩
      intro b hb
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hb|rfl
      · exact (growth h.pos A f (le_max_left n t)).done _ (hpr _ hb)
      · exact (growth h.pos A f (le_max_right n t)).done _ ht
  obtain ⟨m,hm,hm'⟩ := hp (2^k) le_rfl
  obtain ⟨n,hn,hc⟩ := h.fair (x,0,0) m
  exact hx.noStop hc ((growth h.pos A f (hm.trans hn)).seen x ho)
    (.inr fun b hb => (growth h.pos A f hn).done _ (hm' b hb))

end Search
end UniversalPrior
