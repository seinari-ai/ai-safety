import Pure.UniversalPrior.Quota
namespace UniversalPrior
variable {k : ℕ} {x y z : Word} {a b : ℕ} {s t : State} {A : Offer} {f : ℕ → Cmd}

theorem tree_init {k : ℕ} (hk : 0 < k) : Tree k init := by
  constructor <;> simp [init,kid,prior]
  · intro x a h ha hz; have := congrArg List.length hz; simp at this; omega
  · intro x a h ha hz; have := congrArg List.length hz; simp at this; omega
  · positivity

theorem Tree.close (h : Tree k s) (hx : x ∈ s.1) : Tree k (s.1, x::s.2.1, s.2.2) := by
  refine ⟨h.root,h.aligned,h.up,?_,?_,h.leaf,?_,?_,h.last,h.cap,h.clean⟩
  · intro y hy; rcases List.mem_cons.mp hy with rfl|h'; exact hx; exact h.closed _ h'
  · exact fun y hy => List.mem_cons_of_mem _ (h.mark _ hy)
  · exact fun w j hj hw b hb => List.mem_cons_of_mem _ (h.prev _ _ hj hw b hb)
  · exact fun w j hj hw hn => h.skip _ _ hj hw (fun c => hn (List.mem_cons_of_mem _ c))

theorem Tree.enter (h : Tree k s) (hx : x ∈ s.1) (hv : visit k s x a)
    (hc : charge k s x a → False) : Tree k (kid k x a :: s.1, s.2) := by
  have hax := h.aligned _ hx
  have hay : k ∣ (kid k x a).length := by rw [kid_length]; exact dvd_add hax (dvd_refl k)
  have hnm : x ∉ s.2.2 := fun hm => hv.2.2.2 _ (h.mark _ hm) (kid_pref ..)
  refine ⟨List.mem_cons_of_mem _ h.root,?_,?_,fun _ hc => List.mem_cons_of_mem _ (h.closed _ hc),
    h.mark,?_,?_,?_,h.last,?_,h.clean⟩
  · intro y hy; rcases List.mem_cons.mp hy with rfl|h'; exact hay; exact h.aligned _ h'
  · intro y hy z hz hp
    rcases List.mem_cons.mp hy with rfl|h'
    · by_cases he : z = kid k x a
      · exact List.mem_cons.mpr (.inl he)
      · exact List.mem_cons_of_mem _ (h.up _ hx z hz (aligned_prev hz hax hp he))
    · exact List.mem_cons_of_mem _ (h.up _ h' z hz hp)
  · intro w hw y hy hp
    rcases List.mem_cons.mp hw with rfl|h'
    · exact (hv.2.2.2 y (h.mark _ hy) hp).elim
    · exact h.leaf _ h' _ hy hp
  · intro w j hj hw
    rcases List.mem_cons.mp hw with he|he
    · obtain ⟨rfl,rfl⟩ := kid_eq hj hv.1 he; exact hv.2.1
    · exact h.prev _ _ hj he
  · intro w j hj hw hn
    rcases List.mem_cons.mp hw with he|he
    · obtain ⟨rfl,rfl⟩ := kid_eq (by omega : j < 2^k) hv.1 he
      exact lt_of_not_ge (fun hle => hc ⟨hj,hle⟩)
    · exact h.skip _ _ hj he hn
  · intro w hw hn
    rcases List.mem_cons.mp hw with rfl|he
    · change paid s.2.2 _ ≤ _
      rw [h.unentered hx hnm hv.2.2.1]; positivity
    · exact h.cap _ he hn

theorem Tree.pay (h : Tree k s) (hk : 0 < k) (hx : x ∈ s.1) (hv : visit k s x a)
    (hc : charge k s x a) :
    Tree k (kid k x a :: s.1, kid k x a :: s.2.1, kid k x a :: s.2.2) := by
  have hax := h.aligned _ hx
  have hay : k ∣ (kid k x a).length := by rw [kid_length]; exact dvd_add hax (dvd_refl k)
  refine ⟨List.mem_cons_of_mem _ h.root,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro y hy; rcases List.mem_cons.mp hy with rfl|h'; exact hay; exact h.aligned _ h'
  · intro y hy z hz hp
    rcases List.mem_cons.mp hy with rfl|h'
    · by_cases he : z = kid k x a
      · exact List.mem_cons.mpr (.inl he)
      · exact List.mem_cons_of_mem _ (h.up _ hx z hz (aligned_prev hz hax hp he))
    · exact List.mem_cons_of_mem _ (h.up _ h' z hz hp)
  · intro y hy; exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (h.closed y))
  · intro y hy; exact List.mem_cons.mpr ((List.mem_cons.mp hy).imp_right (h.mark y))
  · intro w hw y hy hp
    rcases List.mem_cons.mp hw with rfl|hw <;> rcases List.mem_cons.mp hy with rfl|hy
    · rfl
    · exact (hv.2.2.2 _ (h.mark _ hy) hp).elim
    · exact (h.fresh hx hv w hw hp).elim
    · exact h.leaf w hw _ hy hp
  · intro w j hj hw b hb
    apply List.mem_cons_of_mem
    rcases List.mem_cons.mp hw with he|he
    · obtain ⟨rfl,rfl⟩ := kid_eq hj hv.1 he; exact hv.2.1 b hb
    · exact h.prev _ _ hj he b hb
  · intro w j hj hw hn
    rcases List.mem_cons.mp hw with he|he
    · exact (hn (List.mem_cons.mpr (.inl he))).elim
    · have hlt := h.skip _ _ hj he (fun c => hn (List.mem_cons_of_mem _ c))
      exact hlt.trans_le (by rw [paid_cons]; exact le_add_of_nonneg_left (cyl_nn ..))
  · intro w j hj hm
    rcases List.mem_cons.mp hm with he|he
    · obtain ⟨rfl,rfl⟩ := kid_eq hj hv.1 he; exact hc.1
    · exact h.last _ _ hj he
  · intro w hw hn
    rcases List.mem_cons.mp hw with rfl|he
    · exact (hn (List.mem_cons_self ..)).elim
    · exact h.update_cap hk hx hv hc _ he (fun c => hn (List.mem_cons_of_mem _ c))
  · change [] ∉ kid k x a :: s.2.2
    intro he; rcases List.mem_cons.mp he with he|he
    · have := congrArg List.length he; rw [List.length_nil,kid_length] at this; omega
    · exact h.clean he

theorem Tree.step_ok (h : Tree k s) (hk : 0 < k) (A : Offer) (c : Cmd) : Tree k (step A k s c) := by
  unfold step; dsimp only
  split
  · next hx =>
    split
    · exact h.close hx
    · split
      · next hv =>
        split
        · next hc => exact h.pay hk hx hv hc
        · next hc => exact h.enter hx hv hc
      · exact h
  · exact h

theorem tree_run (hk : 0 < k) (A : Offer) (f : ℕ → Cmd) (n : ℕ) : Tree k (run A k f n) := by
  induction n with
  | zero => exact tree_init hk
  | succ n ih => exact ih.step_ok hk A (f n)
end UniversalPrior
