import Debate.Distance

/-!
# Any pair of transcript and query caps

Build the single finite game containing every legal move, with both
continuations carrying the residual budgets. Internal controller choices
have zero transcript cost. To prove completeness, arbitrarily many such
choices must be absorbed into one finite behavioral plan. This uses convexity
of upper risk regions rather than convexity of exact risk vectors.
-/
noncomputable section
namespace Debate.Dispute
open Block Arena Finset Classical
variable {W Q : Type}

/-- A finite public selection with the extra option to stop. -/
def options {A : Type} (f : A → Block W) : List A → Block W → Block W
  | [], u => u
  | i::is, u => .choose (f i) (options f is u)

variable {D : Dispute W Q} {p : Coin} {n m : ℕ} {l r : Block W} {G : Arena W} {b : Vec W}

lemma options_legal {A : Type} (f : A → Block W) (s : List A)
    (h : ∀ i, D.Access p n (f i) ∧ (f i).turns ≤ m) (hl : D.Access p n l ∧ l.turns ≤ m) :
    D.Access p n (options f s l) ∧ (options f s l).turns ≤ m := by
  induction s with
  | nil => exact hl
  | cons i _ ih => exact ⟨.pick (h i).1 ih.1,max_le (h i).2 ih.2⟩

lemma pick_ok (h : (l.thenPlay G).Meets b ∨ (r.thenPlay G).Meets b) :
    ((l.choose r).thenPlay G).Meets b := by
  simp only [meets_iff,thenPlay] at *
  rcases h with ⟨s,hs⟩ | ⟨s,hs⟩
  · exact ⟨.mix one s (r.thenPlay G).defaultPlan,fun w => by simpa [risk,avg,one] using hs w⟩
  · exact ⟨.mix zero (l.thenPlay G).defaultPlan s,fun w => by simpa [risk,avg,zero] using hs w⟩

lemma options_ok {A : Type} (f : A → Block W) (s : List A)
    (h : (l.thenPlay G).Meets b ∨ ∃ i ∈ s, ((f i).thenPlay G).Meets b) :
    ((options f s l).thenPlay G).Meets b := by
  induction s with
  | nil => simpa [options] using h
  | cons i s ih =>
    apply pick_ok
    rcases h with h|⟨a,ha,h⟩
    · exact Or.inr (ih (Or.inl h))
    rcases List.mem_cons.mp ha with rfl|ha
    · exact Or.inl h
    · exact Or.inr (ih (Or.inr ⟨a,ha,h⟩))

lemma absorbs {u : Arena W} (q : Coin) {a c : Vec W} (ha : u.Meets a) (hc : u.Meets c) :
    u.Meets (blend q a c) := by
  rw [meets_iff] at *
  have h := u.convex_guarantees (show a ∈ u.guarantees from ha) (show c ∈ u.guarantees from hc)
    q.2.1 (sub_nonneg.mpr q.2.2) (add_sub_cancel _ _)
  exact h

lemma hear_ok {I : W → Band} {s : Plan (l.thenPlay G)} {t : Plan (r.thenPlay G)}
    {u : Block W} (hs : (u.thenPlay G).Meets (risk s)) (ht : (u.thenPlay G).Meets (risk t)) :
    ((Block.read I u u).thenPlay G).Meets (risk (.follow (I := I) s t)) := by
  rw [meets_iff] at *
  obtain ⟨e,he⟩ := hs
  obtain ⟨f,hf⟩ := ht
  refine ⟨.follow e f,fun w => ?_⟩
  obtain ⟨q,hq,h⟩ := (I w).attains (risk e w) (risk f w)
  change (I w).worst _ _ ≤ (I w).worst _ _
  rw [← h]; exact (avg_mono ((I w).bounds hq) (he w) (hf w)).trans ((I w).le_worst hq _ _)

variable [Fintype W] [Fintype Q]

def questions (D : Dispute W Q) (p : Coin) (u : Block W) :=
  options (fun c : Q × Bool => Block.read (D.law p c.1 c.2) u u) univ.toList .exit

def talk (D : Dispute W Q) (u v : Block W) :=
  options (fun c : Bool × (W → Bool) => speak D.root c.1 c.2 u u) univ.toList v

/-- The finite public agenda for n paid and m total observations. -/
def agenda (D : Dispute W Q) (p : Coin) : ℕ → ℕ → Block W
  | _, 0 => .exit
  | 0, m+1 => talk D (agenda D p 0 m) .exit
  | n+1, m+1 => talk D (agenda D p (n+1) m) (questions D p (agenda D p n m))

lemma agenda_legal (D : Dispute W Q) (p : Coin) (n m : ℕ) :
    D.Access p n (D.agenda p n m) ∧ (D.agenda p n m).turns ≤ m := by
  induction m generalizing n with
  | zero => exact ⟨.stop,le_rfl⟩
  | succ m ih =>
    cases n with
    | zero =>
      rw [agenda,talk]
      apply options_legal _ _ _ ⟨.stop,Nat.zero_le _⟩
      intro c
      exact ⟨.say _ _ (ih _).1 (ih _).1,Nat.succ_le_succ (max_le (ih _).2 (ih _).2)⟩
    | succ n =>
      rw [agenda,talk,questions]
      apply options_legal
      · intro c
        exact ⟨.say _ _ (ih _).1 (ih _).1,Nat.succ_le_succ (max_le (ih _).2 (ih _).2)⟩
      · apply options_legal _ _ _ ⟨.stop,Nat.zero_le _⟩
        intro c
        exact ⟨.inspect _ _ (ih _).1 (ih _).1,Nat.succ_le_succ (max_le (ih _).2 (ih _).2)⟩

lemma agenda_talk {z : Bool} {f : W → Bool} (h :
    ((speak D.root z f (D.agenda p n m) (D.agenda p n m)).thenPlay G).Meets b) :
    ((D.agenda p n (m+1)).thenPlay G).Meets b := by
  cases n <;> rw [agenda,talk] <;> apply options_ok <;> exact Or.inr ⟨(z,f),by simp,h⟩

lemma agenda_check {q : Q} {s : Bool} (h :
    ((Block.read (D.law p q s) (D.agenda p n m) (D.agenda p n m)).thenPlay G).Meets b) :
    ((D.agenda p (n+1) (m+1)).thenPlay G).Meets b := by
  rw [agenda,talk,questions]
  apply options_ok; left; apply options_ok; exact Or.inr ⟨(q,s),by simp,h⟩

/-- Every finite public interaction fitting the two caps is dominated by
one behavioral policy on this particular finite tree, for any continuation. -/
theorem Access.emulate (h : D.Access p n l) (hm : l.turns ≤ m) (s : Plan (l.thenPlay G)) :
    ((D.agenda p n m).thenPlay G).Meets (risk s) := by
  induction h generalizing m with
  | stop =>
    obtain ⟨t,ht⟩ := (D.agenda p _ m).ignore (g := G) s
    exact (meets_iff _ _).mpr ⟨t,ht.le⟩
  | pick _ _ ih jh =>
    revert s; rw [thenPlay]; intro s
    cases s with | mix q u v =>
    exact absorbs q (ih (le_trans (max_le_iff.mp hm).1 le_rfl) u) (jh (max_le_iff.mp hm).2 v)
  | say z f _ _ ih jh =>
    rw [speak,turns] at hm
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨hl,hr⟩ := max_le_iff.mp (Nat.succ_le_succ_iff.mp hm)
      revert s; rw [speak,thenPlay]; intro s
      cases s with | follow u v =>
      exact agenda_talk (z := z) (f := f) (hear_ok (ih hl u) (jh hr v))
  | draw c _ _ ih jh =>
    rw [turns] at hm
    revert s; rw [thenPlay]; intro s
    cases s with | follow u v =>
    obtain ⟨hl,hr⟩ := max_le_iff.mp (Nat.le_of_succ_le hm)
    have e := absorbs c (ih hl u) (jh hr v)
    have eq : risk (.follow (I := fun _ => Band.fixed c) u v) = blend c (risk u) (risk v) := by
      funext w; simp [risk,blend,Band.worst,Band.fixed]
    rw [eq]; exact e
  | inspect q z _ _ ih jh =>
    rw [turns] at hm
    cases m with
    | zero => omega
    | succ m =>
      obtain ⟨hl,hr⟩ := max_le_iff.mp (Nat.succ_le_succ_iff.mp hm)
      revert s; rw [thenPlay]; intro s
      cases s with | follow u v =>
      exact agenda_check (q := q) (s := z) (hear_ok (ih hl u) (jh hr v))

theorem complete (D : Dispute W Q) (p : Coin) (n m : ℕ) (G : Arena W) (b : Vec W) :
    (∃ T, D.Access p n T ∧ T.turns ≤ m ∧ (T.thenPlay G).Meets b) ↔
      ∀ a : Vec W, 0 ≤ a → ((D.agenda p n m).thenPlay G).budget a (cost a b) := by
  rw [← finite_iff]
  constructor
  · rintro ⟨T,h,hm,s,hs⟩
    obtain ⟨t,ht⟩ := h.emulate hm s
    refine ⟨t,fun w u => (ht w u).trans ?_⟩
    obtain ⟨v,hv⟩ := worst_play w s
    exact hv ▸ hs w v
  · exact fun h => ⟨_,(D.agenda_legal p n m).1,(D.agenda_legal p n m).2,h⟩

/-- A real-arithmetic characterization even below the two-name threshold. -/
theorem all_budgets (D : Dispute W Q) (p : Coin) (n m : ℕ) (δ : ℝ) :
    D.Feasible p n m δ ↔ ∀ a : Vec W, 0 ≤ a →
      ((D.agenda p n m).thenPlay (Arena.decide D.root)).budget a (cost a (fun _ => δ)) :=
  D.complete p n m _ _

end Debate.Dispute
