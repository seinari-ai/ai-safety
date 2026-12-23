import Debate.Star

/-! A deterministic relation protocol is exactly the extra transcript needed
at a strict step of the testing curve, even with hidden world components. -/
noncomputable section
namespace Debate.Dispute
open Arena Block
variable {W Q O : Type} (D : Dispute W Q)

/-- All honest messages must factor through this observation. The speaker
also knows which side it is on, and the node fixes the public history. -/
def messages (v : W → O) : Set (W → Bool) := {f | ∃ g : O → Bool, f = g ∘ v}

/-- `∅` prohibits speech. All other operations are unchanged. -/
inductive Restricted (M : Set (W → Bool)) (p : Coin) : ℕ → Block W → Prop where
  | stop {k} : Restricted M p k .exit
  | pick {k l r} : Restricted M p k l → Restricted M p k r → Restricted M p k (.choose l r)
  | say {k l r} (z : Bool) {f} (hf : f ∈ M) : Restricted M p k l → Restricted M p k r →
      Restricted M p k (speak D.root z f l r)
  | draw {k l r} (c : Coin) : Restricted M p k l → Restricted M p k r →
      Restricted M p k (.read (fun _ => Band.fixed c) l r)
  | inspect {k l r} (q : Q) (sign : Bool) : Restricted M p k l → Restricted M p k r →
      Restricted M p (k+1) (.read (D.law p q sign) l r)

def Can (M : Set (W → Bool)) (p : Coin) (k m : ℕ) (δ : ℝ) :=
  ∃ T, D.Restricted M p k T ∧ T.turns ≤ m ∧ (T.thenPlay (Arena.decide D.root)).Meets (fun _ => δ)

/-- `A` encodes the rectangle of its true members times its false members.
A message restricts just the speaking side. -/
def branch (A : Set W) (z : Bool) (f : W → Bool) (b : Bool) : Set W :=
  {w | w ∈ A ∧ (D.root w = z → f w = b)}

def Both (A : Set W) := ∃ x ∈ A, ∃ y ∈ A, D.root x = true ∧ D.root y = false

/-- Depth at most d. A nonempty leaf must output one common differing
question for the entire rectangle, including all hidden completions. -/
inductive KW (M : Set (W → Bool)) : ℕ → Set W → Prop where
  | empty {d A} : ¬ D.Both A → KW M d A
  | leaf {d A} (q : Q) : (∀ x ∈ A, ∀ y ∈ A, D.root x = true → D.root y = false →
      Probe.differs (D.answer x q) (D.answer y q) = true) → KW M d A
  | bit {d A} (z : Bool) {f} (hf : f ∈ M) : KW M d (D.branch A z f true) →
      KW M d (D.branch A z f false) → KW M (d+1) A

variable {D} {M : Set (W → Bool)} {p : Coin} {k n m d : ℕ} {T : Block W} {A : Set W}

lemma Restricted.access (h : D.Restricted M p k T) : D.Access p k T := by
  induction h with
  | stop => exact .stop
  | pick _ _ ih jh => exact .pick ih jh
  | say z _ _ _ ih jh => exact .say z _ ih jh
  | draw q _ _ ih jh => exact .draw q ih jh
  | inspect q t _ _ ih jh => exact .inspect q t ih jh

lemma unrestricted (D : Dispute W Q) (p : Coin) (k m : ℕ) (δ : ℝ) :
    D.Can (messages id) p k m δ ↔ D.Feasible p k m δ := by
  constructor
  · rintro ⟨T,h,hm,hs⟩; exact ⟨T,h.access,hm,hs⟩
  rintro ⟨T,h,hm,hs⟩; refine ⟨T,?_,hm,hs⟩
  clear hm hs
  induction h with
  | stop => exact .stop
  | pick _ _ ih jh => exact .pick ih jh
  | say z f _ _ ih jh => exact .say z ⟨f,rfl⟩ ih jh
  | draw q _ _ ih jh => exact .draw q ih jh
  | inspect q t _ _ ih jh => exact .inspect q t ih jh

private def Tight (D : Dispute W Q) (A : Set W) (b : ℝ) {G : Arena W} (s : Plan G) :=
  ∀ x ∈ A, ∀ y ∈ A, D.root x = true → D.root y = false → risk s x + risk s y ≤ 2*b

private lemma length_lb (h : D.Access p k T) (hp : D.Both A)
    (hg : opt (cap p) (n+1) < opt (cap p) n)
    {s : Plan (T.thenPlay (Arena.decide D.root))} (hs : Tight D A (opt (cap p) (n+1)) s) :
    n+1 ≤ T.turns := by
  obtain ⟨x,hx,y,hy,ht,hf⟩ := hp
  by_contra! he
  have a := pair_lb (h.by_turns (Nat.le_of_lt_succ he) ht hf) s
  linarith [hs x hx y hy ht hf]

/-- Fix a supported branch once, independently of the input pair. -/
private lemma fix_coin {G H : Arena W} {s : Plan G} {t : Plan H} {b : ℝ} (q : Coin)
    (h : ∀ x ∈ A, ∀ y ∈ A, D.root x = true → D.root y = false →
      avg q (risk s x + risk s y) (risk t x + risk t y) ≤ 2*b)
    (hr : ∀ x y, D.root x = true → D.root y = false → 2*b ≤ risk t x + risk t y) :
    Tight D A b s ∨ Tight D A b t := by
  by_cases he : q.val = 0
  · right; intro x hx y hy ht hf; simpa [avg,he] using h x hx y hy ht hf
  left; intro x hx y hy ht hf
  have hu := h x hx y hy ht hf
  have hv := avg_mono q.2 (le_refl (risk s x + risk s y)) (hr x y ht hf)
  apply (mul_le_mul_iff_right₀ (lt_of_le_of_ne q.2.1 (Ne.symm he))).mp
  unfold avg at hu hv; linarith

def voice (D : Dispute W Q) (z : Bool) (f : W → Bool) (w : W) :=
  if D.root w = z then Band.fixed (if f w then one else zero) else Band.free

lemma follow_bit {z b : Bool} {f : W → Bool} {w : W} {G H : Arena W}
    (u : Plan G) (v : Plan H) (h : D.root w = z → f w = b) :
    (if b then risk u w else risk v w) ≤ risk (.follow (I := voice D z f) u v) w := by
  have ha : (if b then one else zero : Coin).val ∈ (voice D z f w).allows := by
    unfold voice; split
    next he => rw [h he]; exact (Band.fixed _).low
    next => exact (if b then one else zero : Coin).2
  rw [risk]; refine le_trans (le_of_eq ?_) ((voice D z f w).le_worst ha _ _)
  cases b <;> simp [avg,one,zero]

private theorem extract (h : D.Restricted M p k T) (hk : k = n+1)
    (hg : opt (cap p) (n+1) < opt (cap p) n) (hm : T.turns ≤ d+(n+1))
    (s : Plan (T.thenPlay (Arena.decide D.root))) (hs : Tight D A (opt (cap p) (n+1)) s) :
    D.KW M d A := by
  induction h generalizing d A with
  | stop =>
    exact .empty fun hp => Nat.not_succ_le_zero n (length_lb .stop hp hg hs (k := 0))
  | pick hl hr ih jh =>
    subst hk
    revert hs s; rw [thenPlay]; intro s; cases s with | mix q u v =>
    intro hs
    refine Or.elim (fix_coin (s := u) (t := v) q ?_
      (fun _ _ a b => pair_lb (hr.access.limited a b) v))
      (ih rfl (max_le_iff.mp hm).1 u) (jh rfl (max_le_iff.mp hm).2 v)
    intro x hx y hy ht hf
    refine le_trans (le_of_eq ?_) (hs x hx y hy ht hf)
    rw [risk,risk]; unfold avg; ring
  | draw q hl hr ih jh =>
    subst hk
    revert hs s; rw [thenPlay]; intro s; cases s with | follow u v =>
    intro hs
    obtain ⟨ha,hb⟩ := max_le_iff.mp (Nat.le_of_succ_le hm)
    refine Or.elim (fix_coin (s := u) (t := v) q ?_
      (fun _ _ a b => pair_lb (hr.access.limited a b) v)) (ih rfl ha u) (jh rfl hb v)
    intro x hx y hy ht hf
    refine le_trans (le_of_eq ?_) (hs x hx y hy ht hf)
    simp only [risk,Band.fixed,Band.worst,max_self]; unfold avg; ring
  | @say k l r z f hf hl hr ih jh =>
    by_cases hp : D.Both A
    · rw [speak,turns] at hm
      cases d with
      | zero =>
        -- Even the pre-inspection bit must leave room for all k checks.
        obtain ⟨x,hx,y,hy,a,b⟩ := hp
        have ht : Limited x y (cap p) n ((speak D.root z f l r).thenPlay (Arena.decide D.root)) :=
          Limited.speech a b z f (hl.access.by_turns (by omega) a b) (hr.access.by_turns (by omega) a b)
        exact False.elim ((not_le.mpr (mul_lt_mul_of_pos_left hg (by norm_num : (0:ℝ) < 2)))
          ((pair_lb ht s).trans (hs x hx y hy a b)))
      | succ d =>
        revert hs s; rw [speak,thenPlay]; intro s; cases s with | follow u v =>
        intro hs
        refine .bit z hf (ih hk (by omega) u ?_) (jh hk (by omega) v ?_)
        · intro x hx y hy a b
          exact (add_le_add (follow_bit u v hx.2) (follow_bit u v hy.2)).trans (hs x hx.1 y hy.1 a b)
        · intro x hx y hy a b
          exact (add_le_add (follow_bit u v hx.2) (follow_bit u v hy.2)).trans (hs x hx.1 y hy.1 a b)
    · exact .empty hp
  | inspect q t hl hr _ _ =>
    cases hk
    refine .leaf q ?_
    intro x hx y hy a b
    by_contra he
    have hc : Common (D.law p q t x) (D.law p q t y) := by
      apply common_observed; rw [oriented_differs]; exact he
    have h := pair_lb (Limited.publicBit hc (hl.access.limited a b) (hr.access.limited a b)) s
    exact (not_le.mpr (mul_lt_mul_of_pos_left hg (by norm_num : (0:ℝ) < 2))) (h.trans (hs x hx y hy a b))

private lemma orient_leaf (hp : D.Both A) (q : Q)
    (h : ∀ x ∈ A, ∀ y ∈ A, D.root x = true → D.root y = false →
      Probe.differs (D.answer x q) (D.answer y q) = true) :
    ∃ z, ∀ w ∈ A, D.oriented q z w = some (D.root w) := by
  obtain ⟨x,hx,y,hy,a,b⟩ := hp
  have he := h x hx y hy a b
  obtain ⟨z,hz,hu⟩ : ∃ z, D.answer x q = some z ∧ D.answer y q = some (!z) := by
    rcases e : D.answer x q with _|(_|_) <;> rcases f : D.answer y q with _|(_|_) <;>
      simp [Probe.differs,e,f] at he ⊢
  refine ⟨z,fun w hw => ?_⟩
  unfold oriented
  cases e : D.root w with
  | true =>
    have hc := h w hw y hy e b
    rw [hu] at hc
    rcases f : D.answer w q with _|(_|_) <;> cases z <;> simp [Probe.differs,f] at hc ⊢
  | false =>
    have hc := h x hx w hw a e
    rw [hz] at hc
    rcases f : D.answer w q with _|(_|_) <;> cases z <;> simp [Probe.differs,f] at hc ⊢

private lemma KW.compile (h : D.KW M d A) (p : Coin) (n : ℕ) :
    ∃ t, D.Contest t ∧ t.speech ≤ d ∧ D.Restricted M p n (t.commit D.root p n) ∧
      ∀ w ∈ A, p.val ≤ t.success D.root p w := by
  have skip {B : Set W} {j : ℕ} (he : ¬ D.Both B) :
      ∃ t, D.Contest t ∧ t.speech ≤ j ∧ D.Restricted M p n (t.commit D.root p n) ∧
        ∀ w ∈ B, p.val ≤ t.success D.root p w := by
    obtain ⟨b,hb⟩ : ∃ b, ∀ w ∈ B, D.root w = b := by
      by_cases ha : ∃ x ∈ B, D.root x = true
      · obtain ⟨x,hx,ht⟩ := ha
        exact ⟨true,fun y hy => by cases e : D.root y; exact (he ⟨x,hx,y,hy,ht,e⟩).elim; rfl⟩
      exact ⟨false,fun w hw => Bool.eq_false_iff.mpr fun ht => ha ⟨w,hw,ht⟩⟩
    exact ⟨.report b,.report b,Nat.zero_le _,.stop,fun w hw => by simpa [Trial.success,hb w hw] using p.2.2⟩
  induction h with
  | empty he => exact skip he
  | @leaf d A q h =>
    by_cases hp : D.Both A
    · obtain ⟨z,hz⟩ := orient_leaf hp q h
      refine ⟨.inspect (D.oriented q z),.inspect q z,Nat.zero_le _,?_,fun w hw => by simp [Trial.success,hz w hw]⟩
      suffices ∀ i, D.Restricted M p n (series (fun _ => query (D.law p q z)) i n) from this 0
      clear skip
      induction n with
      | zero => exact fun _ => .stop
      | succ _ ih => exact fun i => .inspect q z (ih (i+1)) (ih (i+1))
    · exact skip hp
  | @bit d A z f hf _ _ ih jh =>
    obtain ⟨l,hl,hl',al,sl⟩ := ih
    obtain ⟨r,hr,hr',ar,sr⟩ := jh
    refine ⟨.say z f l r,.say z f hl hr,Nat.succ_le_succ (max_le hl' hr'),.say z hf al ar,?_⟩
    intro w hw
    rw [Trial.success]; split
    · split
      next he => exact sl w ⟨hw,fun _ => he⟩
      next he => exact sr w ⟨hw,fun _ => Bool.eq_false_iff.mpr he⟩
    next he => exact le_min (sl w ⟨hw,fun e => (he e).elim⟩) (sr w ⟨hw,fun e => (he e).elim⟩)

/-- Exact additive communication law for any observation map, with no
finiteness assumptions on worlds, observations or questions. -/
theorem kw_iff (hb : D.Both Set.univ) (hp : 1/2 < p.val) (hq : p.val < 1)
    (M : Set (W → Bool)) (k m : ℕ) :
    D.Can M p (2*k+1) m (opt (cap p) (2*k+1)) ↔
      2*k+1 ≤ m ∧ D.KW M (m-(2*k+1)) Set.univ := by
  have he : (cap p).val = p.val := max_eq_right hp.le
  have hg := odd_gain (cap p) (he.symm ▸ hp : 1/2 < (cap p).val) (by rwa [he]) k
  constructor
  · rintro ⟨T,ht,hm,hs⟩
    obtain ⟨s,hs⟩ := (meets_iff _ _).mp hs
    have h : Tight D Set.univ (opt (cap p) (2*k+1)) s := by
      intro x _ y _ _ _; rw [two_mul]; exact add_le_add (hs x) (hs y)
    have hl := (length_lb ht.access hb hg h).trans hm
    exact ⟨hl,extract ht rfl hg (by omega) s h⟩
  rintro ⟨hl,h⟩
  obtain ⟨t,ht,hm,ha,hs⟩ := h.compile p (2*k+1)
  refine ⟨_,ha,(ht.legal p _).2.trans (by omega),?_⟩
  rw [he,← on_all]; exact ht.sound hp.le _ hs

theorem kw_full (hb : D.Both Set.univ) (hp : 1/2 < p.val) (hq : p.val < 1) (k m : ℕ) :
    D.Feasible p (2*k+1) m (opt (cap p) (2*k+1)) ↔
      2*k+1 ≤ m ∧ D.KW (messages id) (m-(2*k+1)) Set.univ := by
  rw [← unrestricted,kw_iff hb hp hq]

/-- Recover the deterministic OR relation complexity from the same law. -/
theorem Search.kw (Q : Type) [Fintype Q] [Nonempty Q] (d : ℕ) :
    (Search.existsWitness Q).KW (messages id) d Set.univ ↔ bits Q ≤ d := by
  obtain ⟨i⟩ := ‹Nonempty Q›
  obtain ⟨x,y,hx,hy,_⟩ := Search.essential Q i
  have hb : (Search.existsWitness Q).Both Set.univ := ⟨x,trivial,y,trivial,hx,hy⟩
  have hp : 1/2 < Spot.fiveEighths.val := by norm_num [Spot.fiveEighths]
  have hq : Spot.fiveEighths.val < 1 := by norm_num [Spot.fiveEighths]
  have he := (kw_full hb hp hq 0 (d+1)).symm.trans (Search.sharp Q hp hq 0 (d+1))
  simpa using he

/-- An observed input pair forces a single output valid for all its hidden
completions, no matter how many bits are available. -/
theorem KW.fibre {v : W → O} (h : D.KW (messages v) d Set.univ) {x y : W}
    (hx : D.root x = true) (hy : D.root y = false) :
    ∃ q, ∀ a b, D.root a = true → D.root b = false → v a = v x → v b = v y →
      Probe.differs (D.answer a q) (D.answer b q) = true := by
  suffices ∀ A, D.KW (messages v) d A → (∀ a, D.root a = true → v a = v x → a ∈ A) →
      (∀ b, D.root b = false → v b = v y → b ∈ A) →
      ∃ q, ∀ a b, D.root a = true → D.root b = false → v a = v x → v b = v y →
        Probe.differs (D.answer a q) (D.answer b q) = true from
    this _ h (by simp) (by simp)
  clear h; intro A ht
  induction ht with
  | empty he => exact fun a b => (he ⟨x,a x hx rfl,y,b y hy rfl,hx,hy⟩).elim
  | leaf q he => exact fun u w => ⟨q,fun a b ha hb ea eb => he a (u a ha ea) b (w b hb eb) ha hb⟩
  | @bit _ A z f hf _ _ ih jh =>
    intro u w
    obtain ⟨g,rfl⟩ := hf
    let c := if z then g (v x) else g (v y)
    have l (a) (ha : D.root a = true) (ea : v a = v x) : a ∈ D.branch A z (g ∘ v) c :=
      ⟨u a ha ea,by intro e; simp [c,← e,ha,ea]⟩
    have r (b) (hb : D.root b = false) (eb : v b = v y) : b ∈ D.branch A z (g ∘ v) c :=
      ⟨w b hb eb,by intro e; simp [c,← e,hb,eb]⟩
    cases e : c
    · rw [e] at l r; exact jh l r
    · rw [e] at l r; exact ih l r

/-- The distinct leaf outputs cover every opposing pair, even if the
protocol is required to answer on an infinite set of worlds. -/
lemma KW.cover (h : D.KW M d A) :
    ∃ S : Finset Q, S.card ≤ 2^d ∧ ∀ x ∈ A, ∀ y ∈ A, D.root x = true → D.root y = false →
      ∃ q ∈ S, Probe.differs (D.answer x q) (D.answer y q) = true := by
  classical
  induction h with
  | empty he => exact ⟨∅,by simp,fun x hx y hy a b => (he ⟨x,hx,y,hy,a,b⟩).elim⟩
  | leaf q h => exact ⟨{q},by rw [Finset.card_singleton]; exact Nat.succ_le_of_lt (by positivity),fun x hx y hy a b => ⟨q,by simp,h x hx y hy a b⟩⟩
  | @bit d A z f hf _ _ ih jh =>
    obtain ⟨L,hl,sl⟩ := ih
    obtain ⟨R,hr,sr⟩ := jh
    refine ⟨L ∪ R,(Finset.card_union_le _ _).trans ?_,?_⟩
    · rw [pow_succ,mul_two]; exact add_le_add hl hr
    intro x hx y hy a b
    let c := if z then f x else f y
    have u : x ∈ D.branch A z f c := ⟨hx,by intro e; simp [c,← e,a]⟩
    have v : y ∈ D.branch A z f c := ⟨hy,by intro e; simp [c,← e,b]⟩
    cases e : c <;> rw [e] at u v
    · obtain ⟨q,hq,h⟩ := sr x u y v a b; exact ⟨q,Finset.mem_union_right _ hq,h⟩
    · obtain ⟨q,hq,h⟩ := sl x u y v a b; exact ⟨q,Finset.mem_union_left _ hq,h⟩

/-- Send a whole word before continuing on the resulting rectangle. -/
lemma KW.send (z : Bool) (f : W → Word n)
    (h : ∀ (u : Word n) (B : Set W), B ⊆ A → (∀ w ∈ B, D.root w = z → f w = u) →
      D.KW (messages id) d B) : D.KW (messages id) (d+n) A := by
  induction n generalizing A with
  | zero => exact h default A (Set.Subset.refl _) (fun _ _ _ => Subsingleton.elim _ _)
  | succ n ih =>
    suffices ∀ b, D.KW (messages id) (d+n) (D.branch A z (fun w => f w 0) b) from
      .bit z ⟨fun w => f w 0,rfl⟩ (this true) (this false)
    intro b
    refine ih (A := D.branch A z (fun w => f w 0) b) (fun w => tail (f w)) ?_
    intro u B hs he
    refine h (prepend b u) B (fun _ hw => (hs hw).1) ?_
    intro w hw hz
    rw [← (hs hw).2 hz,← he w hw hz,prepend_tail]

/-- When the ideal error is attained it is the exact feasibility cutoff. -/
lemma Feasible.at_opt (hb : D.Both Set.univ) (h : D.Feasible p k m (opt (cap p) k)) (δ : ℝ) :
    D.Feasible p k m δ ↔ opt (cap p) k ≤ δ := by
  obtain ⟨x,_,y,_,hx,hy⟩ := hb
  refine ⟨fun a => a.lower hx hy,fun hd => ?_⟩
  obtain ⟨T,ht,hm,s,hs⟩ := h
  exact ⟨T,ht,hm,s,fun w u => (hs w u).trans hd⟩

end Debate.Dispute
