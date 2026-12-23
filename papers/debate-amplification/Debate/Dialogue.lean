import Debate.Access

/-!
# Exact minimax risk for finite hidden explanations

An informed honest speaker encodes its whole explanation. The false side
may fabricate any reply, even after seeing the honest one. Check one genuine
point of conflict. Solicit both explanations once; amortize this transcript
across all n adaptive judgments. No access to the explanation by the judge.
-/
noncomputable section
namespace Debate.Dispute
open Arena Block
variable {W Q : Type} (D : Dispute W Q)

def bits (W : Type) [Fintype W] := Nat.clog 2 (Fintype.card W)

def code (W : Type) [Fintype W] : W ↪ Word (bits W) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    unfold Word
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.le_pow_clog (by decide) _))

/-- A verified proposal has a public semantic type. Invalid or unused bit
strings simply decode to some world; an actual honest code is always valid. -/
def decode (W : Type) [Fintype W] [Nonempty W] : Word (bits W) → W := Function.invFun (code W)

@[simp] lemma decode_code [Fintype W] [Nonempty W] (w : W) : decode W (code W w) = w :=
  Function.leftInverse_invFun (code W).injective w

lemma Apart.witness {D : Dispute W Q} {u v : W} (h : D.Apart u v) :
    ∃ q s, D.oriented q s u = some true ∧ D.oriented q s v = some false := by
  obtain ⟨q,hq⟩ := h
  refine ⟨q,?_⟩
  unfold oriented
  rcases ha : D.answer u q with _|(_|_) <;> rcases hb : D.answer v q with _|(_|_) <;>
    simp [ha,hb,Probe.differs] at hq ⊢

/-- Once a candidate pair is announced, no further speech is needed. -/
def check (sep : D.Separated) (u v : W) : Trial W :=
  if hu : D.root u = true then
    if hv : D.root v = false then
      let h := (sep u v hu hv).witness
      .inspect (D.oriented h.choose h.choose_spec.choose)
    else .report true
  else .report false

lemma check_legal (sep : D.Separated) (u v : W) : D.Legal (D.check sep u v) := by
  rw [check]; split
  · split; exact .inspect _ _; exact .report _
  · exact .report _

lemma check_good (sep : D.Separated) (p : Coin) (w u v : W)
    (hu : D.root w = true → u = w) (hv : D.root w = false → v = w) :
    p.val ≤ (D.check sep u v).success D.root p w := by
  rw [check]
  split
  next h =>
    split
    next k =>
      have hs := (sep u v h k).witness.choose_spec.choose_spec
      rw [Trial.success,if_pos]
      cases hw : D.root w
      · rw [← hv hw]; exact hs.2
      · rw [← hu hw]; exact hs.1
    next k =>
      have hw : D.root w = true := by cases hw : D.root w <;> simp_all
      simpa [Trial.success,hw] using p.2.2
  next h =>
    have hw : D.root w = false := by cases hw : D.root w <;> simp_all
    simpa [Trial.success,hw] using p.2.2

/-- A block for one full binary message, carrying a continuation. -/
def sayWord (truth : W → Bool) (z : Bool) : {k : ℕ} → (W → Word k) → (Word k → Block W) → Block W
  | 0,_,g => g (fun i => Fin.elim0 i)
  | _+1,f,g => speak truth z (fun w => f w 0)
      (sayWord truth z (fun w => tail (f w)) (fun u => g (prepend true u)))
      (sayWord truth z (fun w => tail (f w)) (fun u => g (prepend false u)))

variable {D} {p : Coin} {m n k : ℕ}

lemma sayWord_access (z : Bool) (f : W → Word k) (g : Word k → Block W)
    (h : ∀ u, D.Access p n (g u)) : D.Access p n (sayWord D.root z f g) := by
  induction k with
  | zero => exact h _
  | succ k ih => exact .say _ _ (ih _ _ (fun _ => h _)) (ih _ _ (fun _ => h _))

lemma sayWord_turns (truth : W → Bool) (z : Bool) (f : W → Word k) (g : Word k → Block W)
    (h : ∀ u, (g u).turns ≤ m) : (sayWord truth z f g).turns ≤ k+m := by
  induction k with
  | zero => simpa [sayWord] using h (fun i => Fin.elim0 i)
  | succ k ih =>
    rw [sayWord,speak,turns]
    have a := ih (fun w => tail (f w)) (fun u => g (prepend true u)) (fun _ => h _)
    have b := ih (fun w => tail (f w)) (fun u => g (prepend false u)) (fun _ => h _)
    omega

/-- One verifier works on all histories on which the prescribed honest
speaker sent its true word. The dishonest side has every possible word. -/
lemma sayWord_on {A : Set W} {G : Arena W} {b : Vec W} (truth : W → Bool) (z : Bool)
    (f : W → Word k) (g : Word k → Block W)
    (h : ∀ u, OnBudget {w | w ∈ A ∧ (truth w = z → u = f w)} ((g u).thenPlay G) b) :
    OnBudget A ((sayWord truth z f g).thenPlay G) b := by
  induction k generalizing A with
  | zero =>
    obtain ⟨s,hs⟩ := h (fun i => Fin.elim0 i)
    exact ⟨s,fun w hw => hs w ⟨hw,fun _ => Subsingleton.elim _ _⟩⟩
  | succ k ih =>
    let I := fun w => if truth w = z then Band.fixed (if f w 0 then one else zero) else Band.free
    rw [sayWord,speak,thenPlay]
    apply on_read
    · apply ih
      intro u; obtain ⟨s,hs⟩ := h (prepend true u)
      refine ⟨s,fun w hw => hs w ⟨hw.1.1,fun ht => ?_⟩⟩
      have hh : 0 < (I w).hi := hw.1.2
      have e : f w 0 = true := by cases he : f w 0 <;> simp_all [I,Band.fixed,zero]
      rw [hw.2 ht,← e,prepend_tail]
    · apply ih
      intro u; obtain ⟨s,hs⟩ := h (prepend false u)
      refine ⟨s,fun w hw => hs w ⟨hw.1.1,fun ht => ?_⟩⟩
      have hh : (I w).lo < 1 := hw.1.2
      have e : f w 0 = false := by cases he : f w 0 <;> simp_all [I,Band.fixed,one]
      rw [hw.2 ht,← e,prepend_tail]

lemma check_on (sep : D.Separated) (u v : W) (p : Coin) (n : ℕ) :
    On {w | (D.root w = true → u = w) ∧ (D.root w = false → v = w)}
      ((D.check sep u v).panel D.root p n) (opt (cap p) n) := by
  rw [on_iff]
  change ∃ s, ∀ w ∈ _, risk s w ≤ opt (max (1/2) p.val) n
  rcases le_total (1/2) p.val with hp | hp
  · rw [max_eq_right hp]
    refine ⟨(D.check sep u v).score D.root p p n 1 1,fun w hw => ?_⟩
    simpa [opt] using (D.check sep u v).score_risk D.root p hp w
      (D.check_good sep p w u v hw.1 hw.2) n zero_le_one zero_le_one
  · rw [max_eq_left hp,opt_half]
    exact ⟨(D.check sep u v).toss D.root p n,fun w _ => (Trial.toss_risk _ _ _ _ _).le⟩

variable [Fintype W]

/-- Send two names once, then adjudicate their disagreement n times.
The announced explanations are unverified. No assumption of a truthful
revelation by the dishonest speaker is used. -/
def hearing [Nonempty W] (sep : D.Separated) (p : Coin) (n : ℕ) : Block W :=
  sayWord D.root true (code W) fun u => sayWord D.root false (code W) fun v =>
    series (fun _ => (D.check sep (decode W u) (decode W v)).block D.root p) 0 n

lemma hearing_access [Nonempty W] (sep : D.Separated) (p : Coin) (n : ℕ) :
    D.Access p n (hearing sep p n) := by
  apply sayWord_access; intro u; apply sayWord_access; intro v
  exact (D.check_legal sep _ _).series_access p n 0

lemma hearing_turns [Nonempty W] (sep : D.Separated) (p : Coin) (n : ℕ) :
    (hearing sep p n).turns ≤ 2*bits W+n := by
  rw [two_mul,add_assoc]
  apply sayWord_turns; intro u; apply sayWord_turns; intro v
  have hc : (D.check sep (decode W u) (decode W v)).turns ≤ 1 := by
    rw [check]; split_ifs <;> simp [Trial.turns]
  rw [turns_series]
  simp only [Trial.block_turns,Finset.sum_const,Finset.card_range,smul_eq_mul]
  exact (Nat.mul_le_mul_left n hc).trans_eq (Nat.mul_one n)

lemma hearing_upper [Nonempty W] (sep : D.Separated) (p : Coin) (n : ℕ) :
    ((hearing sep p n).thenPlay (Arena.decide D.root)).Meets (fun _ => opt (cap p) n) := by
  rw [← on_all,hearing]
  apply sayWord_on; intro u; apply sayWord_on; intro v
  rw [Trial.play_series]
  obtain ⟨s,hs⟩ := check_on sep (decode W u) (decode W v) p n
  exact ⟨s,fun w hw => hs w ⟨fun e => by rw [hw.1.2 e,decode_code],fun e => by rw [hw.2 e,decode_code]⟩⟩

omit [Fintype W] in
lemma chance (D : Dispute W Q) (p : Coin) (n m : ℕ) {δ : ℝ} (hd : 1/2 ≤ δ) : D.Feasible p n m δ := by
  refine ⟨.exit,.stop,Nat.zero_le _,(meets_iff _ _).mpr ?_⟩
  refine ⟨.mix half .done .done,fun w => ?_⟩
  change avg half (if D.root w then zero else one : Coin) (if D.root w then one else zero : Coin) ≤ δ
  cases h : D.root w <;> norm_num [avg,half,zero,one] <;> linarith

/-- Exact minimax risk with arbitrary interaction subject to n checks and
m transcript bits, once the two explanations fit. At separation failure the
answer is 1/2 even with unbounded communication and checking. -/
theorem sharp {x y : W} (hx : D.root x = true) (hy : D.root y = false)
    (hm : 2*bits W+n ≤ m) (p : Coin) (δ : ℝ) :
    D.Feasible p n m δ ↔ 1/2 ≤ δ ∨ (D.Separated ∧ opt (cap p) n ≤ δ) := by
  constructor
  · intro h
    rcases le_or_gt (1/2) δ with hd|hd
    · exact Or.inl hd
    exact Or.inr ⟨fun _ _ ht hf => (h.separated hd ht hf).2,h.lower hx hy⟩
  · rintro (hd|⟨sep,hd⟩)
    · exact chance D p n m hd
    let _ : Nonempty W := ⟨x⟩
    obtain ⟨s,hs⟩ := hearing_upper sep p n
    exact ⟨_,hearing_access sep p n,(hearing_turns sep p n).trans hm,s,fun w u => (hs w u).trans hd⟩

/-- One arbitrary positive target below chance forces separation everywhere.
Amplification then has exactly the same paid-query complexity as a known pair. -/
theorem phase {x y : W} (hx : D.root x = true) (hy : D.root y = false) (p : Coin) :
    (∀ δ : ℝ, 0 < δ → ∃ n m, D.Feasible p n m δ) ↔ 1/2 < p.val ∧ D.Separated := by
  constructor
  · intro h; obtain ⟨_,_,h⟩ := h (1/4) (by norm_num)
    exact ⟨(h.separated (by norm_num) hx hy).1,fun _ _ a b => (h.separated (by norm_num) a b).2⟩
  · rintro ⟨hp,sep⟩ δ hd
    obtain ⟨n,hn⟩ := opt_small p hp hd
    exact ⟨n,_,(sharp hx hy le_rfl p δ).mpr (Or.inr ⟨sep,by simpa only [cap,max_eq_right hp.le] using hn⟩)⟩

end Debate.Dispute
