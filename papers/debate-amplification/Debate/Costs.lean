import Debate.Bias

/-!
# Exact reduction of the full risk region to binary experiments

A comparison experiment is used in the proof; the implemented protocol asks
real questions. The result allows an arbitrary terminal game including
unequal false-alarm charges or referral costs in different latent states.
-/
noncomputable section
namespace Debate
open Arena Block Set

variable {W Q : Type} {x y : W} {G H K : Arena W} {a b c d : ℝ}

/-- The attainable upper risk region projected to a particular pair. -/
def Pair (x y : W) (G : Arena W) (a b : ℝ) := ∃ s : Plan G, risk s x ≤ a ∧ risk s y ≤ b

namespace Pair
lemma mono (h : Pair x y G a b) (ha : a ≤ c) (hb : b ≤ d) : Pair x y G c d := by
  obtain ⟨s,hs,ht⟩ := h
  exact ⟨s,hs.trans ha,ht.trans hb⟩

lemma mix (h : Pair x y G a b) (k : Pair x y G c d) (q : Coin) :
    Pair x y G (avg q a c) (avg q b d) := by
  obtain ⟨s,hs,ht⟩ := h
  obtain ⟨t,hu,hv⟩ := k
  obtain ⟨u,hw⟩ := (meets_iff _ _).mp (Dispute.absorbs q ((meets_iff G _).mpr ⟨s,le_rfl⟩)
    ((meets_iff G _).mpr ⟨t,le_rfl⟩))
  exact ⟨u,(hw x).trans (avg_mono q.2 hs hu),(hw y).trans (avg_mono q.2 ht hv)⟩

lemma bit {I : W → Band} {s : Plan H} {t : Plan K} (hi : Common (I x) (I y))
    (h : Pair x y G (risk s x) (risk s y)) (k : Pair x y G (risk t x) (risk t y)) :
    Pair x y G (risk (.follow (I := I) s t) x) (risk (.follow (I := I) s t) y) := by
  obtain ⟨q,hu,hv⟩ := hi
  exact (h.mix k ⟨q,(I x).bounds hu⟩).mono ((I x).le_worst hu _ _) ((I y).le_worst hv _ _)

/-- An exact comparison signal can be postprocessed to reproduce some
admissible law of a given question, including questions that reverse polarity. -/
lemma simulate {I J : W → Band} {s : Plan H} {t : Plan K} {p : Coin}
    (hx : J x = Band.fixed p) (hy : J y = Band.fixed ⟨1-p.val,sub_nonneg.mpr p.2.2,sub_le_self _ p.2.1⟩)
    (hi : Simulates p (I x) (I y)) (h : Pair x y G (risk s x) (risk s y))
    (k : Pair x y G (risk t x) (risk t y)) :
    Pair x y (.hear J G G) (risk (.follow (I := I) s t) x) (risk (.follow (I := I) s t) y) := by
  obtain ⟨u,v,hu,hv⟩ := hi
  obtain ⟨l,hl,hl'⟩ := h.mix k u
  obtain ⟨r,hr,hr'⟩ := h.mix k v
  refine ⟨.follow l r,?_,?_⟩
  · simp only [risk,hx,Band.worst,Band.fixed,max_self]
    exact (avg_mono p.2 hl hr).trans ((le_of_eq (by unfold avg; ring)).trans ((I x).le_worst hu _ _))
  · simp only [risk,hy,Band.worst,Band.fixed,max_self]
    exact (avg_mono ⟨sub_nonneg.mpr p.2.2,sub_le_self _ p.2.1⟩ hl' hr').trans
      ((le_of_eq (by unfold avg; ring)).trans ((I y).le_worst hv _ _))

/-- The reverse direction is subtler: the actual channel is an interval,
not the fixed endpoint. If the continuations have the wrong order, use a
constant continuation or a public half-mixture, which dominates in both worlds. -/
lemma repair {p : Coin} (hp : 1/2 ≤ p.val) {I : W → Band} (hx : p.val ≤ (I x).lo)
    (hy : (I y).hi ≤ 1-p.val) (h : Pair x y G a b) (k : Pair x y G c d) :
    Pair x y (.hear I G G) (avg p a c) (avg (1-p.val) b d) := by
  have hq : 1-p.val ∈ Icc (0:ℝ) 1 := ⟨sub_nonneg.mpr p.2.2,sub_le_self _ p.2.1⟩
  have ignore {u v : ℝ} (hu : Pair x y G u v) : Pair x y (.hear I G G) u v := by
    obtain ⟨s,hs,ht⟩ := hu
    exact ⟨.follow s s,by simpa [risk,Band.worst] using hs, by simpa [risk,Band.worst] using ht⟩
  rcases le_total a c with hac|hac <;> rcases le_total d b with hdb|hdb
  · obtain ⟨s,hs,hs'⟩ := h
    obtain ⟨t,ht,ht'⟩ := k
    obtain ⟨u,hu,he⟩ := (I x).attains (risk s x) (risk t x)
    obtain ⟨v,hv,hf⟩ := (I y).attains (risk s y) (risk t y)
    refine ⟨.follow s t,?_,?_⟩
    · rw [risk,← he]
      exact (avg_mono ((I x).bounds hu) hs ht).trans (avg_anti hac (hx.trans hu.1))
    · rw [risk,← hf,← avg_flip v,avg_flip p.val]
      exact (avg_mono ⟨sub_nonneg.mpr ((I y).bounds hv).2,sub_le_self _ ((I y).bounds hv).1⟩ ht' hs').trans
        (avg_anti hdb (by linarith [hv.2]))
  · exact (ignore h).mono (avg_between p.2 hac).1 (avg_between hq hdb).1
  · rw [← avg_flip p.val c a,avg_flip p.val b d]
    exact (ignore k).mono (avg_between hq hac).1 (avg_between p.2 hdb).1
  · apply (ignore (h.mix k half)).mono
    · rw [← avg_flip half.val,← avg_flip p.val]; exact avg_anti hac (by simp [half]; linarith)
    · exact avg_anti hdb (by change 1-p.val ≤ 1/2; linarith)
end Pair

namespace Dispute
open Classical
variable (D : Dispute W Q) (p : Coin)

/-- Accuracy of the *comparison* channel for the named pair. -/
def strength (x y : W) : Coin := if D.Apart x y then cap p else half

lemma strength_lower (x y : W) : 1/2 ≤ (D.strength p x y).val := by
  unfold strength; split; exact le_max_left _ _; exact le_rfl

def referenceLaw (c : Coin) (w : W) : Band := Band.fixed (if D.root w then c else
  ⟨1-c.val,sub_nonneg.mpr c.2.2,sub_le_self _ c.2.1⟩)

def repeats (I : W → Band) : ℕ → Arena W → Arena W
  | 0, g => g
  | n+1, g => .hear I (repeats I n g) (repeats I n g)

def reference (x y : W) (n : ℕ) (g : Arena W) := repeats (D.referenceLaw (D.strength p x y)) n g

lemma ignore_repeats (I : W → Band) (s : Plan G) (n : ℕ) : ∃ t : Plan (repeats I n G), risk t = risk s := by
  induction n with
  | zero => exact ⟨s,rfl⟩
  | succ _ ih =>
    obtain ⟨t,h⟩ := ih
    rw [repeats]; exact ⟨.follow t t,by funext w; simp [risk,h,Band.worst]⟩

variable {D p} {n m : ℕ} {T : Block W}

/-- Every admissible public protocol is dominated on a given opposite pair
by a fixed experiment with no strategic messages. -/
theorem Access.project (ht : D.Access p n T) (hx : D.root x = true) (hy : D.root y = false)
    (s : Plan (T.thenPlay G)) : Pair x y (D.reference p x y n G) (risk s x) (risk s y) := by
  induction ht with
  | stop =>
    obtain ⟨t,h⟩ := ignore_repeats (D.referenceLaw (D.strength p x y)) (G := G) s _
    exact ⟨t,(congrFun h _).le,(congrFun h _).le⟩
  | pick _ _ ih jh =>
    revert s; rw [thenPlay]; intro s
    cases s with | mix q u v => exact (ih u).mix (jh v) q
  | say z f _ _ ih jh =>
    revert s; rw [speak,thenPlay]; intro s
    cases s with | follow u v =>
    refine Pair.bit ?_ (ih u) (jh v)
    cases z <;> simp only [hx,hy,Bool.false_eq_true,Bool.true_eq_false,↓reduceIte]
    · exact ⟨_,(if f y then one else zero).2,(Band.fixed _).low⟩
    · exact ⟨_,(Band.fixed _).low,(if f x then one else zero).2⟩
  | draw q _ _ ih jh =>
    revert s; rw [thenPlay]; intro s
    cases s with | follow u v => exact Pair.bit ⟨_,(Band.fixed q).low,(Band.fixed q).low⟩ (ih u) (jh v)
  | inspect q t _ _ ih jh =>
    revert s; rw [thenPlay,reference,repeats]; intro s
    cases s with | follow u v =>
    refine Pair.simulate (p := D.strength p x y) (by simp [referenceLaw,hx])
      (by simp [referenceLaw,hy]) ?_ (ih u) (jh v)
    by_cases h : D.Apart x y
    · rw [strength,if_pos h]; exact Simulates.observation p _ _
    · apply Common.simulates; apply common_observed; rw [oriented_differs]; exact fun he => h ⟨q,he⟩

/-- Choose a genuine disagreement when possible, and a public coin when the
comparison experiment is uninformative. This tree has one public bit. -/
def ask (D : Dispute W Q) (p : Coin) (x y : W) : Trial W :=
  if h : D.Apart x y then
    if 1/2 ≤ p.val then .inspect (D.oriented h.witness.choose h.witness.choose_spec.choose)
    else .draw half (.report true) (.report false)
  else .draw half (.report true) (.report false)

lemma ask_legal : D.Legal (D.ask p x y) ∧ (D.ask p x y).turns = 1 := by
  rw [ask]; split_ifs
  · exact ⟨.inspect _ _,rfl⟩
  all_goals exact ⟨.draw _ (.report _) (.report _),rfl⟩

lemma ask_law : ∃ I : W → Band, (D.ask p x y).block D.root p = query I ∧
    (D.strength p x y).val ≤ (I x).lo ∧ (I y).hi ≤ 1-(D.strength p x y).val := by
  rw [ask,strength]; split
  next h =>
    split
    next hp =>
      refine ⟨fun w => observed p (D.oriented h.witness.choose h.witness.choose_spec.choose w),rfl,?_⟩
      simp only [h.witness.choose_spec.choose_spec.1,h.witness.choose_spec.choose_spec.2,cap,max_eq_right hp]
      exact ⟨le_rfl,le_rfl⟩
    next hp =>
      exact ⟨fun _ => Band.fixed half,rfl,by norm_num [Band.fixed,cap,half,max_eq_left (le_of_not_ge hp)]⟩
  next _ => exact ⟨fun _ => Band.fixed half,rfl,by norm_num [Band.fixed,half]⟩

lemma implement (hx : D.root x = true) (hy : D.root y = false)
    (s : Plan (D.reference p x y n G)) : Pair x y
    ((series (fun _ => (D.ask p x y).block D.root p) 0 n).thenPlay G) (risk s x) (risk s y) := by
  obtain ⟨I,hi,hu,hv⟩ := ask_law (D := D) (p := p) (x := x) (y := y)
  simp only [hi]
  suffices ∀ i, Pair x y ((series (fun _ => query I) i n).thenPlay G) (risk s x) (risk s y) from this 0
  induction n with
  | zero => exact fun _ => ⟨s,le_rfl,le_rfl⟩
  | succ n ih =>
    revert s; rw [reference,repeats]; intro s
    cases s with | follow l r =>
    intro i; rw [series,play_link,query,thenPlay,thenPlay]
    simp only [risk,referenceLaw,hx,hy,↓reduceIte,Bool.false_eq_true,Band.worst,Band.fixed,max_self]
    exact Pair.repair (D.strength_lower p x y) hu hv (ih l (i+1)) (ih r (i+1))

variable [Fintype W] {i j : W}

/-- Malformed words decode to a public default on the appropriate side.
The dishonest speaker may name any explanation on its side. -/
def name (D : Dispute W Q) (i : W) (u : Word (bits W)) : W :=
  let _ : Nonempty W := ⟨i⟩
  let x := decode W u
  if D.root x = D.root i then x else i

lemma name_ok (i : W) (u : Word (bits W)) : D.root (D.name i u) = D.root i := by
  simp only [name]; split <;> simp_all

lemma name_honest (h : D.root x = D.root i) : D.name i (code W x) = x := by
  simp [name,decode_code,h]

/-- One common experiment for every downstream objective and every risk
vector. The strategies, unlike the experiment, can depend on the objective. -/
def atlas (D : Dispute W Q) (p : Coin) (i j : W) (n : ℕ) : Block W :=
  sayWord D.root true (code W) fun u => sayWord D.root false (code W) fun v =>
    series (fun _ => (D.ask p (D.name i u) (D.name j v)).block D.root p) 0 n

lemma atlas_legal : D.Access p n (D.atlas p i j n) ∧ (D.atlas p i j n).turns ≤ 2*bits W+n := by
  constructor
  · apply sayWord_access; intro u; apply sayWord_access; intro v
    exact ask_legal.1.series_access _ _ _
  · rw [two_mul,add_assoc]
    apply sayWord_turns; intro u; apply sayWord_turns; intro v
    rw [turns_series]
    simp [Trial.block_turns,ask_legal.2]

def Envelope (D : Dispute W Q) (p : Coin) (n : ℕ) (G : Arena W) (b : Vec W) :=
  ∀ x y, D.root x = true → D.root y = false → Pair x y (D.reference p x y n G) (b x) (b y)

omit [Fintype W] in
lemma Access.envelope (ht : D.Access p n T) {b : Vec W} (h : (T.thenPlay G).Meets b) :
    D.Envelope p n G b := by
  obtain ⟨s,hs⟩ := (meets_iff _ _).mp h
  exact fun x y hx hy => (ht.project hx hy s).mono (hs x) (hs y)

lemma realize_envelope (hi : D.root i = true) (hj : D.root j = false) {b : Vec W}
    (h : D.Envelope p n G b) : ((D.atlas p i j n).thenPlay G).Meets b := by
  rw [← on_every,atlas]
  apply sayWord_on; intro u; apply sayWord_on; intro v
  have hx := (name_ok (D := D) i u).trans hi
  have hy := (name_ok (D := D) j v).trans hj
  obtain ⟨s,hs,ht⟩ := h _ _ hx hy
  obtain ⟨t,hl,hr⟩ := (implement hx hy s).mono hs ht
  rw [on_budget]
  refine ⟨t,fun w hw => ?_⟩
  cases e : D.root w with
  | true =>
    have eq : D.name i u = w := by rw [hw.1.2 e]; exact name_honest (e.trans hi.symm)
    exact eq ▸ hl
  | false =>
    have eq : D.name j v = w := by rw [hw.2 e]; exact name_honest (e.trans hj.symm)
    exact eq ▸ hr

/-- Uniform dominance over all finite transcripts using at most n paid
checks. The upper protocol spends at most n + twice the name length. -/
theorem dominance (hi : D.root i = true) (hj : D.root j = false) (ht : D.Access p n T)
    (s : Plan (T.thenPlay G)) : ((D.atlas p i j n).thenPlay G).Meets (risk s) :=
  realize_envelope hi hj (ht.envelope ((meets_iff _ _).mpr ⟨s,le_rfl⟩))

/-- Pairwise conditions suffice simultaneously, including at equality,
for arbitrary costs and even an arbitrary common future game. -/
theorem reduction (hi : D.root i = true) (hj : D.root j = false) (hm : 2*bits W+n ≤ m)
    (p : Coin) (G : Arena W) (b : Vec W) :
    (∃ T, D.Access p n T ∧ T.turns ≤ m ∧ (T.thenPlay G).Meets b) ↔ D.Envelope p n G b := by
  constructor
  · rintro ⟨T,h,_,hs⟩; exact h.envelope hs
  · exact fun h => ⟨_,atlas_legal.1,atlas_legal.2.trans hm,realize_envelope hi hj h⟩

end Dispute
end Debate
