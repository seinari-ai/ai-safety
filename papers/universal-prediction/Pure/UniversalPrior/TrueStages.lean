import Pure.UniversalPrior.WeakEnum

/-! A finite oracle transcript is accepted at stage s if its bits agree
with both the s and s+1 approximations. At arbitrarily late common stages,
the first still-incorrect bit is precisely a bit that changes next. This
avoids any need to recognize those stages or to serialize simultaneous
entries into the halting set. -/
namespace UniversalPrior.Oracle
open Primrec Nat.Partrec.Code Filter
open scoped Classical

noncomputable def jump (n : ℕ) : Bool :=
  decide (eval (Denumerable.ofNat Nat.Partrec.Code n.unpair.1) n.unpair.2).Dom

theorem query {X : Type} [Primcodable X] {P : X → Prop} (h : REPred P) :
    ∃ f : X → ℕ, Primrec f ∧ ∀ x, jump (f x) = true ↔ P x := by
  obtain ⟨c,hc⟩ := exists_code.mp h
  refine ⟨_,Primrec₂.natPair.comp (const (Encodable.encode c)) Primrec.encode,fun x => ?_⟩
  simp [jump,hc,Part.dom_iff_mem]

def now (s n : ℕ) : Bool :=
  (evaln s (Denumerable.ofNat Nat.Partrec.Code n.unpair.1) n.unpair.2).isSome

theorem prim_now : Primrec₂ now := option_isSome.comp (primrec_evaln.comp
  ((fst.pair ((Primrec.ofNat _).comp (fst.comp (unpair.comp snd)))).pair (snd.comp (unpair.comp snd))))

private theorem monotone_now {s t n : ℕ} (hst : s ≤ t) (h : now s n = true) : now t n = true := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp h
  exact Option.isSome_iff_exists.mpr ⟨x,evaln_mono hst hx⟩

theorem jump_iff (n) : jump n = true ↔ ∃ s, now s n = true := by
  simp only [jump,decide_eq_true_eq,Part.dom_iff_mem,evaln_complete,now,Option.isSome_iff_exists,Option.mem_def]
  exact exists_comm

private theorem stays {s t n : ℕ} (hst : s ≤ t) (he : now s n = jump n) : now t n = jump n := by
  by_cases h : jump n = true
  · exact (monotone_now hst (he.trans h)).trans h.symm
  · simp only [Bool.eq_false_iff.mpr h]
    exact Bool.eq_false_iff.mpr fun e => h ((jump_iff n).mpr ⟨t,e⟩)

theorem settles (n) : ∀ᶠ s in atTop, now s n = jump n := by
  by_cases h : jump n = true
  · obtain ⟨s,hs⟩ := (jump_iff n).mp h
    exact eventually_atTop.mpr ⟨s,fun _ hst => stays hst (hs.trans h.symm)⟩
  · exact Eventually.of_forall fun s => (Bool.eq_false_iff.mpr
      fun e => h ((jump_iff n).mpr ⟨s,e⟩)).trans (Bool.eq_false_iff.mpr h).symm

def TrueStage (s : ℕ) : Prop := ∀ n, now s n ≠ jump n → ∃ m ≤ n, now s m ≠ now (s+1) m

theorem true_stages (N : ℕ) : ∃ s ≥ N, TrueStage s := by
  by_cases hex : ∃ n, now N n ≠ jump n
  · let n := Nat.find hex
    obtain ⟨a,ha⟩ := eventually_atTop.mp (settles n)
    have hc : ∃ k, now (N+k+1) n = jump n := ⟨a,ha _ (by omega)⟩
    let k := Nat.find hc
    refine ⟨N+k,by omega,fun m hm => ⟨n,?_,?_⟩⟩
    · exact le_of_not_gt fun lt => hm (stays (by omega : N ≤ N+k) (not_not.mp (Nat.find_min hex lt)))
    · intro he
      have bad : now (N+k) n = jump n := he.trans (Nat.find_spec hc)
      by_cases hz : k = 0
      · rw [hz,Nat.add_zero] at bad; exact Nat.find_spec hex bad
      · exact Nat.find_min hc (m := k-1) (by change k-1 < k; omega)
          (by rwa [show N+(k-1)+1 = N+k by omega])
  · exact ⟨N,le_rfl,fun m hm => (hex ⟨m,hm⟩).elim⟩

variable {X Y : Type}

/-- A finite accepting computation records the initial segment of the
halting oracle that sufficed to answer its queries. -/
def Answer (G : X × Word × Y → Prop) (x : X) (y : Y) :=
  ∃ p : Word, pref jump p.length = p ∧ G (x,p,y)

variable [Primcodable X] [Primcodable Y]

def Computes (f : X → Y) :=
  ∃ G : X × Word × Y → Prop, REPred G ∧ ∀ x y, Answer G x y ↔ f x = y

def accepts (p : Word) (s : ℕ) := ∀ n < p.length,
  p[n]? = some (now s n) ∧ now s n = now (s+1) n

theorem prim_accepts : PrimrecRel accepts := by
  have ht : PrimrecRel (fun n (z : Word × ℕ) => z.1[n]? = some (now z.2 n) ∧
      now z.2 n = now (z.2+1) n) :=
    (Primrec.eq.comp (list_getElem?.comp (fst.comp snd) fst)
      (option_some.comp (prim_now.comp (snd.comp snd) fst))).and
      (Primrec.eq.comp (prim_now.comp (snd.comp snd) fst) (prim_now.comp (succ.comp (snd.comp snd)) fst))
  exact (ht.forall_mem_list.comp (list_range.comp (list_length.comp fst)) .id).of_eq (by simp [accepts])

private theorem pref_bits (p : Word) : pref jump p.length = p ↔ ∀ n < p.length, p[n]? = some (jump n) := by
  constructor
  · intro he n hn
    have e := congrArg (fun w : Word => w[n]?) he
    simpa [pref,hn] using e.symm
  · intro h
    apply List.ext_getElem (by simp [pref])
    intro n hn hn'
    simpa [pref] using ((List.getElem?_eq_some_iff.mp (h n hn')).choose_spec).symm

theorem TrueStage.correct {s : ℕ} (hs : TrueStage s) {p : Word} (h : accepts p s) : pref jump p.length = p := by
  apply (pref_bits p).mpr
  intro n hn
  have eq : now s n = jump n := by
    by_contra bad
    obtain ⟨m,hm,hne⟩ := hs n bad
    exact hne (h m (hm.trans_lt hn)).2
  exact (h n hn).1.trans (congrArg some eq)

theorem accepts_eventually (p : Word) : ∀ᶠ s in atTop, accepts p s ↔ pref jump p.length = p := by
  have he : ∀ᶠ s in atTop, ∀ n ∈ Finset.range p.length, now s n = jump n :=
    (eventually_all_finset _).mpr fun n _ => settles n
  refine he.mono fun s hs => ?_
  rw [pref_bits]
  exact ⟨fun h n hn => (h n hn).1.trans (congrArg _ (hs n (Finset.mem_range.mpr hn))),
    fun h n hn => by rw [hs n (Finset.mem_range.mpr hn),stays (Nat.le_succ s) (hs n (Finset.mem_range.mpr hn))]; exact ⟨h n hn,rfl⟩⟩

/-- No functionality condition is imposed on candidate programs: for a
multivalued request the least successful certificate supplies a stable answer.
All genuinely undefined requests are idle together at every true stage. -/
theorem simultaneous [Inhabited Y] {G : X × Word × Y → Prop} (hg : REPred G) :
    ∃ a : X × ℕ → Option Y, Primrec a ∧
      (∀ x, (∃ y, Answer G x y) → ∃ y, Answer G x y ∧ ∀ᶠ s in atTop, a (x,s) = some y) ∧
      ∀ s, TrueStage s → ∀ x y, a (x,s) = some y → Answer G x y := by
  obtain ⟨b,hb,he⟩ := re_iff_prim_witness.mp hg
  let d (n : ℕ) := (@Encodable.decode (Word × Y × ℕ) _ n).getD default
  have hd : Primrec d := option_getD_default.comp Primrec.decode
  let test (n : ℕ) (z : X × ℕ) := accepts (d n).1 z.2 ∧ b ((z.1,(d n).1,(d n).2.1),(d n).2.2) = true
  have ht : PrimrecRel test := by
    have hn : Primrec (fun z : ℕ × X × ℕ => d z.1) := hd.comp fst
    exact (prim_accepts.comp (fst.comp hn) (snd.comp snd)).and (Primrec.eq.comp
      (hb.comp (((fst.comp snd).pair ((fst.comp hn).pair (fst.comp (snd.comp hn)))).pair
        (snd.comp (snd.comp hn)))) (const true))
  let first (n : ℕ) (z : X × ℕ) := test n z ∧ ∀ m ∈ List.range n, ¬test m z
  have hf : PrimrecRel first := ht.and (ht.not.forall_mem_list.comp (list_range.comp fst) snd)
  let L (z : X × ℕ) := (List.range z.2).filter fun n => decide (first n z)
  let a (z : X × ℕ) := (L z).head?.map fun n => (d n).2.1
  have ha : Primrec a := option_map (list_head?.comp (hf.listFilter.comp (list_range.comp snd) .id))
    (fst.comp (snd.comp (hd.comp snd)))
  have win (z) (n) (hn : first n z) (hl : n < z.2) : a z = some (d n).2.1 := by
    have mem : n ∈ L z := List.mem_filter.mpr ⟨List.mem_range.mpr hl,decide_eq_true hn⟩
    refine Option.map_eq_some_iff.mpr ⟨n,?_,rfl⟩
    cases e : L z with
    | nil => rw [e] at mem; simp at mem
    | cons m ms =>
      have hm : first m z := of_decide_eq_true (List.mem_filter.mp (show m ∈ L z by simp [e])).2
      have eq : m = n := le_antisymm (le_of_not_gt fun h => hm.2 n (List.mem_range.mpr h) hn.1)
        (le_of_not_gt fun h => hn.2 m (List.mem_range.mpr h) hm.1)
      simp [eq]
  refine ⟨a,ha,?_,?_⟩
  · rintro x ⟨y,p,hp,hy⟩
    let good (m : ℕ) := pref jump (d m).1.length = (d m).1 ∧ b ((x,(d m).1,(d m).2.1),(d m).2.2) = true
    have ev (m) : ∀ᶠ s in atTop, test m (x,s) ↔ good m :=
      (accepts_eventually _).mono fun s hs => and_congr_left' hs
    obtain ⟨k,hk⟩ := (he _).mp hy
    have hex : ∃ n, good n := ⟨Encodable.encode (p,y,k),by simp [good,d,hp,hk]⟩
    let n := Nat.find hex
    have hn : good n := Nat.find_spec hex
    refine ⟨(d n).2.1,⟨_,hn.1,(he _).mpr ⟨_,hn.2⟩⟩,?_⟩
    have prior : ∀ᶠ s in atTop, ∀ m ∈ Finset.range n, test m (x,s) ↔ good m :=
      (eventually_all_finset _).mpr fun m _ => ev m
    filter_upwards [prior,ev n,eventually_gt_atTop n] with s hs he' hlt
    exact win _ _ ⟨he'.mpr hn,fun m hm h => Nat.find_min hex (List.mem_range.mp hm)
      ((hs m (Finset.mem_range.mpr (List.mem_range.mp hm))).mp h)⟩ hlt
  · intro s hs x y hy
    obtain ⟨n,hne,rfl⟩ := Option.map_eq_some_iff.mp hy
    have hn : first n (x,s) := of_decide_eq_true
      (List.mem_filter.mp (List.mem_of_mem_head? (show n ∈ (L (x,s)).head? from hne))).2
    exact ⟨_,hs.correct hn.1.1,(he _).mpr ⟨_,hn.1.2⟩⟩

/-- A single jump question checks whether a candidate value will ever
be contradicted after a proposed stage. No change bound is needed. -/
theorem of_computable_limit {f : X → Y} {a : X × ℕ → Y} (ha : Computable a)
    (stable : ∀ x, ∀ᶠ n in atTop, a (x,n) = f x) : Computes f := by
  let bad (z : X × Y × ℕ) := ∃ j, a (z.1,z.2.2+j) ≠ z.2.1
  have hb : REPred bad := by
    have hi : Primrec (fun z : (X × Y × ℕ) × ℕ => (z.1.1,z.1.2.2+z.2)) :=
      (fst.comp fst).pair (nat_add.comp (snd.comp (snd.comp fst)) snd)
    have hy : Primrec (fun z : (X × Y × ℕ) × ℕ => z.1.2.1) := fst.comp (snd.comp fst)
    have he : PrimrecPred (fun p : Y × Y => p.1 = p.2) := Primrec.eq
    exact Atomless.re_ex (he.computablePred.decide.comp ((ha.comp hi.to_comp).pair hy.to_comp)).computablePred.not.to_re
  obtain ⟨q,hq,eq⟩ := query hb
  let G (z : X × Word × Y) := ∃ n, z.2.1[q (z.1,z.2.2,n)]? = some false
  have hg : REPred G := Atomless.re_ex (Atomless.re_prim (Primrec.eq.comp
    (list_getElem?.comp (fst.comp (snd.comp fst))
      (hq.comp ((fst.comp fst).pair ((snd.comp (snd.comp fst)).pair snd)))) (const (some false))))
  refine ⟨G,hg,fun x y => ?_⟩
  obtain ⟨m,hm⟩ := eventually_atTop.mp (stable x)
  constructor
  · rintro ⟨p,hp,n,hno⟩
    have h : ¬ bad (x,y,n) := by
      intro h
      have he := (pref_bits p).mp hp _ (List.getElem?_eq_some_iff.mp hno).choose
      rw [(eq _).mpr h] at he
      simp [he] at hno
    exact (hm (n+m) (by omega)).symm.trans (not_not.mp (fun e => h ⟨m,e⟩))
  · rintro rfl
    have hno : jump (q (x,f x,m)) = false := Bool.eq_false_iff.mpr fun h => by
      obtain ⟨k,hk⟩ := (eq _).mp h
      exact hk (hm (m+k) (by omega))
    let p := pref jump (q (x,f x,m)+1)
    have hl : p.length = q (x,f x,m)+1 := List.length_ofFn
    have hp : pref jump p.length = p := by rw [hl]
    exact ⟨p,hp,m,((pref_bits p).mp hp (q (x,f x,m)) (by rw [hl]; omega)).trans (congrArg some hno)⟩

/-- Limit lemma with a primitive-recursive stage map. Conversely one jump
query asks whether a proposed answer is ever contradicted later. -/
theorem computes_iff [Inhabited Y] {f : X → Y} :
    Computes f ↔ ∃ a : X × ℕ → Y, Primrec a ∧ ∀ x, ∀ᶠ n in atTop, a (x,n) = f x := by
  constructor
  · rintro ⟨G,hg,eq⟩
    obtain ⟨a,ha,stable,_⟩ := simultaneous hg
    refine ⟨_,option_getD_default.comp ha,fun x => ?_⟩
    obtain ⟨y,hy,hs⟩ := stable x ⟨_,(eq x _).mpr rfl⟩
    exact hs.mono fun n hn => by simp [hn,(eq x y).mp hy]
  · rintro ⟨a,ha,stable⟩; exact of_computable_limit ha.to_comp stable

/-- Each program recurs arbitrarily late; a single primitive-recursive
stage procedure handles every program, parameter, and partial request. -/
theorem requests (X Y : Type) [Primcodable X] [Primcodable Y] [Inhabited Y] :
    ∃ a : (ℕ × X) × ℕ → Option Y, Primrec a ∧
      (∀ f : X → Y, Computes f → ∀ N : ℕ, ∃ i ≥ N, ∀ x, ∀ᶠ s in atTop, a ((i,x),s) = some (f x)) ∧
      ∀ i x, (∃ y, ∀ᶠ s in atTop, a ((i,x),s) = some y) ∨ ∀ s, TrueStage s → a ((i,x),s) = none := by
  obtain ⟨U,hu,hall⟩ := Weak.enumerate (X × Word × Y)
  let G (z : (ℕ × X) × Word × Y) := U z.1.1 (z.1.2,z.2)
  have hg : REPred G := Atomless.re_pull hu ((fst.comp fst).pair ((snd.comp fst).pair snd))
  obtain ⟨a,ha,hs,ht⟩ := simultaneous hg
  refine ⟨a,ha,?_,?_⟩
  · rintro f ⟨H,hh,hf⟩ N
    obtain ⟨i,hi,eq⟩ := hall H hh N
    have same (x y) : Answer G (i,x) y ↔ f x = y := by simpa only [Answer,G,eq] using hf x y
    refine ⟨i,hi,fun x => ?_⟩
    obtain ⟨y,hy,st⟩ := hs (i,x) ⟨_,(same x _).mpr rfl⟩
    rwa [(same x y).mp hy]
  · intro i x
    by_cases h : ∃ y, Answer G (i,x) y
    · obtain ⟨y,_,st⟩ := hs _ h
      exact .inl ⟨y,st⟩
    · right; intro s ht'
      cases eq : a ((i,x),s) with
      | none => rfl
      | some y => exact (h ⟨y,ht s ht' _ _ eq⟩).elim

omit [Primcodable X] [Primcodable Y] in
/-- Arbitrarily late simultaneous correctness for any finite block of requests,
including those whose stage outputs oscillate outside the true stages. -/
theorem sync {a : X × ℕ → Option Y}
    (h : ∀ x, (∃ y, ∀ᶠ s in atTop, a (x,s) = some y) ∨ ∀ s, TrueStage s → a (x,s) = none)
    (F : Finset X) (N : ℕ) : ∃ s ≥ N, TrueStage s ∧ ∀ x ∈ F,
      (∀ j, TrueStage j → a (x,j) = none) ∨ ∀ᶠ t in atTop, a (x,t) = a (x,s) := by
  have he : ∀ᶠ s in atTop, ∀ x ∈ F, TrueStage s →
      (∀ j, TrueStage j → a (x,j) = none) ∨ ∀ᶠ t in atTop, a (x,t) = a (x,s) := by
    refine (eventually_all_finset F).mpr fun x _ => ?_
    rcases h x with ⟨y,hy⟩ | hx
    · exact hy.mono fun s hs _ => .inr (by rwa [hs])
    · exact Eventually.of_forall fun _ _ => .inl hx
  obtain ⟨m,hm⟩ := eventually_atTop.mp he
  obtain ⟨s,hs,ht⟩ := true_stages (max m N)
  exact ⟨s,by omega,ht,fun x hx => hm s (by omega) x hx ht⟩

end UniversalPrior.Oracle
