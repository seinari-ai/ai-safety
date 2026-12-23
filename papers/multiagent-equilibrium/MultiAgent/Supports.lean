import MultiAgent.Economics
import MultiAgent.Separation

/-! Coherent substitution for product channels. A replacement cell is chosen
once per issuer. A book inside that cell may be chosen anew per refusal. -/
namespace MultiAgent.Inspection
open Machine
variable {N : ℕ} {G : EmbeddedGame N} (C : Fin N → ℕ) (φ : Field G)
  (D : Fin N → ℕ) (ψ : Field G)

abbrev Slots (G : EmbeddedGame N) := Fin N → Option (Fin N × G.Move) → Prop

def menus (G : EmbeddedGame N) : Slots G := fun j k => ∀ i a, k = some (i,a) → i ≠ j
def plain (G : EmbeddedGame N) : Slots G := fun _ k => k = none

def Supports (T : Slots G) : Prop := ∀ i j : Fin N, i ≠ j → ∀ v : G.Plan, ∃ w : G.Plan,
  ∀ v' : G.Plan, channel C φ i j v' = channel C φ i j v → ∀ k, T j k → ∃ w' : G.Plan,
    channel D ψ i j w' = channel D ψ i j w ∧ w' none = v' none ∧ w' k = v' k

variable {C φ D ψ}

/-- A common B-cell for every B-observer of j. If anyone sees j under B
but is blind under A, the substitute cell must work on the whole domain. -/
private theorem coherent {T : Slots G} (h : Supports C φ D ψ T) (j : Fin N) :
    ∃ f : G.Plan → G.Plan,
    (∀ i v w, channel C φ i j v = channel C φ i j w → channel D ψ i j (f v) = channel D ψ i j (f w)) ∧
    ∀ v k, T j k → ∃ w, (∀ i, channel D ψ i j w = channel D ψ i j (f v)) ∧ w none = v none ∧ w k = v k := by
  classical
  have same {l : Fin N} (hl : D j < D l) (w u : G.Plan)
      (e : channel D ψ l j w = channel D ψ l j u) (i : Fin N) : channel D ψ i j w = channel D ψ i j u := by
    simp [channel,hl] at e; simp [channel,e]
  by_cases blind : ∃ l, D j < D l ∧ ¬C j < C l
  · obtain ⟨l,hl,hc⟩ := blind
    obtain ⟨w,hw⟩ := h l j (by rintro rfl; exact lt_irrefl _ hl) (fun _ => 0)
    refine ⟨fun _ => w,fun _ _ _ _ => rfl,fun v k hk => ?_⟩
    obtain ⟨u,he,hu⟩ := hw v (by simp [channel,hc]) k hk
    exact ⟨u,same hl _ _ he,hu⟩
  by_cases live : ∃ l, D j < D l
  · obtain ⟨l,hl⟩ := live
    let rep := fun a : G.Move => if he : ∃ v, φ j v = a then he.choose else (fun _ => 0 : G.Plan)
    have eq (v : G.Plan) : φ j (rep (φ j v)) = φ j v := by
      have he : ∃ u, φ j u = φ j v := ⟨v,rfl⟩
      simp only [rep,dif_pos he]; exact he.choose_spec
    choose f hf using h l j (by rintro rfl; exact lt_irrefl _ hl)
    refine ⟨fun v => f (rep (φ j v)),?_,fun v k hk => ?_⟩
    · intro i v w e
      by_cases hi : D j < D i
      · have hc : C j < C i := by_contra fun hn => blind ⟨i,hi,hn⟩
        simp [channel,hc] at e; simp only [e]
      · simp [channel,hi]
    · obtain ⟨u,he,hu⟩ := hf (rep (φ j v)) v (by simp [channel,eq]) k hk
      exact ⟨u,same hl _ _ he,hu⟩
  · exact ⟨id,fun i v w _ => by simp [channel,show ¬D j < D i from fun hi => live ⟨i,hi⟩],
      fun v _ _ => ⟨v,fun _ => rfl,rfl,rfl⟩⟩

/-- The two clauses can use different counterfactual books, but not
different outsider moves. This is where entrywise marginal support fails. -/
theorem Supports.transfer {T : Slots G} (h : Supports C φ D ψ T) (F H : Family N)
    (ord : ∀ j, T j none) (san : ∀ S, H S → ∀ j ∈ S, ∀ i, i ∉ S → ∀ a, T j (some (i,a)))
    {x : G.Play} (ok : Feasible D ψ (localTest G F H) x) : Feasible C φ (localTest G F H) x := by
  intro S hn
  obtain ⟨d,hd⟩ := ok S hn
  choose f hf hw using coherent h
  let g : G.Book → G.Book := fun z j => f j (z j)
  have ex (i : Fin N) : ∃ e : G.Play → G.Move, ∀ z : G.Book,
      e (view C φ S i z) = d i (view D ψ S i (g z)) := by
    apply factor _ (fun z => d i (view D ψ S i (g z)))
    intro z w eq
    apply congrArg (d i); funext j
    by_cases hj : j ∈ S
    · have e : channel C φ i j (z j) = channel C φ i j (w j) := by
        simpa [channel,view,mask,hj] using congrFun eq j
      simpa [channel,view,mask,hj,g] using hf j i _ _ e
    · simp [view,mask,hj]
  choose e he using ex
  refine ⟨e,fun z => ?_⟩
  let y := reply C φ S e z
  have lift (k) (hk : ∀ j ∈ S, T j k) : ∃ w : G.Book, localTest G F H x S w ∧
      normal w = normal y ∧ ∀ j ∈ S, w j k = y j k := by
    have row (j) : ∃ u : G.Plan, j ∈ S → (∀ i, channel D ψ i j u = channel D ψ i j (g z j)) ∧
        u none = z j none ∧ u k = z j k := by
      by_cases hj : j ∈ S
      · obtain ⟨u,hu⟩ := hw j (z j) k (hk j hj); exact ⟨u,fun _ => hu⟩
      exact ⟨z j,fun h' => (hj h').elim⟩
    choose u hu using row
    refine ⟨_,hd u,?_,fun j hj => by simp [y,reply,splice,hj,(hu j hj).2.2]⟩
    funext i
    by_cases hi : i ∈ S
    · simp [normal,y,reply,splice,hi,(hu i hi).2.1]
    have hv : view D ψ S i u = view D ψ S i (g z) := by
      funext j
      by_cases hj : j ∈ S
      · simpa [view,mask,hj,channel] using (hu j hj).1 i
      · simp [view,mask,hj]
    simp [normal,y,reply,splice,hi,he,hv]
  change localTest G F H x S y
  constructor
  · obtain ⟨_,ht,eq,_⟩ := lift none (fun j _ => ord j)
    rw [← eq]; exact ht.1
  · intro hh i hi a
    obtain ⟨_,ht,eq,hk⟩ := lift (some (i,a)) (fun j hj => san S hh j hj i hi a)
    rw [← eq]; exact mt (exposed_congr hk).mpr (ht.2 hh i hi a)

theorem menu_transfer (h : Supports C φ D ψ (menus G)) (F H : Family N)
    {x : G.Play} (ok : Feasible D ψ (localTest G F H) x) : Feasible C φ (localTest G F H) x := by
  apply h.transfer F H (by simp [menus]) _ ok
  intro S _ j hj i hi a l b he
  obtain ⟨rfl,rfl⟩ := Option.some.inj he |> Prod.mk.inj
  exact fun e => hi (e ▸ hj)

def dummy (G : EmbeddedGame N) : Field G := fun j v => v (some (j,0))

theorem dummy_iff (C D : Fin N → ℕ) (F H : Family N) (x : G.Play) :
    Feasible D (dummy G) (localTest G F H) x ↔ Feasible C (fun _ _ => 0) (localTest G F H) x := by
  constructor
  · apply menu_transfer
    intro i j _ v
    refine ⟨fun _ => 0,fun u _ k hk => ⟨Function.update u (some (j,0)) 0,?_,?_,?_⟩⟩
    · simp [channel,dummy]
    · simp
    · exact Function.update_of_ne (fun he => hk _ _ he rfl) ..
  · apply menu_transfer
    exact fun _ _ _ v => ⟨v,fun u _ _ _ => ⟨u,by simp [channel],rfl,rfl⟩⟩

/-- Ordinary-support lower bound, sharpened to binary joint witnesses. -/
theorem ordinary_witness (bad : ¬ Supports C φ D ψ (plain G)) :
    ∃ (u : Utility G) (x : G.Play), let H := game G u
      (∀ y l, u y l = 0 ∨ u y l = 1) ∧ Efficient H x ∧
      Feasible D (G := H) ψ (joint H) x ∧
      ¬Feasible C (G := H) φ (localTest H (fun _ => True) (fun _ => False)) x := by
  classical
  unfold Supports at bad
  push Not at bad
  obtain ⟨i,j,hij,v,h⟩ := bad
  let cell : G.Move → Prop := fun a => ∃ t, channel C φ i j t = channel C φ i j v ∧ t none = a
  let label := fun a => if cell a then a else v none
  have inside (a) : cell (label a) := by
    unfold label; split
    · assumption
    · exact ⟨v,rfl,rfl⟩
  have misses (w : G.Plan) : ∃ a, ∀ t, channel D ψ i j t = channel D ψ i j w → t none ≠ label a := by
    obtain ⟨t,he,k,hk,ht⟩ := h w
    change k = none at hk
    subst k
    refine ⟨t none,fun s hs => ?_⟩
    have eq : label (t none) = t none := if_pos (show cell (t none) from ⟨t,he,rfl⟩)
    rw [eq]
    exact fun e => ht s hs e e
  choose m hm using misses
  let win := fun y : G.Play => y j = label (y i)
  let u : Utility G := fun y l => if l = j then if win y then 1 else 0
    else if l = i ∧ ¬win y then 1 else 0
  let H := game G u
  let x : G.Play := Function.update (fun _ => v none) i (m v)
  have hx : ¬win x := by simpa [win,x,hij.symm] using hm v v rfl
  have hj : u x j = 0 := by simp [u,hx]
  have hi : u x i = 1 := by simp [u,hx,hij]
  have binary (y l) : u y l = 0 ∨ u y l = 1 := by unfold u; split_ifs <;> simp
  have cap (y l) (hl : l ≠ j) : u y l ≤ u x l := by
    by_cases e : l = i
    · subst l; rw [hi]; rcases binary y i with e|e <;> simp [e]
    simp [u,hl,e]
  refine ⟨u,x,binary,?_,?_,?_⟩
  · rintro y ⟨all,l,lt⟩
    by_cases he : l = j
    · subst l
      have h1 : u x i ≤ u y i := all i
      have h2 : u x j < u y j := lt
      by_cases e : win y
      · simp [hi,u,hij,e] at h1
      · simp [u,e,hx] at h2
    exact (cap y l he).not_gt lt
  · intro S hn
    let rep := fun a : G.Move => if h' : ∃ t, channel D ψ i j t = a then h'.choose else v
    let d : Rule G := fun _ r => m (rep (r j))
    refine ⟨d,fun z => ⟨?_,?_⟩⟩
    · intro _ gain
      have sub (l) (hl : l ∈ S) : l = j := by
        by_contra ne; exact (cap _ l ne).not_gt (gain l hl)
      obtain ⟨l,hl⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have mem : j ∈ S := sub l hl ▸ hl
      have out : i ∉ S := fun hi' => hij (sub i hi')
      let y := normal (reply D ψ S d z)
      have ne : ¬win y := by
        let a := channel D ψ i j (z j)
        have ha : ∃ t, channel D ψ i j t = a := ⟨z j,rfl⟩
        have e : channel D ψ i j (z j) = channel D ψ i j (rep a) := by
          simp only [rep,dif_pos ha]; exact ha.choose_spec.symm
        have ev : view D ψ S i z j = a := by simp [view,mask,mem,a,channel]
        simpa only [win,y,normal,reply,splice,if_pos mem,if_neg out,d,ev] using hm (rep a) (z j) e
      have lt : u x j < u y j := gain j mem
      simp [u,hx,ne] at lt
    · rintro _ l _ r ⟨_,h₁,h₂,_⟩
      have chain (a b c : G.Play) (ab : u a l < u b l) (bc : u b l < u c l) : False := by
        have := binary a l; have := binary b l; have := binary c l; omega
      exact chain _ _ _ h₂ h₁
  · intro ok
    obtain ⟨d,hd⟩ := ok {j} (Finset.singleton_ne_empty _)
    let a := d i (view C φ {j} i (fun _ => v))
    obtain ⟨t,he,ht⟩ := inside a
    let z : G.Book := fun _ => t
    have eq := single C φ i j z (fun _ => v) he
    have won : win (normal (reply C φ {j} d z)) := by
      simp [win,normal,reply,splice,hij,eq]; exact ht
    apply (hd z).1 trivial
    intro l hl; obtain rfl := Finset.mem_singleton.mp hl
    change u x l < u (normal (reply C φ {l} d z)) l
    simp [u,hx,won]

abbrev deterrence (G : EmbeddedGame N) := localTest G (fun _ => True) (fun _ => False)

theorem ordinary_comparison (C : Fin N → ℕ) (φ : Field G) (D : Fin N → ℕ) (ψ : Field G)
    (O U : ReflectiveOracle) :
    (∀ (u : Utility G) (x : G.Play), let H := game G u
      Efficient H x → (∃ p, Implements D (G := H) ψ (deterrence H) x p O) →
        ∃ p, Implements C (G := H) φ (deterrence H) x p U) ↔ Supports C φ D ψ (plain G) := by
  simp only [implementation_iff]
  constructor
  · intro h; by_contra bad
    obtain ⟨u,x,_,eff,yes,no⟩ := ordinary_witness bad
    apply no (h u x eff ?_)
    intro S hn
    obtain ⟨d,hd⟩ := yes S hn
    exact ⟨d,fun z => ⟨(hd z).1,False.elim⟩⟩
  · intro h u x _ ok
    exact Supports.transfer (G := game G u) (T := plain _) h _ (fun _ => False)
      (fun _ => rfl) (fun _ => False.elim) ok

open Examples
private def first : Fin 2 → ℕ := fun i => if i = 0 then 1 else 0
private def alarm : Field fork := fun _ v => if v none = 2 ∧ v (some (0,0)) = 0 then 1 else 0

/-- Three distinct orders. Dummy refines silence strictly but is worthless.
An alarm has a full ordinary-support cell but rescues the joint target. -/
theorem strict_orders (O : ReflectiveOracle) :
    ¬Refines first (G := fork) (fun _ _ => 0) first (dummy fork) ∧
    Supports first (G := fork) (fun _ _ => 0) first alarm (plain fork) ∧
    (∃ p, Implements first alarm (joint fork) middle p O) ∧
    ¬∃ p, Implements first (G := fork) (fun _ _ => 0) (joint fork) middle p O := by
  refine ⟨fun h => ?_,?_,(fork_information ..).mpr ⟨by decide,?_⟩,fun h => ?_⟩
  · have he := h 0 1 (by decide) (fun _ => 0) (fun _ => 1) rfl
    exact (by decide : (0 : fork.Move) ≠ 1) he
  · intro i j _ _
    refine ⟨fun _ => 0,fun v _ k hk => ?_⟩
    change k = none at hk; subst k
    refine ⟨fun t => if t = none then v none else 1,?_,rfl,rfl⟩
    simp [channel,alarm,show fork.width = 2 from rfl]
  · intro v w hv hw; simp [alarm,hv,hw.1,hw.2,show fork.width = 2 from rfl]
  · exact ((fork_information ..).mp h).2 (fun _ => 1) (post 0) rfl ⟨rfl,rfl⟩ rfl

end MultiAgent.Inspection

/-! A binding reply can be strictly more valuable than the entire ordinary
move. Two issuers with incomparable thresholds and one common refusal. -/
namespace MultiAgent.Crossing
open Machine Inspection Solver

private def values (a b l : Fin 4) : ℤ × ℤ × ℤ := match a.val,b.val,l.val with
  | 0,0,0 | 0,1,1 => (5,5,2)
  | 0,0,2 => (4,2,4)
  | 0,1,2 => (2,4,4)
  | 1,0,2 => (3,1,0)
  | 2,0,2 => (1,3,0)
  | 0,2,2 | 0,2,3 => (6,6,0)
  | _,_,_ => (5,5,5)

def cross : EmbeddedGame 3 := ⟨3,fun y i =>
  let p := values (y 0) (y 1) (y 2)
  if i = 0 then p.1 else if i = 1 then p.2.1 else p.2.2⟩
def x : cross.Play := fun _ => 3
def ab : Group 3 := {0,1}
def bell : Field cross := fun _ v => if v (some (2,2)) = 1 then 1 else 0
def schedule : Fin 3 → ℕ := fun i => if i = 0 then 0 else 1

theorem efficient : Efficient cross x := by decide

private theorem answer (z : cross.Book) (d : cross.Play)
    (hd : d 2 = bell 0 (z 0)) : joint cross x ab (splice ab z d) := by
  have block : ∀ y : cross.Play, y 2 = 0 ∨ y 2 = 1 → Blocked cross x ab y := by decide
  have risk : ∀ y : cross.Play, (y 2 = 0 ∨ y 2 = 1) → cross.u y 2 < cross.u x 2 →
      ∀ r : cross.Move, ∀ c : cross.Play, (r = 2 → y 2 = if c 0 = 1 then 1 else 0) →
      ¬Exposed cross x ab y 2 r c := by decide
  let y := normal (splice ab z d)
  have e : y 2 = bell 0 (z 0) := hd
  have bits : y 2 = 0 ∨ y 2 = 1 := by rw [e]; unfold bell; split <;> simp
  refine ⟨fun _ => block y bits,fun _ i hi r => ?_⟩
  have h : i = 2 := by simp [ab] at hi; omega
  subst i
  intro ex; exact risk y bits ex.1 r _ (fun h => by subst r; exact e) ex

private theorem yes : Feasible schedule bell (joint cross) x := by
  intro S hn
  by_cases e : S = ab
  · subst S; exact ⟨fun _ v => v 0,fun z => answer z _ rfl⟩
  · refine ⟨fun _ _ => 3, fun z => ?_⟩
    have ok : ∀ T : Group 3, T ≠ ∅ → T ≠ ab → ∀ a : cross.Play,
        Blocked cross x T (fill cross T a x) ∧ (∀ i, i ∉ T →
          cross.u (fill cross T a x) i = cross.u x i) := by decide
    obtain ⟨h,p⟩ := ok S hn e (normal z)
    exact ⟨fun _ => h,fun _ i hi _ ex => (p i hi).not_lt ex.1⟩

private def menu (b c : cross.Move) : cross.Book := fun j k =>
  if j = 0 then (if k = some (2,2) then c else 0) else if k = none then b else 0

/-- Every successful field must distinguish the two replies even at the
same ordinary entry. The hidden issuer chooses the applicable threshold. -/
theorem required (φ : Field cross) (h : Feasible schedule φ (joint cross) x) :
    φ 0 (menu 0 1 0) ≠ φ 0 (menu 1 2 0) := by
  intro eq
  obtain ⟨d,hd⟩ := h ab (by decide)
  let y (b c) := normal (reply schedule φ ab d (menu b c))
  let a := y 0 1 2
  have common (b c) (e : φ 0 (menu b c 0) = φ 0 (menu 0 1 0)) : y b c 2 = a := by
    suffices view schedule φ ab 2 (menu b c) = view schedule φ ab 2 (menu 0 1) from congrArg (d 2) this
    funext j
    have hj : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rcases hj with rfl|rfl|rfl <;> simp [view,mask,schedule,ab,e]
  have force (b c) (he : φ 0 (menu b c 0) = φ 0 (menu 0 1 0)) :
      Blocked cross x ab (fun i => if i = 0 then 0 else if i = 1 then b else a) ∧
      ¬Exposed cross x ab (fun i => if i = 0 then 0 else if i = 1 then b else a) 2 2
        (fun j => if j = 0 then c else 0) := by
    have same : (fun i : Fin 3 => if i = 0 then (0 : cross.Move) else if i = 1 then b else a) = y b c := by
      funext i; have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl|rfl|rfl
      · rfl
      · rfl
      · exact (common b c he).symm
    rw [same]
    refine ⟨(hd (menu b c)).1 trivial,mt (exposed_congr ?_).mp ((hd (menu b c)).2 trivial 2 (by decide) 2)⟩
    intro j hj; simp [splice,hj,menu]
  have clash : ∀ l : cross.Move,
      let Y := fun (b : cross.Move) (i : Fin 3) => if i = 0 then (0 : cross.Move) else if i = 1 then b else l
      let C := fun (c : cross.Move) (j : Fin 3) => if j = 0 then c else 0
      Blocked cross x ab (Y 2) → ¬Exposed cross x ab (Y 0) 2 2 (C 1) →
        ¬Exposed cross x ab (Y 1) 2 2 (C 2) → False := by decide
  exact clash a (force 2 1 rfl).1 (force 0 1 rfl).2 (force 1 2 eq.symm).2

theorem reversal (O : ReflectiveOracle) :
    (∃ p, Implements schedule bell (joint cross) x p O) ∧
    ¬∃ p, Implements schedule ordinary (joint cross) x p O := by
  rw [implementation_iff, implementation_iff]
  exact ⟨yes,fun h => required ordinary h rfl⟩

end MultiAgent.Crossing

namespace MultiAgent.Inspection
open Machine
variable {N : ℕ} {G : EmbeddedGame N}

/-- Once the entire ordinary challenge is public, minimize *one* issuer's
payoff over blocking responses. A free refusal witnessing exposure would
itself still block and would lower this payoff. -/
theorem purge (S : Group N) (hn : S ≠ ∅) (x a : G.Play)
    (h : ∃ b, Blocked G x S (fill G S a b)) :
    ∃ b, Blocked G x S (fill G S a b) ∧ Safe G x S (fill G S a b) := by
  classical
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  let B := Finset.univ.filter fun b => Blocked G x S (fill G S a b)
  have mem (b) : b ∈ B ↔ Blocked G x S (fill G S a b) := by simp [B]
  obtain ⟨b,hb⟩ := h
  obtain ⟨d,hd,best⟩ := Finset.exists_min_image B (fun b => G.u (fill G S a b) j)
    ⟨b,(mem _).mpr hb⟩
  refine ⟨d,(mem _).mp hd,?_⟩
  intro i hi r c he
  let y := fill G S a d
  let v := Function.update y i r
  have e : fill G S a v = v := by
    funext k; by_cases hk : k ∈ S
    · have ne : k ≠ i := fun e => hi (e ▸ hk)
      simp [fill,v,ne,y,hk]
    · simp [fill,hk]
  have hv : v ∈ B := by
    rw [mem,e]; intro gain
    exact (mem _).mp hd fun l hl => (gain l hl).trans (he.2.2.2 l hl).1
  have low := best v hv
  rw [e] at low; exact low.not_gt (he.2.2.2 j hj).1

/-- The three-role reversal is minimal. With two roles and unchanged
settlement order, the ordinary field dominates every plan field. -/
theorem two_roles {H : EmbeddedGame 2} (C : Fin 2 → ℕ) (φ : Field H) (x : H.Play)
    (h : Feasible C φ (joint H) x) : Feasible C ordinary (joint H) x := by
  classical
  intro S hn
  obtain ⟨d,hd⟩ := h S hn
  by_cases blind : ∀ i, i ∉ S → ∀ j ∈ S, ¬ C j < C i
  · refine ⟨fun i _ => d i (fun _ => 0),fun z => ?_⟩
    have e : splice S z (fun i => d i (fun _ => 0)) = reply C φ S d z := by
      funext i k
      by_cases hi : i ∈ S
      · simp [reply,splice,hi]
      have eq : view C φ S i z = fun _ => 0 := by
        funext j; by_cases hj : j ∈ S <;> simp [view,mask,hj,blind i hi]
      simp [reply,eq,splice,hi]
    rw [e]; exact hd z
  push Not at blind
  obtain ⟨i,hi,j,hj,lt⟩ := blind
  have ne : i ≠ j := by rintro rfl; exact lt_irrefl _ lt
  have ex (a : H.Play) : ∃ b, Blocked H x S (fill H S a b) ∧ Safe H x S (fill H S a b) := by
    apply purge S hn x a
    exact ⟨_,(hd (fun j _ => a j)).1 trivial⟩
  choose b hb using ex
  refine ⟨fun l v => b v l,fun z => ?_⟩
  let a := view C (ordinary (G := H)) S i z
  have e : normal (reply C ordinary S (fun l v => b v l) z) = fill H S a (b a) := by
    funext l
    have cases : l = i ∨ l = j := by omega
    rcases cases with rfl|rfl
    · simp [normal,reply,splice,fill,hi,a]
    · simp [normal,reply,splice,fill,hj,a,view,mask,ordinary,lt]
  change joint H x S (reply C ordinary S (fun l v => b v l) z)
  unfold joint localTest; rw [e]
  exact ⟨fun _ => (hb a).1,fun _ l hl r => (hb a).2 l hl r _⟩

end MultiAgent.Inspection
