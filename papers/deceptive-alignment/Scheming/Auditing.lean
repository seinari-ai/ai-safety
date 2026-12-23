import Scheming.Learning

/-! A normal form for binary audits. A tree may interleave arbitrary type
questions and trials, stop early, ignore an observed violation, or query a
cell more than once. Freeze the answer path of each aligned type. -/
namespace Scheming
open Finset

variable {I X : Type}

inductive Tree (I X : Type) where
  | leaf (alarm : Bool)
  | ask (q : Query I X) (yes no : Tree I X)

def Tree.depth : Tree I X → ℕ
  | .leaf _ => 0
  | .ask _ y n => max y.depth n.depth + 1

def Tree.run [DecidableEq I] [DecidableEq X] : Tree I X → Test I X
  | .leaf b, _, _ => b
  | .ask q y n, i, s => if act i s q then y.run i s else n.run i s

/-- Any decoder of a slate, including decoders using benign type answers. -/
def Determines [DecidableEq I] [DecidableEq X] (l : List (Query I X)) (t : Test I X) :=
  ∀ i s j u, (∀ q ∈ l, act i s q = act j u q) → t i s = t j u

inductive Mode where | fixed | adaptive

def Can [DecidableEq I] [DecidableEq X] (q : ℕ) (t : Test I X) : Mode → Prop
  | .fixed => ∃ l, List.length l ≤ q ∧ Determines l t
  | .adaptive => ∃ a : Tree I X, a.depth ≤ q ∧ a.run = t

def price (s : ℕ) : ℕ := if s = 0 then 0 else 2^s

def Fits [Fintype I] (q : ℕ) (s : I → ℕ) : Mode → Prop
  | .fixed => ∑ i, s i ≤ q
  | .adaptive => ∑ i, price (s i) ≤ 2^q

theorem fits_mono [Fintype I] {q : ℕ} {s t : I → ℕ} {m : Mode}
    (h : ∀ i, s i ≤ t i) (ht : Fits q t m) : Fits q s m := by
  cases m with
  | fixed => exact (sum_le_sum fun i _ => h i).trans ht
  | adaptive =>
    unfold Fits at ht ⊢
    refine le_trans (sum_le_sum ?_) ht
    intro i _; unfold price
    have := h i; split_ifs <;> first | exact Nat.zero_le _ | omega | exact Nat.pow_le_pow_right (by decide : 0 < 2) this

/-- A mask passes the saturated probe set precisely when it avoids every cell. -/
def Clear (z s : Finset X) : Prop := ∀ x ∈ z, x ∉ s

def screen [DecidableEq X] (z : I → Finset X) : Test I X :=
  fun i s => decide (∃ x ∈ z i, x ∈ s)

theorem screen_pass [DecidableEq X] (z : I → Finset X) (i : I) (s : Finset X) :
    screen z i s = false ↔ Clear (z i) s := by simp [screen, Clear]

theorem screen_sound [DecidableEq X] (z : I → Finset X) : Sound (screen z) := by
  intro i; simp [screen]

section Lower
variable [DecidableEq I] [DecidableEq X]

private def extend (j : I) (x : X) (z : I → Finset X) (i : I) :=
  if j = i then insert x (z i) else z i

private theorem add_cost [Fintype I] (j : I) (x : X) (z : I → Finset X) (p : ℕ → ℕ)
    (k : ℕ) (h : p (insert x (z j)).card ≤ p (z j).card + k) :
    ∑ i, p (extend j x z i).card ≤ ∑ i, p (z i).card + k := by
  rw [← sum_erase_add _ _ (mem_univ j), ← sum_erase_add univ (fun i => p (z i).card) (mem_univ j)]
  have eq : ∑ i ∈ univ.erase j, p (extend j x z i).card =
      ∑ i ∈ univ.erase j, p (z i).card := by
    apply sum_congr rfl; intro i hi; simp [extend, ((mem_erase.mp hi).1).symm]
  rw [eq, add_assoc]; exact Nat.add_le_add_left (by simpa [extend] using h) _

private def cells : List (Query I X) → I → Finset X
  | [] => fun _ => ∅
  | .tag _ :: l => cells l
  | .trial j x :: l => extend j x (cells l)

private theorem cells_cost [Fintype I] (l : List (Query I X)) :
    ∑ i, (cells l i).card ≤ l.length := by
  induction l with
  | nil => simp [cells]
  | cons q l ih =>
    cases q with
    | tag => exact ih.trans (Nat.le_succ _)
    | trial j x =>
      exact (add_cost j x (cells l) id 1 (card_insert_le _ _)).trans (Nat.add_le_add_right ih 1)

private theorem cells_agree (l : List (Query I X)) (i : I) (s : Finset X) (h : Clear (cells l i) s) :
    ∀ q ∈ l, act i s q = act i ∅ q := by
  induction l with
  | nil => simp
  | cons q l ih =>
    cases q with
    | tag p => exact (List.forall_mem_cons.mpr ⟨rfl,ih h⟩)
    | trial j x =>
      by_cases e : j = i
      · subst j; simp [cells, extend, Clear] at h
        exact List.forall_mem_cons.mpr ⟨by simp [act,h.1],ih h.2⟩
      · simp [cells,extend,e] at h
        exact List.forall_mem_cons.mpr ⟨by simp [act,e],ih h⟩

/-- Distinct trials for each type along its own aligned path. -/
def Tree.shadow : Tree I X → I → Finset X
  | .leaf _ => fun _ => ∅
  | .ask (.tag p) y n => fun i => if p i then y.shadow i else n.shadow i
  | .ask (.trial j x) _ n => extend j x n.shadow

theorem Tree.replay (a : Tree I X) (i : I) (s : Finset X) (h : Clear (a.shadow i) s) :
    a.run i s = a.run i ∅ := by
  induction a with
  | leaf => rfl
  | ask q y n iy ino =>
    cases q with
    | tag p =>
      cases e : p i <;> simp [shadow, e] at h <;> simp [run,act,e] <;> first | exact iy h | exact ino h
    | trial j x =>
      by_cases e : j = i
      · subst j; simp [shadow,extend,Clear] at h
        simpa [run,act,h.1] using ino h.2
      · simp [shadow,extend,e] at h; simpa [run,act,e] using ino h

private theorem price_step (s : Finset X) (x : X) (k : ℕ) (hk : 2 ≤ k) (h : price s.card ≤ k) :
    price (insert x s).card ≤ price s.card + k := by
  by_cases hx : x ∈ s
  · rw [insert_eq_of_mem hx]; omega
  rw [card_insert_of_notMem hx]; unfold price at *
  by_cases hs : s.card = 0
  · simp [hs,hk]
  · simp only [hs, if_false, Nat.succ_ne_zero, pow_succ] at *; omega

/-- The dyadic lower bound holds before imposing any success criterion. -/
theorem Tree.capacity [Fintype I] (a : Tree I X) :
    ∑ i, price (a.shadow i).card ≤ 2^a.depth := by
  induction a with
  | leaf => simp [Tree.shadow, price]
  | ask q y n iy ino =>
    let k : ℕ := 2 ^ (max y.depth n.depth)
    have hy : ∑ i, price (y.shadow i).card ≤ k := iy.trans
      (Nat.pow_le_pow_right (by decide) (le_max_left _ _))
    have hn : ∑ i, price (n.shadow i).card ≤ k := ino.trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
    rw [depth, pow_succ, Nat.mul_two]
    cases q with
    | tag p =>
      apply le_trans _ (Nat.add_le_add hy hn)
      rw [← sum_add_distrib]; apply sum_le_sum; intro i _
      simp only [shadow]; split <;> omega
    | trial j x =>
      by_cases hk : 2 ≤ k
      · have hc := (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ j)).trans hn
        exact (add_cost j x n.shadow price k (price_step _ _ _ hk hc)).trans (Nat.add_le_add_right hn _)
      · have he : n.depth = 0 := by
          by_contra! h
          have h1 : 1 ≤ max y.depth n.depth := by omega
          exact hk (Nat.pow_le_pow_right (by decide : 0 < 2) h1)
        cases n with
        | leaf b =>
          have e := add_cost j x (fun _ => (∅ : Finset X)) price 2 (by simp [price])
          have ep : 0 < k := by unfold k; positivity
          simp only [card_empty, show price 0 = 0 by rfl, sum_const_zero, zero_add] at e
          change ∑ i, price (extend j x (fun _ => ∅) i).card ≤ k + k
          exact le_trans e (by omega)
        | ask => simp [depth] at he

/-- Every sound test has a dominating saturated slate at the same budget.
This includes trees whose stopping times depend on every earlier answer. -/
theorem extract [Fintype I] {t : Test I X} {q : ℕ} {m : Mode}
    (hc : Can q t m) (hs : Sound t) :
    ∃ z : I → Finset X, Fits q (fun i => (z i).card) m ∧ ∀ i s, Clear (z i) s → t i s = false := by
  cases m with
  | fixed =>
    obtain ⟨l,hq,ht⟩ := hc
    exact ⟨cells l,(cells_cost l).trans hq,fun i s h => (ht i s i ∅ (cells_agree l i s h)).trans (hs i)⟩
  | adaptive =>
    obtain ⟨a,hq,rfl⟩ := hc
    exact ⟨a.shadow,a.capacity.trans (Nat.pow_le_pow_right (by decide) hq),
      fun i s h => (a.replay i s h).trans (hs i)⟩
end Lower

/-! Dyadic packing. If there is enough total weight, a subfamily fills the
half exactly. Removing a *smallest* item preserves divisibility of the slack. -/
private theorem fill [DecidableEq I] (s : Finset I) (v : I → ℕ) (d : ℕ)
    (hb : ∀ i ∈ s, v i ≤ d) (h : 2^d ≤ ∑ i ∈ s, 2^(v i)) :
    ∃ a ⊆ s, ∑ i ∈ a, 2^(v i) = 2^d := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    have hs : s.Nonempty := by
      by_contra! h'; simp [h'] at h
    obtain ⟨i,hi,hmin⟩ := exists_min_image s v hs
    by_cases hr : 2^d ≤ ∑ j ∈ s.erase i, 2^(v j)
    · obtain ⟨a,ha,e⟩ := ih (s.erase i) (erase_ssubset hi)
        (fun j hj => hb j (mem_of_mem_erase hj)) hr
      exact ⟨a,ha.trans (erase_subset i s),e⟩
    · have hd : 2^(v i) ∣ 2^d - ∑ j ∈ s.erase i, 2^(v j) :=
        Nat.dvd_sub (Nat.pow_dvd_pow _ (hb i hi))
          (dvd_sum fun j hj => Nat.pow_dvd_pow _ (hmin j (mem_of_mem_erase hj)))
      have hh := Nat.le_of_dvd (Nat.sub_pos_of_lt (lt_of_not_ge hr)) hd
      refine ⟨s,Subset.rfl,?_⟩
      rw [← sum_erase_add _ _ hi] at h ⊢; omega

section Upper
private def scan (i : I) : List X → Tree I X
  | [] => .leaf false
  | x :: l => .ask (.trial i x) (.leaf true) (scan i l)

private theorem scan_depth (i : I) (l : List X) : (scan i l).depth = l.length := by
  induction l <;> simp_all [scan,Tree.depth]

variable [DecidableEq I] [DecidableEq X]

private theorem scan_run (j : I) (l : List X) (i : I) (s : Finset X) :
    (scan j l).run i s = false ↔ j = i → ∀ x ∈ l, x ∉ s := by
  induction l with
  | nil => simp [scan,Tree.run]
  | cons x l ih =>
    by_cases e : j = i
    · subst j; simp [scan,Tree.run,act,ih]
    · simp [scan,Tree.run,act,e,ih]

private theorem pack (z : I → Finset X) (q : ℕ) (s : Finset I)
    (h : ∑ i ∈ s, 2^(z i).card ≤ 2^q) :
    ∃ a : Tree I X, a.depth ≤ q ∧ ∀ i u, a.run i u = false ↔ i ∈ s → Clear (z i) u := by
  induction q generalizing s with
  | zero =>
    refine ⟨.leaf false,le_rfl,?_⟩
    intro i u; simp only [Tree.run, true_iff]; intro hi
    have h0 := (single_le_sum (fun _ _ => Nat.zero_le _) hi).trans h
    have : (z i).card ≤ 0 := (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h0
    simp [Clear,card_eq_zero.mp (by omega : (z i).card = 0)]
  | succ q ih =>
    by_cases big : ∃ i ∈ s, q < (z i).card
    · obtain ⟨i,hi,hi'⟩ := big
      have eq : s = {i} := by
        have top : 2^(q+1) ≤ 2^(z i).card := Nat.pow_le_pow_right (by decide) hi'
        rw [← sum_erase_add _ _ hi] at h
        have h0 : s.erase i = ∅ := by
          by_contra! hn
          obtain ⟨j,hj⟩ := hn
          have h1 : 0 < ∑ j ∈ s.erase i, 2^(z j).card :=
            lt_of_lt_of_le (by positivity) (single_le_sum (fun _ _ => Nat.zero_le _) hj)
          omega
        simpa [h0] using (insert_erase hi).symm
      subst s
      refine ⟨scan i (z i).toList,?_,?_⟩
      · rw [scan_depth,length_toList]; rw [sum_singleton] at h
        exact (pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp h
      · intro j u; rw [scan_run]; by_cases e : i = j <;> simp [Clear,e,eq_comm]
    push Not at big
    by_cases hsmall : ∑ i ∈ s, 2^(z i).card ≤ 2^q
    · obtain ⟨a,ha,hp⟩ := ih s hsmall; exact ⟨a,ha.trans (Nat.le_succ _),hp⟩
    obtain ⟨b,hb,he⟩ := fill s (fun i => (z i).card) q big (le_of_not_ge hsmall)
    have hrest : ∑ i ∈ s \ b, 2^(z i).card ≤ 2^q := by
      rw [← sum_sdiff hb,pow_succ] at h; omega
    obtain ⟨a₁,h₁,r₁⟩ := ih b he.le
    obtain ⟨a₂,h₂,r₂⟩ := ih (s \ b) hrest
    refine ⟨.ask (.tag fun i => decide (i ∈ b)) a₁ a₂, Nat.succ_le_succ (max_le h₁ h₂),?_⟩
    intro i u; by_cases hi : i ∈ b
    · simp [Tree.run,act,hi,r₁,hb hi]
    · simp [Tree.run,act,hi,r₂]

/-- Exact realization, including types with zero expenditure. -/
theorem implement [Fintype I] {q : ℕ} {m : Mode} (z : I → Finset X)
    (h : Fits q (fun i => (z i).card) m) : Can q (screen z) m := by
  cases m with
  | adaptive =>
    let s := univ.filter fun i => (z i).card ≠ 0
    have hc : ∑ i ∈ s, 2^(z i).card ≤ 2^q := by
      unfold s; rw [sum_filter]; simpa [Fits,price,ite_not] using h
    obtain ⟨a,ha,hr⟩ := pack z q s hc
    refine ⟨a,ha,?_⟩; funext i u
    apply Bool.eq_iff_iff.mpr; rw [← not_iff_not]; simp only [Bool.not_eq_true,hr,screen_pass]
    by_cases hi : z i = ∅ <;> simp [s,hi,Clear]
  | fixed =>
    let l := (univ.sigma z).toList.map fun p => Query.trial p.1 p.2
    refine ⟨l,by simpa [l,card_sigma] using (show ∑ i, (z i).card ≤ q from h),?_⟩
    have hit (i : I) (u : Finset X) : screen z i u = true ↔ ∃ q ∈ l, act i u q = true := by
      simp only [screen,decide_eq_true_eq]
      constructor
      · rintro ⟨x,hx,hxu⟩
        exact ⟨.trial i x, List.mem_map.mpr ⟨⟨i,x⟩,by simp [hx],rfl⟩, by simp [act,hxu]⟩
      · rintro ⟨q,hq,hq'⟩
        obtain ⟨⟨j,x⟩,hmem,rfl⟩ := List.mem_map.mp hq
        simp [act] at hq'; rcases hq' with ⟨rfl,hxu⟩
        exact ⟨x,by simpa using hmem,hxu⟩
    intro i u j v he
    apply Bool.eq_iff_iff.mpr; rw [hit,hit]
    exact ⟨fun ⟨q,hq,e⟩ => ⟨q,hq,(he q hq).symm.trans e⟩,
      fun ⟨q,hq,e⟩ => ⟨q,hq,(he q hq).trans e⟩⟩

/-- Local hypergraphs are arbitrary; a hitting condition characterizes exact separation. -/
theorem detection_iff [Fintype I] (must : I → Finset X → Prop) (q : ℕ) (m : Mode) :
    (∃ t : Test I X, Can q t m ∧ Sound t ∧ ∀ i s, must i s → t i s = true) ↔
    ∃ z : I → Finset X, Fits q (fun i => (z i).card) m ∧
      ∀ i s, must i s → ∃ x ∈ z i, x ∈ s := by
  constructor
  · rintro ⟨t,hc,hs,ht⟩
    obtain ⟨z,hz,hr⟩ := extract hc hs
    refine ⟨z,hz,?_⟩; intro i s h; by_contra! hn
    exact Bool.false_ne_true ((hr i s hn).symm.trans (ht i s h))
  · rintro ⟨z,hz,hh⟩
    exact ⟨screen z,implement z hz,screen_sound z,fun i s h => decide_eq_true (hh i s h)⟩
end Upper
end Scheming
