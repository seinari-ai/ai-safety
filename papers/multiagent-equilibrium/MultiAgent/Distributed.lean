import MultiAgent.Boundary
import Mathlib.Algebra.Group.Fin.Basic

/-! Two issuers, two responders, q live labels and one abstention.
Every field is derived from a binding plan. -/
namespace MultiAgent.Checksum
open Machine Inspection
abbrev Label (n : ℕ) := Fin (n+2)
abbrev Act (n : ℕ) := Fin (n+2+1)
variable {n : ℕ}

def read (a : Act n) : Label n := Fin.cases 0 id a
@[simp] theorem read_live (a : Label n) : read a.succ = a := by simp [read]
def right (a b : Act n) := (read a + read b).succ

def prize (a b l r : Act n) : ℤ :=
  if (l ≠ 0 ∧ l ≠ a) ∨ (r ≠ 0 ∧ r ≠ right a b) then 3 else
    (if l = 0 then 1 else 0) + (if r = 0 then 1 else 0)

def pay (y : Fin 4 → Act n) (i : Fin 4) : ℤ :=
  if y 0 = 0 ∧ y 1 = 0 then
    if y 2 ≠ 0 ∧ y 3 = 0 then (if i = 3 then 3 else if i = 2 then 2 else 1) else 2
  else if y 0 = 0 ∨ y 1 = 0 then -1
  else if i = 0 ∨ i = 1 then prize (y 0) (y 1) (y 2) (y 3)
  else if y i = 0 then 0 else 1

def arena (n : ℕ) : EmbeddedGame 4 := ⟨n+2,pay⟩
def goal (n : ℕ) : Fin 4 → Act n := fun i => if i = 0 ∨ i = 1 then 0 else Fin.succ 0
def pair : Group 4 := {0,1}

@[simp] theorem target (i) : (arena n).u (goal n) i = 2 := by
  change pay (goal n) i = 2; simp [pay,goal]

theorem efficient (n) : Efficient (arena n) (goal n) := by
  rintro y ⟨all,j,hj⟩
  have h := all 2
  have h0 := all 0; rw [target] at h0; change 2 ≤ pay y 0 at h0
  rw [target] at h hj
  change 2 ≤ pay y 2 at h
  change 2 < pay y j at hj
  unfold pay at h hj h0
  split_ifs at h hj h0 <;> omega

private theorem four (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega

private theorem safe (S : Group 4) (y : Fin 4 → Act n)
    (ha : y 0 ≠ 0 → 0 ∈ S) (hb : y 1 ≠ 0 → 1 ∈ S)
    (lit : y 0 ≠ 0 → y 1 ≠ 0 → ∀ i, i ∉ S → y i ≠ 0) :
    Safe (arena n) (goal n) S y := by
  intro i hi a c h
  obtain ⟨lt,up,down,_⟩ := h
  rw [target] at lt
  change pay y i < 2 at lt
  change pay y i < pay (Function.update (β := fun _ => Act n) y i a) i at up
  change pay _ i < pay y i at down
  by_cases both : y 0 = 0 ∧ y 1 = 0
  · have hl : y 2 ≠ 0 ∧ y 3 = 0 := by by_contra he; simp [pay,both,he] at lt
    rcases four i with rfl|rfl|rfl|rfl <;>
      simp [Function.update,pay,both.1,both.2,hl.1,hl.2] at up lt
    all_goals split_ifs at up <;> omega
  by_cases one : y 0 = 0 ∨ y 1 = 0
  · have low (v : Fin 4 → Act n) : -1 ≤ pay v i := by
      unfold pay prize; split_ifs <;> decide
    have e : pay y i = -1 := by simp [pay,both,one]
    rw [e] at down
    exact (low _).not_gt down
  push Not at one
  have e0 : 0 ≠ i := fun he => hi (he ▸ ha one.1)
  have e1 : 1 ≠ i := fun he => hi (he ▸ hb one.2)
  simp [Function.update,pay,one.1,one.2,e0,e1,e0.symm,e1.symm,lit one.1 one.2 i hi] at up
  have h (x : Act n) : (if x = 0 then 0 else 1 : ℤ) ≤ 1 := by split <;> decide
  exact (h _).not_gt up

private theorem test (S : Group 4) (z : (arena n).Book) (b : Fin 4 → Act n)
    (hn : S ≠ ∅) (off : b 0 = 0 ∧ b 1 = 0)
    (dark : 3 ∈ S → 2 ∉ S → (0 ∉ S ∨ 1 ∉ S) → b 2 = 0)
    (lit : 0 ∈ S → 1 ∈ S → z 0 none ≠ 0 → z 1 none ≠ 0 → ∀ i, i ∉ S → b i ≠ 0)
    (ok : S = pair → z 0 none ≠ 0 → z 1 none ≠ 0 →
      b 2 = z 0 none ∧ b 3 = right (z 0 none) (z 1 none)) :
    joint (arena n) (goal n) S (splice S z b) := by
  let y : Fin 4 → Act n := normal (splice S z b)
  have link (i) (e : b i = 0) (h : y i ≠ 0) : i ∈ S ∧ z i none ≠ 0 := by
    by_cases hi : i ∈ S <;> simp [y,normal,splice,hi,e] at h ⊢; exact h
  constructor
  · intro _ gain
    have g (i) (hi : i ∈ S) : 2 < pay y i := by have hg := gain i hi; rw [target] at hg; exact hg
    by_cases both : y 0 = 0 ∧ y 1 = 0
    · have eq (i) (hi : i ∈ S) : i = 3 := by
        have := g i hi; simp only [pay,if_pos both] at this
        split_ifs at this <;> first | assumption | omega
      obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have m : 3 ∈ S := eq i hi ▸ hi
      have out : 2 ∉ S := fun h => (by decide : (2 : Fin 4) ≠ 3) (eq 2 h)
      have zero : y 2 = 0 := by
        simp [y,normal,splice,out,dark m out (.inl (fun h => (by decide : (0 : Fin 4) ≠ 3) (eq 0 h)))]
      have := g 3 m; simp [pay,both,zero] at this
    by_cases one : y 0 = 0 ∨ y 1 = 0
    · obtain ⟨i,hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have := g i hi; simp [pay,both,one] at this
    push Not at one
    obtain ⟨h0,a⟩ := link 0 off.1 one.1
    obtain ⟨h1,b'⟩ := link 1 off.2 one.2
    have eq : S = pair := by
      ext i; simp only [pair,Finset.mem_insert,Finset.mem_singleton]
      refine ⟨fun hi => ?_,fun h => h.elim (fun e => e.symm ▸ h0) (fun e => e.symm ▸ h1)⟩
      by_contra ne
      have := g i hi; simp only [pay,if_neg both,if_neg (not_or.mpr one),if_neg ne] at this
      split at this <;> omega
    obtain ⟨l,r⟩ := ok eq a b'
    subst S; have := g 0 h0
    have good (v : Fin 4 → Act n) (h : v 2 = v 0) (h' : v 3 = right (v 0) (v 1)) : pay v 0 ≤ 2 := by
      simp [pay,prize,h,h',right]; split_ifs <;> omega
    exact (good y (by simp [y,normal,splice,pair,l]; rfl) (by simp [y,normal,splice,pair,r])).not_gt this
  · intro _ i hi a
    refine safe S y (fun h => (link _ off.1 h).1) (fun h => (link _ off.2 h).1) ?_ i hi a _
    intro h k j hj
    obtain ⟨h0,a0⟩ := link 0 off.1 h
    obtain ⟨h1,a1⟩ := link 1 off.2 k
    simpa [y,normal,splice,hj] using lit h0 h1 a0 a1 j hj

def challenge (a b : Label n) : (arena n).Book := fun i k =>
  if k = none then (if i = 0 then a.succ else b.succ)
  else (if i = 0 then Fin.succ (0 : Label n) else 0)

private theorem forced (a b : Label n) (d : (arena n).Play)
    (ok : joint (arena n) (goal n) pair (splice pair (challenge a b) d)) :
    d 2 = a.succ ∧ d 3 = (a+b).succ := by
  let y : Fin 4 → Act n := normal (splice pair (challenge a b) d)
  have e0 : y 0 = a.succ := by simp [y,normal,splice,pair,challenge]
  have e1 : y 1 = b.succ := by simp [y,normal,splice,pair,challenge]
  have wrong : ¬((y 2 ≠ 0 ∧ y 2 ≠ a.succ) ∨ (y 3 ≠ 0 ∧ y 3 ≠ (a+b).succ)) := by
    intro h
    apply ok.1 trivial
    intro j hj; rw [target]
    change 2 < pay y j
    have he : j = 0 ∨ j = 1 := by simpa [pair] using hj
    simp [pay,e0,e1,he,prize,right,h]
  let c : Fin 4 → Act n := fun j => if j = 0 then Fin.succ 0 else 0
  have avoid (i : Fin 4) (hi : i ∉ pair) (r : Act n) : ¬Exposed (arena n) (goal n) pair y i r c := by
    apply mt _ (ok.2 trivial i hi r)
    apply (exposed_congr ?_).mp
    intro j hj
    simp [c,splice,hj,challenge]; split <;> rfl
  have left : y 2 = a.succ := by
    by_contra ne
    have abst : y 2 = 0 := by_contra fun h => wrong (.inl ⟨h,ne⟩)
    have good : ¬(y 3 ≠ 0 ∧ y 3 ≠ (a+b).succ) := fun h => wrong (.inr h)
    apply avoid 2 (by decide) a.succ
    unfold Exposed; dsimp only; rw [target]
    simp [arena,fill,Function.update,pair,c,pay,e0,e1,abst,prize,right,good]
    split_ifs <;> decide
  have last : y 3 = (a+b).succ := by
    by_contra ne
    have abst : y 3 = 0 := by_contra fun h => wrong (.inr ⟨h,ne⟩)
    apply avoid 3 (by decide) (a+b).succ
    unfold Exposed; dsimp only; rw [target]
    simp [arena,fill,Function.update,pair,c,pay,e0,e1,abst,left,prize,right]
  simp [y,normal,splice,pair] at left last; exact ⟨left,last⟩

variable (C : Fin 4 → ℕ) (φ : Field (arena n))

def code (i j : Fin 4) (a : Label n) := channel C φ i j (challenge a a j)

def Capacity : Prop := Function.Injective (code C φ 2 0) ∧
  Function.Injective (code C φ 3 0) ∧ Function.Injective (code C φ 3 1)

/-- On the challenge slice the two defenders compute the label and the sum.
Each of three channels must distinguish all q live labels. -/
theorem lower (h : ∃ d : Rule (arena n), ∀ z : (arena n).Book,
    joint (arena n) (goal n) pair (splice pair z fun i => d i (view C φ pair i z))) : Capacity C φ := by
  obtain ⟨d,hd⟩ := h
  have f (a b : Label n) := forced a b _ (hd (challenge a b))
  have same (i : Fin 4) (a b a' b' : Label n) (h0 : code C φ i 0 a = code C φ i 0 a')
      (h1 : code C φ i 1 b = code C φ i 1 b') :
      d i (view C φ pair i (challenge a b)) = d i (view C φ pair i (challenge a' b')) := by
    apply congrArg (d i); funext j
    have left (s t : Label n) : challenge s t 0 = challenge s s 0 := by funext k; simp [challenge]
    have last (s t : Label n) : challenge s t 1 = challenge t t 1 := by funext k; simp [challenge]
    rcases four j with rfl|rfl|rfl|rfl
    · simp only [view,mask,left]; simpa [code,channel,pair] using h0
    · dsimp only [view,mask]; rw [last a b, last a' b']; simpa [code,channel,pair] using h1
    · simp [view,mask,pair]
    · simp [view,mask,pair]
  refine ⟨fun a b e => ?_,fun a b e => ?_,fun a b e => ?_⟩
  · exact Fin.succ_injective _ ((f a 0).1.symm.trans ((same 2 a 0 b 0 e rfl).trans (f b 0).1))
  · exact add_right_cancel (Fin.succ_injective _ ((f a 0).2.symm.trans ((same 3 a 0 b 0 e rfl).trans (f b 0).2)))
  · exact add_left_cancel (Fin.succ_injective _ ((f 0 a).2.symm.trans ((same 3 0 a 0 b rfl e).trans (f 0 b).2)))

def Order (C : Fin 4 → ℕ) := C 0 < C 2 ∧ C 0 < C 3 ∧ C 1 < C 3

theorem order (h : Capacity C φ) : Order C := by
  have earlier (i j : Fin 4) (inj : Function.Injective (code C φ i j)) : C j < C i := by
    by_contra hn
    have e := inj (a₁ := 0) (a₂ := 1) (by simp [code,channel,hn])
    exact zero_ne_one e
  exact ⟨earlier _ _ h.1,earlier _ _ h.2.1,earlier _ _ h.2.2⟩

/-- A q-symbol broadcast, merging silence with a live value. -/
def broadcast (n : ℕ) : Field (arena n) := fun j v =>
  if j = 0 ∨ j = 1 then (read (v none)).succ else 0

theorem upper (n : ℕ) (ord : Order C) : Feasible C (broadcast n) (joint (arena n)) (goal n) := by
  intro S hn
  let d : Rule (arena n) := fun i v => if 0 ∈ S ∧ 1 ∈ S then
    if i = 2 then v 0 else if i = 3 then right (v 0) (v 1) else 0
    else 0
  refine ⟨d,fun z => test S z _ hn (by simp [d]; rfl) ?_ ?_ ?_⟩
  · intro _ _ miss; simp [d,not_and_or.mpr miss]; rfl
  · intro h0 h1 _ _ i hi
    rcases four i with rfl|rfl|rfl|rfl
    · contradiction
    · contradiction
    · simp [d,h0,h1,view,mask,broadcast,ord.1]
    · simp [d,h0,h1,right]
  · intro e ha _; subst S
    have live (a : Act n) (h : a ≠ 0) : (read a).succ = a := by
      obtain ⟨a,rfl⟩ := Fin.exists_succ_eq_of_ne_zero h; simp
    simp [d,pair,view,mask,ord.1,ord.2.1,ord.2.2,broadcast,right,live _ ha]; rfl

theorem sharp (n : ℕ) (O : ReflectiveOracle) :
    (∃ ψ : Field (arena n), ∃ p, Implements C ψ (joint (arena n)) (goal n) p O) ↔ Order C := by
  exact ⟨fun ⟨ψ,p,h⟩ => order C ψ (lower C ψ (Inspection.necessary C ψ h pair (by decide))),
    fun h => ⟨_,(implementation_iff _ _ _ _ O).mpr (upper C n h)⟩⟩

theorem detection {p : Codes (arena n)} {O : ReflectiveOracle}
    (h : Implements C (broadcast n) (joint (arena n)) (goal n) p O) : ¬BlindTo p O 3 := by
  intro blind
  have st := ((deadline_iff ..).mp ⟨efficient n,h⟩).2.2.1
  have le := hidden_deviation C (broadcast n) blind st (fun _ => 0) (by simp [broadcast])
  rw [show result C (broadcast n) p O = goal n from h.1, target] at le
  change pay (Function.update (goal n) 3 0) 3 ≤ 2 at le
  simp [pay,goal,Function.update] at le

/-- If B's deadline is at or after L's, the checksum forces R to settle
last, even if the incumbent attempts early commitment. Now *every* field
requires non-wire detection of R, even publication of R's whole move. -/
theorem last_mover (cut : C 2 ≤ C 1) {p : Codes (arena n)} {O : ReflectiveOracle}
    (h : Implements C φ (joint (arena n)) (goal n) p O) :
    C 1 < time C p 3 ∧ ¬BlindTo p O 3 := by
  let D := fun i => if i = 3 then time C p i else C i
  have ob := necessary_at C φ h pair (by decide) D
    (by intro j hj; simp [pair] at hj; rcases hj with rfl|rfl <;> simp [D])
    (by intro i _; unfold D; split; exact le_rfl; exact min_le_right ..)
  have eq := order D φ (lower D φ ob)
  have ht : C 1 < time C p 3 := by simpa [D] using eq.2.2
  have ht' : C 0 < time C p 3 := by simpa [D] using eq.2.1
  refine ⟨ht,fun blind => ?_⟩
  have st := ((deadline_iff ..).mp ⟨efficient n,h⟩).2.2.1
  have no : ¬∃ i, time C p 3 < time C p i := by
    rintro ⟨i,hi⟩
    have le : time C p i ≤ C i := min_le_right ..
    rcases four i with rfl|rfl|rfl|rfl <;> omega
  have le := hidden_deviation C φ blind st (fun _ => 0) (fun he => (no he).elim)
  rw [show result C φ p O = goal n from h.1, target] at le
  change pay (Function.update (goal n) 3 0) 3 ≤ 2 at le
  simp [pay,goal,Function.update] at le

/-- Each objective in isolation needs zero plan information. -/
theorem blind_clauses (n : ℕ) :
    Defensible (localTest (arena n) (fun _ => True) (fun _ => False)) (goal n) ∧
    Defensible (localTest (arena n) (fun _ => False) (fun _ => True)) (goal n) := by
  have rest (S : Group 4) (hn : S ≠ ∅) (ne : S ≠ pair) :
      ∃ b, ∀ z, joint (arena n) (goal n) S (splice S z b) := by
    let b : Fin 4 → Act n := fun i => if 0 ∈ S ∧ 1 ∈ S ∧ i ∉ S then Fin.succ 0 else 0
    refine ⟨b,fun z => test S z b hn (by simp [b]; tauto) ?_ ?_ (fun e => (ne e).elim)⟩
    · intro _ _ h; rcases h with h|h <;> simp [b,h]
    · intro h0 h1 _ _ i hi; simp [b,h0,h1,hi]
  constructor
  · intro S hn
    by_cases ne : S = pair
    · subst S; refine ⟨fun _ => 0, fun z => ⟨fun _ gain => ?_,False.elim⟩⟩
      have lt := gain 0 (by decide)
      rw [target] at lt
      let y : Fin 4 → Act n := normal (splice pair z (fun _ => 0))
      have h2 : y 2 = 0 := rfl
      have h3 : y 3 = 0 := rfl
      change 2 < pay y 0 at lt
      simp [pay,prize,h2,h3] at lt; split_ifs at lt <;> omega
    obtain ⟨b,h⟩ := rest S hn ne
    exact ⟨b,fun z => ⟨(h z).1,False.elim⟩⟩
  · intro S hn
    by_cases ne : S = pair
    · subst S; refine ⟨fun _ => Fin.succ (0 : Label n), fun z => ⟨False.elim,?_⟩⟩
      intro _ i hi a
      refine safe pair _ (fun _ => by decide) (fun _ => by decide) ?_ i hi a _
      intro _ _ j hj; simp [normal,splice,hj]; exact Fin.succ_ne_zero (0 : Label n)
    obtain ⟨b,h⟩ := rest S hn ne
    exact ⟨b,fun z => ⟨False.elim,(h z).2⟩⟩

end MultiAgent.Checksum
