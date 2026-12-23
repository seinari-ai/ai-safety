import MultiAgent.Enforcement

/- Blind replacement construction: even with a hard cap on actual ranks,
   a non-observing, open-loop table suffices against a given implementation. -/
namespace MultiAgent.Blind
open MultiAgent Machine Compiler
variable {N : ℕ} {G : EmbeddedGame N}

-- Include quoted subtrees in the bound, even if they are never executed.
def lim : Script G → ℕ
  | .emit _ => 0
  | .branch _ k t y n => max (k+1) (max (lim t) (max (lim y) (lim n)))

def leaf (z : G.Book) : Script G := .emit (.react (fun _ => .sense) (fun i _ => z i))
def pad (j : Fin N) (R L : ℕ) (z : G.Book) : Source G :=
  ⟨R, .branch j L (leaf z) (leaf z) (leaf z)⟩

theorem fresh {t : Script G} {L : ℕ} (ht : lim t ≤ L) (j : Fin N) (R k : ℕ) (z : G.Book) :
    pad j R L z ≠ ⟨k,t⟩ := by
  intro e
  have h := congrArg (fun c : Source G => lim c.script) e
  change lim (.branch j L (leaf z) (leaf z) (leaf z)) = lim t at h
  rw [lim] at h; omega

variable (p : Codes G) (S : Group N) (j : Fin N) (R L : ℕ) (z w : G.Book)

def Q := replace p S (pad j R L z)

theorem outside (t : Script G) (ht : lim t ≤ L) :
    t.compile (Q p S j R L z) = t.compile (Q p S j R L w) := by
  induction t with
  | emit => rfl
  | branch i k t y n _ iy inn =>
    rw [lim] at ht
    have he : (Q p S j R L z i = ⟨k,t⟩) = (Q p S j R L w i = ⟨k,t⟩) := by
      by_cases hi : i ∈ S
      · simp [Q, replace, hi, fresh (show lim t ≤ L by omega) j R k]
      · simp [Q, replace, hi]
    simp only [Script.compile, he, iy (by omega), inn (by omega)]

theorem inside (i : Fin N) (hi : i ∈ S) : compiled (Q p S j R L z) i =
    .react (fun _ => .sense) (fun i _ => z i) := by
  simp [compiled, Q, replace, hi, pad, Script.compile, leaf]
  split_ifs <;> rfl

variable (hb : ∀ i, lim (p i).script ≤ L)
include hb

theorem out (i : Fin N) (hi : i ∉ S) :
    compiled (Q p S j R L z) i = compiled (Q p S j R L w) i := by
  have h (v : G.Book) : Q p S j R L v i = p i := if_neg hi
  unfold compiled; rw [h z, h w]; exact outside p S j R L z w _ (hb i)

theorem same (i k : Fin N) : (Q p S j R L z i = Q p S j R L z k) =
    (Q p S j R L w i = Q p S j R L w k) := by
  have ne (l : Fin N) (v : G.Book) : pad j R L v ≠ p l := fresh (hb l) j R (p l).rank v
  by_cases hi : i ∈ S <;> by_cases hk : k ∈ S <;> simp [Q, replace, hi, hk, ne, Ne.symm (ne _ _)]

theorem box (n : ℕ) : Modal.box (compiled (Q p S j R L z)) n =
    Modal.box (compiled (Q p S j R L w)) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Modal.box, Modal.box, ih]
    ext i
    rw [Modal.mem_step, Modal.mem_step]
    by_cases hi : i ∈ S
    · simp [inside p S j R L z i hi, inside p S j R L w i hi, Modal.atom]
    · rw [out p S j R L z w hb i hi]

theorem net (x : G.Play) : network (Q p S j R L z) x = network (Q p S j R L w) x := by
  have hg : gate (Q p S j R L z) = gate (Q p S j R L w) := by
    funext i s; unfold gate
    by_cases hi : i ∈ S
    · rw [inside p S j R L z i hi, inside p S j R L w i hi]
    · rw [out p S j R L z w hb i hi]
  have hs : signal (Q p S j R L z) x = signal (Q p S j R L w) x := by
    funext i s
    unfold signal
    by_cases hi : i ∈ S
    · simp only [inside p S j R L z i hi, inside p S j R L w i hi, same p S j R L z w hb]
    · rw [out p S j R L z w hb i hi, box p S j R L z w hb]
      cases compiled (Q p S j R L w) i <;> simp [same p S j R L z w hb]
  unfold network
  simp only [hg,hs]

variable (O : ReflectiveOracle)

theorem outsider (x : G.Play) (i : Fin N) (hi : i ∉ S) :
    enact (Q p S j R L z) O x i = enact (Q p S j R L w) O x i := by
  unfold enact observe
  rw [out p S j R L z w hb i hi, net p S j R L z w hb]

/-- Prior wires agree if public fields of earlier changing rows agree. -/
theorem wires_eq (t : Fin N → ℕ) (φ : Field G) (k : ℕ)
    (hk : ∀ j ∈ S, t j < k → φ j (z j) = φ j (w j)) :
    wires (Q p S j R L z) O t φ k = wires (Q p S j R L w) O t φ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext i
    simp only [wires, ih (fun i hi he => hk i hi (by omega))]
    split
    next he =>
      by_cases hi : i ∈ S
      · simp only [enact, inside p S j R L z i hi, inside p S j R L w i hi]
        exact hk i hi (by omega)
      · rw [outsider p S j R L z w hb O _ i hi]
    next => rfl

omit hb in
theorem exact_set (hl : ∀ i, lim (p i).script ≤ L) : changed p (Q p S j R L z) = S := by
  ext i
  have h : pad j R L z ≠ p i := fresh (hl i) j R (p i).rank z
  by_cases hi : i ∈ S <;> simp [Q,replace,hi,h]

omit hb in
theorem trace (t : Fin N → ℕ) (φ : Field G) :
    traceBook S (settle (Q p S j R L z) O t φ) =
    splice S z (normal (settle (Q p S j R L z) O t φ)) := by
  funext i a
  by_cases hi : i ∈ S
  · simp only [traceBook, splice, if_pos hi, settle, enact, inside p S j R L z i hi]
  · simp [traceBook, splice, hi]

omit hb in
theorem blind_trace (hn : S ≠ ∅) (cap : ∀ i, (p i).rank ≤ R) :
    ∃ j L b, ∀ z : G.Book, let q := Q p S j R L z
      (∀ i, (q i).rank ≤ R) ∧ changed p q = S ∧ traceBook S (book q O) = splice S z b := by
  obtain ⟨j,hj⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  let L := Finset.univ.sup fun i => lim (p i).script
  have hl (i : Fin N) : lim (p i).script ≤ L := Finset.le_sup (f := fun i => lim (p i).script) (Finset.mem_univ i)
  let w : G.Book := fun _ _ => 0
  refine ⟨j,L,play (Q p S j R L w) O,fun z => ?_⟩
  dsimp only
  refine ⟨?_,?_,?_⟩
  · intro i; by_cases hi : i ∈ S <;> simp [Q,replace,hi,pad,cap]
  · exact exact_set p S j R L z hl
  · let t : Fin N → ℕ := fun i => if i ∈ S then R else (p i).rank
    have e (v : G.Book) : ranks (Q p S j R L v) = t := by
      funext i
      by_cases hi : i ∈ S <;> simp [ranks,Q,replace,pad,t,hi]
    unfold play book
    rw [e z, e w, trace]
    funext i a
    by_cases hi : i ∈ S
    · simp [splice,hi]
    · simp only [splice, if_neg hi, normal, settle]
      rw [wires_eq p S j R L z w hl O t ordinary (t i) (by
        intro l h he
        simp [t,h,hi] at he
        exact False.elim ((cap i).not_gt he)), outsider p S j R L z w hl O _ i hi]

omit hb in
theorem capped_iff (x : G.Play) (P : Test G) :
    (∃ p : Codes G, (∀ i, (p i).rank ≤ R) ∧ play p O = x ∧
      ∀ q : Codes G, (∀ i, (q i).rank ≤ R) → changed p q ≠ ∅ →
        P x (changed p q) (traceBook (changed p q) (book q O))) ↔ Defensible P x := by
  constructor
  · rintro ⟨p,hp,_,enf⟩ S hn
    obtain ⟨j,L,b,h⟩ := blind_trace p S R O hn hp
    refine ⟨b, fun z => ?_⟩
    obtain ⟨cap,hS,hz⟩ := h z
    have e := enf (Q p S j R L z) cap (by rw [hS]; exact hn)
    rwa [hS, hz] at e
  · intro h
    obtain ⟨d,hd⟩ := responses h
    refine ⟨install x d, fun _ => Nat.zero_le R, installed_play ..,fun q _ hn => ?_⟩
    rw [installed_trace O x d q hn]
    exact hd _ hn _

end MultiAgent.Blind
